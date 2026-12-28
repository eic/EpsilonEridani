// Analyses of the library's declaration graph, for the module graph page (module-graph.html).
//
// The data is /docs/decl-graph.json, described in scripts/decl_graph.py. Each analysis returns rows
// { modules, name, label, note }, best first: the files a row is about, the declaration it is about
// (null for a whole file), and the text to show. They run in the browser, and in node for
// scripts/test_decl_graph.py.
const DeclGraph = (() => {
  const LIB = 'EpsilonEridani.';
  const PHYSLIB = new Set(['Physlib', 'PhyslibAlpha', 'QuantumInfo']);
  const CONCEPTS = new Set(['def', 'structure', 'inductive', 'class', 'opaque']);
  const short = name => name.startsWith(LIB) ? name.slice(LIB.length) : name;
  const plural = (n, one) => `${n} ${one}${n === 1 ? '' : 's'}`;

  // The data with the lookups the analyses share. Project declarations are 0 .. n - 1.
  function index(data) {
    const n = data.kind.length, usedBy = Array.from({ length: n }, () => []);
    for (let i = 0; i < n; i++)
      for (const x of [...data.statement[i], ...data.proof[i]]) if (x < n) usedBy[x].push(i);
    const fields = new Set(data.fields);
    return {
      ...data, n, usedBy, fields, isPrivate: new Set(data.private),
      kindOf: i => data.kinds[data.kind[i]], resultOf: i => data.results[data.result[i]],
      moduleOf: i => data.modules[data.module[i]],
      // Written by hand as a declaration of its own, not a part of a structure.
      standsAlone: i => !fields.has(i) && data.kinds[data.kind[i]] !== 'ctor',
    };
  }

  const row = (g, i, note) =>
    ({ modules: [g.moduleOf(i)], name: g.names[i], label: short(g.names[i]), note });

  // Files mostly about Physlib objects that need little else from this library and are used by it:
  // what Physlib may be missing.
  function boundary(g, maxFiles = 3) {
    const files = new Map();
    for (let i = 0; i < g.n; i++) {
      const m = g.module[i];
      if (!files.has(m)) files.set(m, { decls: [], needs: new Set(), users: new Set() });
      files.get(m).decls.push(i);
    }
    for (let i = 0; i < g.n; i++) for (const u of g.usedBy[i]) {
      const a = g.module[i], b = g.module[u];
      if (a !== b) { files.get(a).users.add(b); files.get(b).needs.add(a); }
    }
    const aboutPhyslib = i => g.statement[i].some(x =>
      x >= g.n && PHYSLIB.has(g.modules[g.module[x]].split('.')[0]));
    const rows = [];
    for (const [m, f] of files) {
      const about = f.decls.filter(aboutPhyslib).length;
      if (about < 2 || 2 * about < f.decls.length || !f.users.size) continue;
      const rests = new Set(), todo = [m];
      while (todo.length) for (const x of files.get(todo.pop()).needs)
        if (x !== m && !rests.has(x)) { rests.add(x); todo.push(x); }
      if (rests.size > maxFiles) continue;
      const open = f.decls.filter(i => !g.isPrivate.has(i));
      const left = open.filter(i => g.names[i].startsWith(LIB)).length;
      rows.push({ users: f.users.size, modules: [g.modules[m]], name: null,
        label: short(g.modules[m]),
        note: `used by ${plural(f.users.size, 'file')}, rests on ${rests.size || 'no'} other` +
          `${rests.size === 1 ? '' : 's'}; ` + (left ? `${left} of ${open.length} names still under ` +
          'EpsilonEridani' : 'every name is in an upstream namespace') });
    }
    return rows.sort((a, b) => b.users - a.users || (a.label < b.label ? -1 : 1));
  }

  // Predicates and structures that declarations assume and none provides.
  function examples(g) {
    const assumedBy = Array.from({ length: g.n }, () => []);
    const provided = new Set(), viaField = [];
    const typeOfCtor = new Map();
    for (let i = 0; i < g.n; i++)
      if (g.kindOf(i) === 'ctor') for (const p of g.concludes[i])
        if (g.names[i].startsWith(g.names[p] + '.')) typeOfCtor.set(i, p);
    for (let i = 0; i < g.n; i++) {
      if (g.kindOf(i) === 'ctor') continue;
      const assumes = new Set(g.assumes[i]);
      if (g.fields.has(i)) {
        // A structure that has an example gives one of each type its fields return.
        for (const p of g.concludes[i]) if (!assumes.has(p)) viaField.push([assumes, p]);
        continue;
      }
      for (const p of assumes) assumedBy[p].push(i);
      const builds = [...g.statement[i], ...g.proof[i]].map(x => typeOfCtor.get(x));
      for (const p of [...g.concludes[i], ...builds])
        if (p !== undefined && !assumes.has(p)) provided.add(p);
    }
    for (let grew = true; grew;) {
      grew = false;
      for (const [from, p] of viaField)
        if (!provided.has(p) && [...from].some(q => provided.has(q))) { provided.add(p); grew = true; }
    }
    const candidate = i => g.standsAlone(i) && (g.resultOf(i) === 'prop'
      ? CONCEPTS.has(g.kindOf(i)) : /^(structure|class)$/.test(g.kindOf(i)));
    const rows = [];
    for (let i = 0; i < g.n; i++)
      if (candidate(i) && assumedBy[i].length && !provided.has(i))
        rows.push({ uses: assumedBy[i].length, ...row(g, i, `${g.resultOf(i) === 'prop'
          ? 'predicate' : 'structure'}, assumed by ${plural(assumedBy[i].length, 'declaration')}`) });
    return rows.sort((a, b) => b.uses - a.uses || (a.label < b.label ? -1 : 1));
  }

  // Definitions by the number of theorems that depend on them, directly or not.
  function reliedOn(g, top = 100) {
    const rows = [], seen = new Int32Array(g.n).fill(-1);
    for (let i = 0; i < g.n; i++) {
      if (!CONCEPTS.has(g.kindOf(i)) || g.resultOf(i) === 'type' || !g.standsAlone(i)) continue;
      let theorems = 0;
      const todo = [i];
      seen[i] = i;
      while (todo.length) for (const u of g.usedBy[todo.pop()]) if (seen[u] !== i) {
        seen[u] = i;
        todo.push(u);
        if (g.kindOf(u) === 'theorem') theorems++;
      }
      rows.push({ theorems, ...row(g, i, `${plural(theorems, 'theorem')} downstream, ` +
        `${plural(g.usedBy[i].length, 'direct use')}`) });
    }
    return rows.sort((a, b) => b.theorems - a.theorems || (a.label < b.label ? -1 : 1)).slice(0, top);
  }

  // Definitions no other declaration uses. Private ones may serve an `example` block, which the
  // data cannot show, and notation is used by the parser, so neither is listed.
  function unused(g) {
    const rows = [];
    const syntax = i => g.statement[i].some(x => /^Lean\./.test(g.names[x]));
    for (let i = 0; i < g.n; i++)
      if (/^(def|opaque)$/.test(g.kindOf(i)) && g.standsAlone(i) && !g.usedBy[i].length
          && !g.isPrivate.has(i) && !syntax(i))
        rows.push(row(g, i, ''));
    return rows.sort((a, b) => a.label < b.label ? -1 : 1);
  }

  // The pairs of scripts/decl_leads.py that nothing links yet.
  const unconnected = data => data.leads.filter(r => !r.linked).map(r => ({
    modules: [...new Set(r.modules)], name: null, label: `${r.a} — ${r.b}`,
    note: `rank ${r.rank}, both meet ${r.via.slice(0, 2).join(', ')}` +
      (r.twin_bridges.length ? '; a near-copy is already connected' : ''),
  }));

  return { index, boundary, examples, reliedOn, unused, unconnected };
})();
if (typeof module !== 'undefined') module.exports = DeclGraph;
