// Analyses of the library's declaration graph, for the module graph page (module-graph.html).
//
// The data is /docs/decl-graph.json, described in scripts/decl_graph.py. Each analysis returns rows
// { modules, name, label, note }, best first: the files a row is about, the declaration it is about
// (null for a whole file or a pair), and the text to show. A row also carries the fields `explain`
// reads, so pass it on unchanged. `explain` says what one row found: a sentence and
// the declarations and files behind it. They run in the browser, and in node for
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
    const isPrivate = new Set(data.private), byName = new Map();
    data.names.forEach((name, i) => { if (!isPrivate.has(i)) byName.set(name, i); });
    return {
      ...data, n, usedBy, fields, isPrivate, byName,
      kindOf: i => data.kinds[data.kind[i]], resultOf: i => data.results[data.result[i]],
      moduleOf: i => data.modules[data.module[i]],
      // Written by hand as a declaration of its own, not a part of a structure.
      standsAlone: i => !fields.has(i) && data.kinds[data.kind[i]] !== 'ctor',
    };
  }

  const row = (g, i, note) =>
    ({ decl: i, private: g.isPrivate.has(i), modules: [g.moduleOf(i)], name: g.names[i],
      label: short(g.names[i]), note });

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
      const names = files => [...files].map(x => g.modules[x]).sort();
      rows.push({ users: f.users.size, usedIn: names(f.users), restsOn: names(rests),
        decls: f.decls, about, modules: [g.modules[m]], name: null,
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
        rows.push({ uses: assumedBy[i].length, assumedBy: assumedBy[i], ...row(g, i, `${g.resultOf(i) === 'prop'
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
    lead: r, names: r.names,
    modules: [...new Set(r.modules)], name: null, label: `${r.a} — ${r.b}`,
    note: `rank ${r.rank}, both meet ${r.via.slice(0, 2).join(', ')}` +
      (r.twin_bridges.some(t => t.twin !== t.with)
        ? '; a theorem mentions one with a definition similar to the other' : ''),
  }));

  // --- What one row found --------------------------------------------------------------------
  //
  // `{ text, lists }`: a sentence, and the evidence as lists `{ title, items }`. An item is a
  // declaration `{ name, module, kind, private }`, whose name is its full one, or a file
  // `{ module }`, either with an optional `note`, or a `{ note }` alone. A declaration lacks `module`
  // and `kind` when the graph is missing or does not have it, and its name is a short one when the
  // data has no full names (see `unconnected`). A sentence or note is an array of strings and
  // declarations. These say what the scan of the published graph saw: which names occur where, not
  // what a statement means.

  const item = (g, i, note) => ({ name: g.names[i], module: g.moduleOf(i),
    kind: i < g.n ? g.kindOf(i) : null, private: g.isPrivate.has(i), note });
  const file = module => ({ module });

  // Theorems first, then by name.
  const ordered = (g, is) => [...is].sort((a, b) =>
    (g.kindOf(b) === 'theorem') - (g.kindOf(a) === 'theorem') || (g.names[a] < g.names[b] ? -1 : 1));

  // "3 declarations (2 theorems) in 1 file"
  function extent(g, is) {
    const theorems = is.filter(i => g.kindOf(i) === 'theorem').length;
    return `${plural(is.length, 'declaration')} (${plural(theorems, 'theorem')}) in ` +
      plural(new Set(is.map(i => g.module[i])).size, 'file');
  }

  const EXPLAIN = {
    boundary(g, r) {
      const objects = new Map();
      for (const i of r.decls) for (const x of g.statement[i])
        if (x >= g.n && PHYSLIB.has(g.moduleOf(x).split('.')[0]))
          objects.set(x, (objects.get(x) || 0) + 1);
      const left = r.decls.filter(i => !g.isPrivate.has(i) && g.names[i].startsWith(LIB));
      return {
        text: [`${r.about === r.decls.length ? 'All' : `${r.about} of the`} ${r.decls.length} ` +
          'declarations of this file in the graph refer to Physlib in their statements. ' +
          `Declarations of ${plural(r.users, 'other file')} here refer to this file.`],
        lists: [
          { title: 'Physlib constants its statements refer to', items: [...objects]
            .sort((a, b) => b[1] - a[1] || (g.names[a[0]] < g.names[b[0]] ? -1 : 1))
            .map(([x, k]) => item(g, x, [`in ${plural(k, 'statement')}`])) },
          { title: 'Names under EpsilonEridani', items: ordered(g, left).map(i => item(g, i)) },
          { title: 'Files here it refers to, directly or through others', items: r.restsOn.map(file) },
          { title: 'Files here that refer to it', items: r.usedIn.map(file) },
        ],
      };
    },
    examples(g, r) {
      const p = r.decl, all = [...Array(g.n).keys()];
      const users = r.assumedBy;
      const mentions = i => g.concludes[i].includes(p) && g.kindOf(i) !== 'ctor';
      const predicate = g.resultOf(p) === 'prop';
      return {
        text: [`The ${predicate ? 'predicate' : 'structure'} `, item(g, p), ' heads the type of a ' +
          `hypothesis or argument in ${extent(g, users)}. Apart from constructors and any fields ` +
          'listed below, the scan found no declaration that mentions it in its conclusion, or uses ' +
          'a constructor of it, without also taking it as a hypothesis or argument.'],
        lists: [
          { title: 'With it as a hypothesis or argument', items: ordered(g, users).map(i => item(g, i)) },
          { title: 'Of these, with it in the conclusion too',
            items: ordered(g, users.filter(mentions)).map(i => item(g, i)) },
          { title: 'Fields that mention it in their conclusion, of structures the scan found no ' +
            'example of',
            items: all.filter(i => g.fields.has(i) && mentions(i) && !g.assumes[i].includes(p))
              .map(i => item(g, i)) },
        ],
      };
    },
    reliedOn(g, r) {
      const users = g.usedBy[r.decl];
      return {
        text: [`${plural(r.theorems, 'theorem')} in the graph ${r.theorems === 1 ? 'leads' : 'lead'} ` +
          'back to ', item(g, r.decl), ' through references in statements, bodies or proofs. ' +
          `${extent(g, users)} refer to it directly.`],
        lists: [{ title: 'Direct references', items: ordered(g, users).map(i => item(g, i)) }],
      };
    },
    unused(g, r) {
      const own = [...g.statement[r.decl], ...g.proof[r.decl]].filter(x => x < g.n);
      return {
        text: ['No other declaration in the graph refers to ', item(g, r.decl), '.'],
        lists: [{ title: 'Declarations here it refers to', items: ordered(g, own).map(i => item(g, i)) }],
      };
    },
    // `g` may be null: names then come without their files. Data from before decl_leads.py gave full
    // names has short ones only, which can match a namesake, so they are not looked up.
    unconnected(g, { lead: r }) {
      const named = (name, note) => {
        const i = r.names && g?.byName.get(name);
        return i === undefined ? { name, note } : item(g, i, note);
      };
      const [a, b] = (r.names || [r.a, r.b]).map((name, k) => ({ ...named(name), module: r.modules[k] }));
      const evidence = r.evidence || r.via.map(partner => ({ partner }));
      const [i, j] = [a, b].map(x => r.names && g?.byName.get(x.name));
      // The ranking does not look at private theorems; the graph has them.
      const hidden = i === undefined || j === undefined ? [] : g.usedBy[i].filter(t =>
        g.isPrivate.has(t) && g.kindOf(t) === 'theorem' && g.statement[t].includes(i)
        && g.statement[t].includes(j));
      // An entry with `twin` equal to `with` says that the two are similar to each other, no more.
      const similar = r.twin_bridges.find(t => t.twin === t.with);
      const bridges = r.twin_bridges.filter(t => t.twin !== t.with);
      const text = ['The ranking, which does not look at private theorems, found no theorem whose ' +
        'statement mentions both ', a, ' and ', b, '. ' + (r.shared ? plural(r.shared,
        'other definition') + (r.shared === 1 ? ' is' : ' are') : 'Other definitions are') +
        ' mentioned with each of the two in some theorem statement.'];
      const listed = r.shared === undefined ? ', at most five, those with the fewest partners first'
        : r.shared > evidence.length ? `, the ${evidence.length} of ${r.shared} with the fewest partners`
          : '';
      if (similar) text.push(' The two refer to nearly the same constants (similarity ' +
        `${similar.cosine}).`);
      if (bridges.length) text.push(' A theorem mentions one of them together with a definition ' +
        'that refers to nearly the same constants as the other: read it first.');
      return {
        text,
        lists: [
          { title: 'The two definitions', items: [a, b] },
          { title: 'Private theorems that mention both', items: hidden.map(t => item(g, t)) },
          { title: `Definitions each is mentioned with${listed}`, items: evidence.map(e =>
            named(e.partner, e.theorems && ['with the first in ', named(e.theorems[0]),
              '; with the second in ', named(e.theorems[1])])) },
          { title: 'Theorems that mention one with a definition similar to the other',
            items: bridges.map(t => named(t.theorem, ['mentions ', named(t.with), ' and ',
              named(t.twin), ', which refers to nearly the same constants as ', named(t.of),
              ` (similarity ${t.cosine})`])) },
          { title: 'Roadmaps whose pull requests touched both files (a hint, not a target)',
            items: r.roadmaps.map(area => ({ note: [area] })) },
        ],
      };
    },
  };

  function explain(g, key, r) {
    const { text, lists } = EXPLAIN[key](g, r);
    return { text, lists: lists.filter(l => l.items.length) };
  }

  return { index, boundary, examples, reliedOn, unused, unconnected, explain, short };
})();
if (typeof module !== 'undefined') module.exports = DeclGraph;
