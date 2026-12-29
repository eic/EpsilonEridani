// Analyses of the library's declaration graph, for the module graph page (module-graph.html).
//
// The data is /docs/decl-graph.json, described in scripts/decl_graph.py. Each analysis returns rows
// { modules, name, label, note }, best first: the files a row is about, the declaration it is about
// (null for a whole file), and the text to show. `explain` says what one row found: a sentence and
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
    ({ decl: i, modules: [g.moduleOf(i)], name: g.names[i], label: short(g.names[i]), note });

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
    lead: r,
    modules: [...new Set(r.modules)], name: null, label: `${r.a} — ${r.b}`,
    note: `rank ${r.rank}, both meet ${r.via.slice(0, 2).join(', ')}` +
      (r.twin_bridges.length ? '; a near-copy is already connected' : ''),
  }));

  // --- What one row found --------------------------------------------------------------------
  //
  // `{ text, lists }`: a sentence, with names in backticks, and the evidence as lists
  // `{ title, items }`. An item is a declaration `{ name, module, kind, private }` or a file
  // `{ module }`, either with an optional `note`.

  const item = (g, i, note) => ({ name: g.names[i], module: g.moduleOf(i),
    kind: i < g.n ? g.kindOf(i) : null, private: g.isPrivate.has(i), note });
  const file = module => ({ module });

  // The position of a declaration given its name, with or without `EpsilonEridani.`.
  const find = (g, name) => g?.byName.get(LIB + name) ?? g?.byName.get(name);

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
        text: `${r.about === r.decls.length ? 'All' : `${r.about} of the`} ${r.decls.length} ` +
          'declarations in this file state something about Physlib objects. ' +
          `${plural(r.users, 'other file')} here ${r.users === 1 ? 'uses' : 'use'} it.`,
        lists: [
          { title: 'Physlib objects in its statements', items: [...objects]
            .sort((a, b) => b[1] - a[1] || (g.names[a[0]] < g.names[b[0]] ? -1 : 1))
            .map(([x, k]) => item(g, x, `in ${k}`)) },
          { title: 'Names still under EpsilonEridani', items: ordered(g, left).map(i => item(g, i)) },
          { title: 'Files here it rests on', items: r.restsOn.map(file) },
          { title: 'Used by', items: r.usedIn.map(file) },
        ],
      };
    },
    examples(g, r) {
      const p = r.decl, all = [...Array(g.n).keys()];
      const users = all.filter(i => g.assumes[i].includes(p) && !g.fields.has(i)
        && g.kindOf(i) !== 'ctor');
      const gives = i => g.concludes[i].includes(p) && g.kindOf(i) !== 'ctor';
      const noun = g.resultOf(p) === 'prop' ? 'predicate' : 'structure';
      return {
        text: `The ${noun} \`${r.label}\` is assumed by ${extent(g, users)}. No declaration ` +
          (noun === 'predicate' ? 'proves it without assuming it.' : 'constructs one from scratch.'),
        lists: [
          { title: 'Assumed by', items: ordered(g, users).map(i => item(g, i)) },
          { title: 'In the conclusion only of declarations that also assume it',
            items: ordered(g, users.filter(gives)).map(i => item(g, i)) },
          { title: 'Fields that would give it, of structures without an example',
            items: all.filter(i => g.fields.has(i) && gives(i) && !g.assumes[i].includes(p))
              .map(i => item(g, i)) },
        ],
      };
    },
    reliedOn(g, r) {
      const users = g.usedBy[r.decl];
      return {
        text: `${plural(r.theorems, 'theorem')} ${r.theorems === 1 ? 'depends' : 'depend'} on ` +
          `\`${r.label}\`, directly or through other declarations. It is used directly by ` +
          `${extent(g, users)}.`,
        lists: [{ title: 'Used directly by', items: ordered(g, users).map(i => item(g, i)) }],
      };
    },
    unused(g, r) {
      const own = [...g.statement[r.decl], ...g.proof[r.decl]].filter(x => x < g.n);
      return {
        text: `No other declaration mentions \`${r.label}\`, in a statement or in a proof.`,
        lists: [{ title: 'Built from', items: ordered(g, own).map(i => item(g, i)) }],
      };
    },
    // `g` may be null: the names are then listed without their files, and no theorem is named.
    unconnected(g, { lead: r }) {
      const named = (name, note) => {
        const i = find(g, name);
        return i === undefined ? { name, note } : item(g, i, note);
      };
      // The first theorem, by name, that states both.
      const stating = (x, y) => {
        const [i, j] = [find(g, x), find(g, y)];
        if (i === undefined || j === undefined) return null;
        const both = g.usedBy[i].filter(t => g.kindOf(t) === 'theorem' && !g.isPrivate.has(t)
          && g.statement[t].includes(i) && g.statement[t].includes(j));
        return both.length ? short(both.map(t => g.names[t]).sort()[0]) : null;
      };
      // A definition can be the other's near-copy, which says nothing about a third one.
      const copies = r.twin_bridges.find(t => t.twin === t.with);
      const bridges = r.twin_bridges.filter(t => t.twin !== t.with);
      let text = `No theorem states \`${r.a}\` and \`${r.b}\` together, but both appear in ` +
        'theorems with the definitions below.';
      if (copies) text += ` The two are built from nearly the same constants (similarity ` +
        `${copies.cosine}), so they may be variants of one definition.`;
      if (bridges.length) text += ' A near-copy of one is already connected to the other: read ' +
        'that theorem first.';
      return {
        text,
        lists: [
          { title: 'The two definitions', items: [r.a, r.b].map((name, k) =>
            ({ ...named(name), module: r.modules[k] })) },
          { title: 'Shared partners', items: r.via.map(c => {
            const [ta, tb] = [stating(r.a, c), stating(r.b, c)];
            return named(c, ta && tb ? `with the first in \`${ta}\`; with the second in \`${tb}\``
              : undefined);
          }) },
          { title: 'Theorems that connect a near-copy', items: bridges.map(t => named(t.theorem,
            `relates \`${t.with}\` to \`${t.twin}\`, a near-copy of \`${t.of}\` ` +
            `(similarity ${t.cosine})`)) },
          { title: 'Roadmaps that worked on both files (a hint, not a target)',
            items: r.roadmaps.map(note => ({ note })) },
        ],
      };
    },
  };

  function explain(g, key, r) {
    const { text, lists } = EXPLAIN[key](g, r);
    return { text, lists: lists.filter(l => l.items.length) };
  }

  return { index, boundary, examples, reliedOn, unused, unconnected, explain, find, short };
})();
if (typeof module !== 'undefined') module.exports = DeclGraph;
