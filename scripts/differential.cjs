// Optional differential tests. From the project root, after "lake build":
//   d=$(mktemp -d)
//   npm install --prefix "$d" --ignore-scripts --no-audit --no-fund commonmark@0.31.2
//   NODE_PATH="$d/node_modules" node scripts/differential.cjs [--all]
// Node's CommonMark implementation is used as an independent comparator here
// only. A difference needs checking against the prose specification.
'use strict';
const {spawnSync} = require('node:child_process');
const {dirname, join} = require('node:path');
const {readFileSync} = require('node:fs');
const cm = require('commonmark');
const pkg = join(dirname(require.resolve('commonmark')), '..', 'package.json');
if (JSON.parse(readFileSync(pkg, 'utf8')).version !== '0.31.2') {
  throw new Error('Expected commonmark.js 0.31.2');
}

const docs = new Map();
function sample(group, src) {
  if (docs.has(src)) throw new Error('Duplicate generated case: ' + JSON.stringify(src));
  docs.set(src, group);
}

// Paragraph interruption, lazy continuation, item indentation, list tightness.
for (const container of ['> ', '- ', '12) ', '> - ', '- > ', '3.  - ', '> > ', '  *\t']) {
  for (const gap of ['\n', '\n\n']) {
    for (const margin of ['', '  ', '    ', '> ', '\t']) {
      for (const line of ['tail37', '---', '2. next', '- a', '~~~js', '# h', '<x>']) {
        sample('containers', container + 'line37' + gap + margin + line + '\n');
      }
    }
  }
}

// How consecutive siblings, empty items and paragraphs affect tightness.
for (const bullet of ['-', '+', '1.', '2)', '007.']) {
  for (const middle of ['', ' item72', '\n    q', ' > q', ' \tq', '     q']) {
    for (const before of ['\n', '\n\n']) {
      for (const after of ['\n', '\n\n']) {
        sample('siblings', bullet + ' pre72' + before + bullet + middle + after + bullet + ' last');
      }
    }
  }
}

for (const prefix of ['', '> ', '- ', '  ']) {
  for (const [opening, closing] of [['```', '````'], ['~~~~', '~~~'], ['````', '~~~'], ['~~~', '~~~']]) {
    for (const info of [' lang &copy;', ' a`b', ' x\\+']) {
      const continuation = prefix === '- ' ? '  ' : prefix;
      sample('fences', prefix + opening + info + '\n' + continuation + '  *v22*\n' +
        continuation + closing + '\n' + continuation + 'x22');
    }
  }
}

for (const [tag, end] of [['<div>', '</div>'], ['<w-x>', '</w-x>'], ['<!--', '-->'],
   ['<pre>', '</PRE>'], ['<?abc', '?>'], ['<!A', '>'], ['<![CDATA[', ']]>']]) {
  for (const pre of ['', 'lead11\n', 'lead11\n\n']) {
    for (const margin of ['', '   ', '    ']) {
      sample('html', pre + margin + tag + '\n*a11*\n' + end + '\n_b11_\n\n*c11*');
    }
  }
}

// Delimiter lengths, both flanks, punctuation, intervening opaque spans.
for (const mark of ['*', '_']) {
  for (const i of [1,2,3,4]) for (const j of [1,2,3]) for (const k of [1,2,3,4]) {
    for (const [a,b] of [['xy13','z'], ['p13','(z)'], ['日13','、語'], ['x13 ', 'y'],
                          ['[x13](url)', 'y'], ['`x13`', 'z']]) {
      sample('emphasis', mark.repeat(i) + a + mark.repeat(j) + b + mark.repeat(k));
    }
  }
}
for (const open of [1, 2, 3, 5, 17]) for (const inner of [1, 2, 3, 5, 17]) {
  for (const close of [1, 2, 3, 5, 17]) {
    sample('spans', 'v23 ' + '`'.repeat(open) + ' x\n ' + '`'.repeat(inner) + ' y ' + '`'.repeat(close));
  }
}

for (const [form, def] of [['Ab18','ab18'], ['A  B18','a\tb18'], ['A\nB18','a b18'],
    ['Straße18','STRASSE18'], ['Σ18','ς18'], ['A\\]B18','a\\]b18']]) {
  for (const use of ['[' + form + ']', '[z][' + form + ']', '[' + form + '][]', '![q][' + form + ']']) {
    const decl = '[' + def + ']: <a b>\n  "title"\n[' + def + ']: /other';
    for (const doc of [decl + '\n\n' + use, use + '\n\n' + decl, use + '\n\n> ' + decl.replaceAll('\n','\n> ')]) {
      sample('references', doc);
    }
  }
}
for (const n of [997,998,999,1000]) {
  const name = 'q'.repeat(n);
  sample('references', '[' + name + ']\n\n[' + name + ']: /r');
}
for (const lhs of ['[', '![', '*[', '[a [', '[a ![', '![a [']) {
  for (const payload of ['z42', '`z42]`', 'z42\\]', '*z42*', '[z42]', '<a@z42.io>']) {
    for (const rhs of ['](d)', '][r]', '](d)](u)', '][r]](u)', '](d)*', '][]']) {
      sample('brackets', lhs + payload + rhs + '\n\n[r]: /r\n[z42]: /z');
    }
  }
}
for (const dest of ['z9(a(b)c)', '<z9 a>', 'z9(a\\))', 'z9&amp;x', 'z9/猫', 'z9%2F', 'z9"q']) {
  for (const title of ['', ' "q*"', " 'z\\''", ' (x)', '\n  "x\ny"']) {
    sample('targets', '[z9](' + dest + title + ')');
  }
}
for (const nl of ['\n','\r','\r\n']) {
  for (const sep of [' ', '  ', '\\', '\t', '\0', '\\*', '&ngE;', '&#x1F603;']) {
    sample('line endings', '# L51' + nl + 'a51' + sep + nl + '  b51' + nl);
  }
}

const input = Array.from(docs.keys(), s => JSON.stringify(s) + '\n').join('');
const proc = spawnSync('.lake/build/bin/cm', ['--jsonl'],
  {input, encoding:'utf8', maxBuffer: 64 * 1024 * 1024, timeout:180000});
if (proc.error) throw proc.error;
if (proc.stderr) process.stderr.write(proc.stderr);
if (proc.status !== 0) throw new Error('Lean runner failed: ' + proc.stdout.slice(0,1000));
const lines = proc.stdout.split('\n');
if (lines.at(-1) === '') lines.pop();
if (lines.length !== docs.size) throw new Error('Expected ' + docs.size + ' responses, got ' + lines.length);
const parser = new cm.Parser(), renderer = new cm.HtmlRenderer();
const groups = new Map();
let failed = 0, offset = 0;
for (const [markdown,group] of docs) {
  if (!groups.has(group)) groups.set(group, {n:0, diff:0});
  const count = groups.get(group);
  count.n++;
  const actual = JSON.parse(lines[offset++]);
  const reference = renderer.render(parser.parse(markdown));
  if (actual !== reference) {
    failed++;
    count.diff++;
    if (count.diff <= 3 || process.argv.includes('--all')) {
      console.log(JSON.stringify({group, markdown, reference, actual}));
    }
  }
}
for (const [name, {n,diff}] of groups) console.error(name + ': ' + (n-diff) + '/' + n);
console.error('Exact matches with commonmark.js 0.31.2: ' + (docs.size-failed) + '/' + docs.size);
process.exitCode = failed === 0 ? 0 : 1;
