// dom.lat in JavaScript: a document of nodes, walked twice.
//
//   node dom.js <n>          prints  sections, depth sum, children of a div
function main(n) {
  const tag = [];
  const parent = [];
  const depth = [];
  for (let i = 0; i < n; i++) {
    tag.push(i % 5);
    parent.push(Math.floor(i / 4));
    depth.push(i % 8);
  }
  let sections = 0;
  let acc = 0;
  for (let k = 0; k < n; k++) {
    if (tag[k] === 2) {
      sections++;
      acc += depth[k];
    }
  }
  let children = 0;
  for (let j = 0; j < n; j++) {
    const p = parent[j];
    if (p < tag.length && tag[p] === 1) children++;
  }
  return `${sections} ${acc} ${children}`;
}

console.log(main(Number(process.argv[2])));
