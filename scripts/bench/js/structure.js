// structure.lat in JavaScript: an aggregate carried through a loop — read both
// fields, two additions, build the next value. The `.lat` `Point` is `Copy` and
// rebuilt every iteration; the object literal here is the same shape.
//
//   node structure.js <n>    prints  p.x after n iterations
const n = Number(process.argv[2]);
let p = { x: 1, y: 1 };
let i = 0;
while (i < n) {
  p = { x: p.x + p.y, y: p.y + 1 };
  i = i + 1;
}
console.log(String(p.x));
