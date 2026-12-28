// string.lat in JavaScript: one append per iteration, the length at the end.
// The VM copies the bytes and grows the payload block through its arena; V8
// builds a rope — both are "append", and the number printed is the same.
//
//   node string.js <n>       prints  8*n
const n = Number(process.argv[2]);
let s = "";
let i = 0;
while (i < n) {
  s += "abcdefgh";
  i = i + 1;
}
console.log(String(s.length));
