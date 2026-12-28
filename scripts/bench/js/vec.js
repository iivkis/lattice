// vec.lat in JavaScript: push to growth, then pop to empty. `Array.prototype.push`
// and `pop` are the mirror of `Vec[u64]::push`/`pop` — both amortise the growth.
//
//   node vec.js <n>          prints  0+1+…+(n-1)
const n = Number(process.argv[2]);
const v = [];
let i = 0;
while (i < n) {
  v.push(i);
  i = i + 1;
}
let sum = 0;
while (v.length > 0) {
  sum = sum + v.pop();
}
console.log(String(sum));
