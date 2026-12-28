// arith.lat in JavaScript: the loop itself — an induction variable, a guard and
// an accumulator. What differs, and is the point of the comparison: the `.lat`
// program pays a checked `u64` addition (a trap site per `+`, D-58), while this
// one adds doubles — the same answer, because 1 999 999 000 000 is below 2^53.
//
//   node arith.js <n>        prints  n*(n-1)/2
const n = Number(process.argv[2]);
let i = 0;
let acc = 0;
while (i < n) {
  acc = acc + i;
  i = i + 1;
}
console.log(String(acc));
