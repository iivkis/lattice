// deque.lat in JavaScript: `push_front` then `pop_back`. `Array.prototype.unshift`
// is O(len) exactly like the VM's deque (`D-01.3`: front = element 0), so the
// quadratic shape is the same on both sides and this is a fair memmove comparison.
//
//   node deque.js <n>        prints  0+1+…+(n-1)
const n = Number(process.argv[2]);
const q = [];
let i = 0;
while (i < n) {
  q.unshift(i);
  i = i + 1;
}
let sum = 0;
while (q.length > 0) {
  sum = sum + q.pop();
}
console.log(String(sum));
