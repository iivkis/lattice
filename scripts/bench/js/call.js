// call.lat in JavaScript: a loop whose body calls a function, so that the JIT's
// call path and V8's are measured on the same shape. `step` is deliberately the
// cheapest callee that still costs a frame.
//
//   node call.js <n>          prints  sum of step(acc) + i
function step(x) {
  return x + 1;
}

const n = Number(process.argv[2]);
let acc = 0;
for (let i = 0; i < n; i++) {
  acc = step(acc) + i;
}
console.log(String(acc));
