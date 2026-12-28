// fib.lat in JavaScript: calls and recursion, no allocation on either side.
// `fib(28)` is 634 621 calls and 1 028 458 interpreter dispatches on the VM side.
//
//   node fib.js <n>          prints  fib(n)
function fib(n) {
  if (n < 2) return n;
  return fib(n - 1) + fib(n - 2);
}

console.log(String(fib(Number(process.argv[2]))));
