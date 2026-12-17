# The order of a prime factor of a difference of powers under logarithmic weighting

**Verification materials for [certXiv.org](https://certxiv.org/)** · Tom Maciejewski

Publication pending.

When a prime divisor is sampled according to its contribution to the logarithm of a difference of powers, its order has a finite cyclic group model. The paper estimates the error, describes limiting laws and compares them with a rank-two model for elliptic divisibility sequences.

OrderTransfer proves seven finite normalization, relabelling and event inequalities. The script checks 1,700 triples, 5,930 prime factors counted once per triple and 4,770 divisor classes. The cyclotomic and elliptic estimates and the limit laws are outside Lean.

## Replay

Use Python 3.9 or later with only its standard library.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -I -B check_orders.py
~~~

The Lean 4.35.0 build uses the pinned Mathlib revision. With elan installed and network access for the first dependency download, run

~~~sh
cd lean
lake exe cache get
./verify.sh
~~~

[Local axiom audit and kernel replay](lean/verified.log)
