# The order of a prime factor of a difference of powers under logarithmic weighting

**[Published in certXiv.org](https://certxiv.org/abs/certxiv:2612.00191v1)** · certxiv:2612.00191v1 · 2026-12-27

Tom Maciejewski · [Linked PDF](article.pdf) · [LaTeX source](article.tex) · [Original verification snapshot](https://github.com/tommac/logarithmic-prime-orders/tree/0441777108eaf99d1fecf56ffa3c7cebd84c6513)

certXiv reports TCB-2 for the article. The Python replay passed at TCB-2 and the separate Lean kernel replay passed at TCB-0. The edition lists 8 verified declarations. The Lean proofs cover supporting results. The main theorems also rely on written arguments.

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

## Suggested citation

Tom Maciejewski. “[The order of a prime factor of a difference of powers under logarithmic weighting](https://certxiv.org/abs/certxiv:2612.00191v1).” *certXiv*, 2026, certxiv:2612.00191v1. [BibTeX](citation.bib)

The distribution PDF adds a clickable edition link on page one. The archived edition at certXiv preserves the original submission. The mathematical text is identical.
