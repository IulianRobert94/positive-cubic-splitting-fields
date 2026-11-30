# Equal splitting fields of positive cubic trinomials

**Author** [Iulian Robert Andrei](https://github.com/IulianRobert94)

Independent researcher, Bucharest, Romania · [andreiiulianrobert@gmail.com](mailto:andreiiulianrobert@gmail.com) · [GitHub profile](https://github.com/IulianRobert94)

**Research and formalization tool** OpenAI Codex

For each positive integer $s$, let $L_s$ be the splitting field over $\mathbb Q$ of $X^3+sX+s$, inside a fixed algebraic closure. Which choices of $s$ give the same field?

**Theorem.** For $0<s<t$, the equality $L_s=L_t$ holds for exactly the seven pairs below. There is no upper bound on either parameter in the theorem.

| $s$ | $t$ |
| ---: | ---: |
| 1 | 300763 |
| 2 | 208974222 |
| 4 | 3456000 |
| 12 | 54 |
| 12 | 48000 |
| 30 | 1270423980 |
| 54 | 48000 |

Thus four fields each occur twice and one field occurs three times, at $s=12,54,48000$. Every other positive parameter determines a field that occurs only once in this family. Equality in a common algebraic closure also characterizes isomorphism over $\mathbb Q$, since the extensions are normal.

## What was known

Hoshi and Miyake studied the field isomorphism problem for **nonzero integral parameters**, using cubic Thue equations. Their Corollary 5 explicitly gives the pairs starting at 1, 2 and 4. Their Table 3 lists the three pairs among 12, 54 and 48000. The theorem above answers the exhaustiveness question for **positive** parameters. [Hoshi and Miyake, Corollary 5 and Table 3](https://arxiv.org/pdf/0901.4831)

The pair starting at 30 also has a classical source. Put $w=\sqrt[3]{20}$ and $U=1+w-w^2/2$. Nagell's identity $U^2=7w-19$ appears on page 698 of Lemmermeyer's paper. The units $U$ and $U^6$ yield the parameters 30 and 1270423980. Ljunggren records the related solution $20\cdot7^3-19^3=1$. [Nagell (1925)](https://www.numdam.org/item/JMPA_1925_9_4__209_0/) · [Ljunggren (1953)](https://doi.org/10.7146/math.scand.a-10388) · [Lemmermeyer (2012), p. 698](https://www.numdam.org/item/10.5802/jtnb.817.pdf#page=8)

Our literature search through 30 November 2026 found no earlier proof that these seven pairs exhaust the positive parameters. Historical priority remains unconfirmed. A recent paper by Kimura and Umemoto uses powers of units to study a different family of cubic fields and discusses the examples of Hoshi and Miyake in §10. [Kimura and Umemoto (2026), §10](https://arxiv.org/pdf/2611.07333#page=19)

## Why a finite certificate suffices

A collision produces two distinct algebraic units of trace 3 in the same real cubic field. A valuation formula forces $\gcd(s,t)\mid120$. This leaves 269 possible cubics for a generator of the group spanned by the two units. For each cubic, one odd prime and a finite list of residues determine **all integer powers** of that generator with trace 3. The largest prime needed is 467. [Proof and worked example](PROOF.md)

## Connection with consecutive integers

Putting $s=27n(n+1)$ yields the pure cubic field attached to $n/(n+1)$ as the real cubic subfield. Among positive $n$, exactly **1** and **6859** yield a specialization whose splitting field is shared by another positive integral parameter. This corollary also has a complete Lean proof. The fact that distinct $n$ themselves give distinct fields is classical. [Formal corollary](Consecutive.lean) · [Nagell (1925), pp. 210–211](https://www.numdam.org/item/JMPA_1925_9_4__209_0.pdf#page=3)

## Verification

Lean 4.33.1 verifies the entire classification, from equality of the splitting fields to membership in the seven pairs and back. The final theorem quantifies over all positive integers s<t. The kernel reports exactly `propext`, `Classical.choice` and `Quot.sound`. [Final theorem](Classification.lean) · [Verification details](VERIFICATION.md)

With the pinned Lean toolchain installed, run the following commands from this repository.

```sh
lake exe cache get
lake build
```

The independent integer certificate uses Python 3 and the standard library. Running `python3 audit/certify.py` verifies the 269 rows and prints the seven pairs. [Verifier](audit/certify.py) · [Certificate data](audit/modcert.json)

To cite the work, use **Iulian Robert Andrei** as the author and record **OpenAI Codex** as the research and formalization tool. [Citation metadata](CITATION.cff)

[Software Heritage snapshot of the proof sources](https://archive.softwareheritage.org/swh:1:snp:b8a7c669a5eb6f64d243880b2f78eab863edd662/) · [Publication and priority record](PRIORITY.md) · [Lean build history](https://github.com/IulianRobert94/positive-cubic-splitting-fields/actions/workflows/lean.yml)
