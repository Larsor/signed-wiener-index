# Signed Wiener index

**Lean 4.19.0 · Kernel-checked proof · Reproduced on Windows**

**AI disclosure.** ChatGPT generated substantial mathematical reasoning, Lean proofs, computational checks and documentation. Claude and Gemini supplied supplementary criticism of earlier work. Lars Ole Ramstad coordinated the research and reproduced the formal verification on Windows. No independent human peer review has taken place. See [Contributions](CONTRIBUTIONS.md).

## Result

For a signed tree, sum the signs along the unique simple path between two vertices, take the absolute value, then sum these distances over unordered pairs of distinct vertices. Write M(n) for the minimum over all trees and signings of order n. Write U(n) for the value of a nicely signed representative from Definition 3 of Guo, Wang and Wang.

The proof answers [Problem 1, arXiv:2208.01984v1](https://arxiv.org/abs/2208.01984v1) affirmatively. Import the root module to use the theorem.

```lean
import SignedWiener

#check SignedWiener.problem1Solved
example : SignedWiener.Problem1 := SignedWiener.problem1Solved
```

The proof supplies a family of representatives for all orders n ≥ 2 and establishes convergence for every such family. For each positive integer q, both qU < qM + M and qM < qU + M hold whenever n ≥ (63q + 62)² + 1. The theorem asks for a threshold and the proof gives this explicit witness.

Let r be the branch count, determined by r² < n ≤ (r + 1)². For r ≥ 24 the formal estimates imply

    2rn − 61n ≤ M(n) ≤ U(n) ≤ 2rn + 2n.

Because M(n) is positive, the comparisons give |U(n)/M(n) − 1| < 1/q. Choosing q above the reciprocal of any positive real tolerance gives the ordinary real limit. Comparing r with √n gives the further conclusion that both indices equal 2n^(3/2) + O(n). These real-analysis deductions are outside the exported Lean proposition.

Finite equality can fail. At order 30 the prescribed tuple (4,5,5,5,5) costs 225. The separate example (3,4,4,4,4,4) costs 222. At the lower endpoint r² + 1, counting vertices in Definition 3 gives r entries equal to r − 1.

## Reading the proof

Start with [Basic](SignedWiener/Basic.lean), [Minimum](SignedWiener/Minimum.lean) and [Problem](SignedWiener/Problem.lean). Existence constructs the family and Formula evaluates the prescribed cost. Upper bounds that cost. Rooted and Parts split an attained minimizer by parity. In [Leaves](SignedWiener/Leaves.lean), leaves sharing a neighbour have a common remaining path to each outside target. Pairing opposite signs forces a contribution even when their mutual distance vanishes. The auxiliary sum counts two extra units per leaf on the diagonal. [Solution](SignedWiener/Solution.lean) combines the corrected estimate with the cross-class cost and proves the limit.

## Verification status

Lars Ole Ramstad reproduced the kernel check on Windows with Lean 4.19.0. The clean build and audit confirmed the exact theorem type, all 2,240 dependency names including the target, and exactly `propext`, `Classical.choice` and `Quot.sound`. The 23 proof modules, verifier, tests, dependency reference and build inputs are unchanged since that run. This evidence concerns the formal statement. Its correspondence with the published problem and the mathematical interpretation remain open to human scrutiny. No claim of priority or academic acceptance is made.

### External verification — December 2026

Tyler Satchel Orden reported building this Lean project successfully and finding that the proof uses only Lean's three standard axioms. The exact revision he checked was not specified.

This is a reported external reproduction of formal verification, not an independent mathematical proof or a line-by-line review of the argument.

See: [Cyborg Mathematics — Research Record](https://cyborgmathematics.com/record).

[Reproduce the checks](REPRODUCIBILITY.md) · [Citation and sources](CITATION.md) · [Roles and correspondence](CONTRIBUTIONS.md)
