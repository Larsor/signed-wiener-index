# Signed Wiener index

**Private source candidate · Lean 4.19.0 · No distribution authorized**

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

A clean Windows run with Lean 4.19.0 verified the preceding 45-file edition. The verifier confirmed the exact theorem type, all 2,240 visited names including the target, and exactly `propext`, `Classical.choice` and `Quot.sound`. The only subsequent changes are this verification note and the regenerated source manifest. All 23 library modules, tests, verifier, build configuration, toolchain pin and dependency reference are byte-identical to the verified edition. The Windows result records that run and does not certify a separate build of this documentation revision.

[Reproduce the checks](REPRODUCIBILITY.md) · [Citation and sources](CITATION.md) · [Roles and correspondence](CONTRIBUTIONS.md)
