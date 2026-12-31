# Analytic rigidity and dimension of sets of prime-representing constants

[Revised paper (PDF)](paper/revised.pdf) · [Revised TeX](paper/revised.tex) · [First version (PDF)](paper/main.pdf) · [Original TeX](paper/main.tex)

Suppose $x>1$ passes every primality test in the sequence

$$
\lfloor x^3\rfloor,\qquad \lfloor x^9\rfloor,\qquad
\lfloor x^{27}\rfloor,\qquad \ldots
$$

Cubing $x$ simply drops the first test. Can a nonconstant real-analytic function on $(1,\infty)$ preserve this property for every such $x$ in any other way? **Only the identity and the iterates of cubing work.**

**Lean 4 formalization.** Every theorem, lemma and corollary in the revised paper has a proof here or in the [pinned companion project](https://github.com/ixixi/mills-hausdorff-fourier/tree/683681817e9859639f19263d264d1f21d6c4a042). These proofs assume no unproved external theorem. Their transitive axiom dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`. The [verification guide](#verification-of-the-revised-paper) distinguishes these proofs from two conditional alternatives.

## Which operations preserve the prime tests?

For each real $c>1$, let $W_c$ consist of the $x>1$ for which $\lfloor x^{c^n}\rfloor$ is prime for every integer $n\ge1$. Theorem 1.1 of the revised paper allows any integer $r\ge1$ and any real bases $c_1,\ldots,c_r,d>1$. A real-analytic $F$ on $(1,\infty)^r$ sends $\prod_i W_{c_i}$ into $W_d$ exactly when it is constant with value in $W_d$ or has the following form on the entire box for one coordinate $i$ and integers $s,k$,

$$
F(x)=x_i^{c_i^k},\qquad d=c_i^s,\qquad s\ge1,\quad s+k\ge1.
$$

Thus even with several inputs, every nonconstant solution reads just one sequence of prime labels, at indices $sj+k$. For example, **the cube root maps $W_3$ into $W_9$** by taking indices $1,3,5,\ldots$. It fails as a self-map of $W_3$. For any $c>1$, the nonconstant analytic self-maps are precisely the iterates of $x\mapsto x^c$, including the identity. The paper leaves open whether every Mills number is irrational.

## How many inputs survive a prescribed first prime?

Theorem 1.3 gives $\dim_H W_c=1$ for every $c>1$. Prescribe $\lfloor x^c\rfloor=p$ as well. At $c=2$, at most $O((\log Y)^2)$ primes in $[Y,2Y)$ can give a section of dimension below one. For $1<c\le2$ the bound is $O(Y^{2-c}(\log Y)^2)$ with an absolute constant for all sufficiently large $Y$ depending on $c$. For $c>2$ there are only finitely many exceptional primes.

## Verification of the revised paper

The companion project applies the classification criterion from this library to a prime tree constructed for every real base above one. Its [audit](https://github.com/ixixi/mills-hausdorff-fourier/blob/683681817e9859639f19263d264d1f21d6c4a042/checks/Rigidity.lean) checks the resulting classification and dimension theorems.

The [all-base proof](https://github.com/ixixi/mills-hausdorff-fourier/blob/683681817e9859639f19263d264d1f21d6c4a042/MillsMeasure/Rigidity.lean) uses the smoothed explicit formula and the pinned Lean proof of the Riemann hypothesis to count poor parents at $1<c\le2$. The alternative arguments in Section 7 retain explicit hypotheses. The companion theorem `product_of_selberg` assumes the Cully-Hugill–Dudek implication. The earlier [`product_ge_twenty_elevenths` and `from_two_to_three`](MillsRigidity/Extension.lean) assume `ExceptionalIntervals`, the bound from Järviniemi.

For example, Theorem 1.1 forces any real-analytic function on $(1,\infty)$ that maps $W_2$ into $W_3$ to be constant. The companion result `primeTree_gt_one` supplies a tree at base two, exactly the input required by [`two_to_three`](MillsRigidity/Cases.lean). This specialization has no separate unconditional declaration in the rigidity library.

The local theorem (Theorem 4.2) needs inclusion only on the selected paths inside a connected open domain. It determines the coordinate and power on that entire domain. The cube root on a prime interval shows why the first-index restriction can fail there. Theorem 4.3 recovers this restriction on the full input set. A weak prime tree provides the required test set under the condition $|S_p|(\log p)^2/p^{c-1}\to\infty$ along the tree.

| Revised result | Lean declaration |
| --- | --- |
| Theorem 1.1 and Corollary 1.2 | `MillsMeasure.product_gt_one`, `MillsMeasure.selfMaps_gt_one` |
| [Theorem 1.3, dimension and exceptional primes](https://github.com/ixixi/mills-hausdorff-fourier/blob/683681817e9859639f19263d264d1f21d6c4a042/MillsMeasure/AllBases.lean) | `MillsMeasure.dimension_all`, `dimension_exceptions`, `dimension_tail` |
| Lemma 2.2, test sets | `WeakPrimeTree.branches`, `WeakBranches.accumulation`, `PrimeTree.branches` |
| Lemmas 3.1 and 3.2, alignment and phase | `WeakBranches.alignment`, [`phase`](MillsRigidity/Alignment.lean) |
| Local phase for continuously differentiable maps | `WeakBranches.localPhase` |
| Lemma 4.1, one variable | [`WeakBranches.onTree`, `WeakBranches.onLog`](MillsRigidity/WeakBranches.lean) |
| Theorem 4.2 and local example | `WeakBranches.openDomainOnGrid`, `cubeRoot_openDomain` |
| Theorem 4.3 | `WeakBranches.productClassification`, `WeakPrimeTree.productClassification` |
| Theorem 5.1, weighted pruning | `MillsMeasure.Prune.tree`, `MillsMeasure.Prune.FewPoor.scarce` |
| Lemma 5.2, weighted exponential sums | `MillsMeasure.Prune.frequency_sharp` |
| Lemma 5.3, exceptional integer parents | `MillsMeasure.integer_parents` |
| Theorem 5.4, prime trees at all bases | `MillsMeasure.primeTree_gt_one` |
| Lemmas 6.1 and 6.2 | `MillsMeasure.Prune.tree_with_error`, `retained_count`, `MillsMeasure.firstPrimeSection_dim` |
| Lemma 7.1 and Corollary 7.2 | [`shortCount`](MillsRigidity/Detector.lean), [`treeOfCount`](MillsRigidity/Blocks.lean) |

Run `lake build MillsRigidity`, [`lake env lean checks/Weak.lean`](checks/Weak.lean) and [`lake env lean checks/OpenDomain.lean`](checks/OpenDomain.lean) for the local and test-set arguments. For the all-base results, run `lake build MillsMeasure.AllBases MillsMeasure.PoorCount`, `lake env lean checks/Rigidity.lean` and `lake env lean checks/PoorCount.lean` in the pinned companion project.

For the revised paper use [MillsReview/Challenge.lean](https://github.com/ixixi/mills-hausdorff-fourier/blob/683681817e9859639f19263d264d1f21d6c4a042/MillsReview/Challenge.lean). The classification for all bases above one and the dimension theorem share a Comparator configuration with the Fourier paper. The certificate below is retained for the first version.

## First version and Comparator certificate

Lean 4 formalization accompanying the [preprint](https://doi.org/10.5281/zenodo.25547180) by [Yuri Odagiri](https://orcid.org/0009-0001-2250-1784), 23 December 2026.

The first paper states Theorem 1.1 for input bases $c_i\ge2$ and extends it to $c_i\ge20/11$ in Corollary 5.1. **The first Comparator certificate covers $c_i\ge3$**, with any real output base $d>1$. The earlier Lean argument down to $20/11$ takes a short-interval estimate as a hypothesis. The revised all-base proof above uses a separate argument.

The proof counts the possible prime labels at an output level, then counts the prime input labels in each inverse image. Together these bounds exclude output levels that stay away from both adjacent input levels. Analyticity then fixes the exponent and coordinate. The first permissible index depends on testing the entire input set.

This gives a rigidity question for prime-representing constants beyond the existence and dimension problems. The proof uses neither surjectivity nor any hypothesis on the distribution of a randomly chosen input. Priority has not been established.

## What to check in the first version

Read `RigidityReview/Solution.lean` first. Its statement spells out the indexing, the domain and the two alternatives. The main comparison is for real input bases at least three. The output base may be any real number greater than one.

| Paper | Lean declaration | Scope |
|---|---|---|
| Theorem 1.1 for all input bases at least 3 | `MillsCertificate.analytic_product` | No extra hypothesis |
| Corollary 1.2 | `MillsRigidity.millsMaps` | No extra hypothesis |
| Theorem 4.2 | `MillsRigidity.productClassification` | Takes a prime tree for each input base |
| Example after Lemma 4.1 | `MillsRigidity.Branches.backward_example` | Any number of initial tests can be lost on a rescaled test set |
| Root test in §4 | `MillsRigidity.root_mem_iff` | For any input in the set, the missing test is exactly primality of the integer part |
| Cube root on an open interval in §4 | `MillsRigidity.cubeRoot_local` | Nonempty sections and inclusion for all sufficiently large primes |
| Corollary 5.1 for all input bases at least 20/11 | `MillsRigidity.product_ge_twenty_elevenths` | Assumes `MillsRigidity.ExceptionalIntervals` |
| Lemma 6.1 | `MillsRigidity.shortCount` | No extra hypothesis |

The short-interval estimate in `MillsRigidity/Packing.lean` follows on paper from Järviniemi, [Theorem 3.2, (3.6)](https://arxiv.org/pdf/2212.10965v2#page=11). It remains an explicit argument in the wider Lean theorem. Inspect the type as well as the axiom list. Saito's general construction is outside the formalization.

## Reproduce with Lean 4.35.0

Unpack in a fresh directory on a system with Git and elan. Use the included `lean-toolchain` and `lake-manifest.json`. The dependency revisions are pinned. The first build needs network access for dependencies. Fetching the mathlib cache can reduce build time.

```bash
lake resolve-deps
lake exe cache get
lake build
lake build RigidityReview.Solution
lake env lean checks/Verify.lean > audit.txt
diff -u checks/axioms.txt audit.txt
```

An empty diff confirms that the printed results agree with the reference audit. The optional comparison on a Linux system with bubblewrap uses the separate challenge.

```bash
lake build RigidityReview.Challenge
lake comparator
```

The challenge has one deliberate proof placeholder. Neither the main library nor the solution imports it. The comparison targets only `MillsCertificate.analytic_product`. The local replay in `checks/replay.txt` used separately exported modules, the Lean kernel and con-ron. The export hashes describe that run.

## Provenance

This problem arose during an attempt, directed by Yuri Odagiri, to have AI prove that every Mills number is irrational.

OpenAI Codex (GPT-6) developed the Lean proofs from a supplied research proposal, adapted existing libraries, checked the results and drafted the English paper. The manuscript was revised using AI feedback from Claude Code (Opus 5.5) and comments attributed to Gemini. The author has checked and understood part of the work. No independent human peer review is claimed.

## Credits and distribution

See `third_party/README.md` for the adapted sieve and detector sources. The original notices and Apache 2.0 terms are included. The Lean project is distributed under the [Apache License 2.0](LICENSE). The separate preprint is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The [second version](https://doi.org/10.5281/zenodo.25584571) and its TeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original submission metadata describes the earlier result for input bases at least three.
