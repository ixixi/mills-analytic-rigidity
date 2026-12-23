module

import MillsRigidity.WeakTree

open MillsRigidity Real Set Filter
open scoped Filter

-- Test the precise normalization in the manuscript.
example {c : ℝ} (T : WeakPrimeTree c) :
    Tendsto (fun p : ℕ => (T.children p).card * (log p)^2 / (p:ℝ)^(c-1))
      (atTop ⊓ 𝓟 T.labels) atTop := T.growth

-- Both routes from the stronger hypothesis give a weak test set.
example {c : ℝ} (hc : 1 < c) (T : PrimeTree c) :
    WeakBranches c T.paths ∧ WeakBranches c T.toWeak.paths :=
  ⟨(T.branches hc).weak hc,T.toWeak.branches hc⟩

-- The initial-level restriction must survive in the full classification.
example {c d : ℝ} {f : ℝ → ℝ} (T : WeakPrimeTree c) (hc : 1 < c) (hd : 1 < d)
    (hf : AnalyticOnNhd ℝ f (Ioi 1)) (hm : MapsTo f (W c) (W d))
    (hn : ¬ ∃ a, ∀ x : ℝ, 1 < x → f x = a) :
    ∃ s k : ℤ, 1 ≤ s ∧ 1 ≤ s+k ∧ d = c^s ∧ ∀ x : ℝ, 1 < x → f x = x^(c^k) := by
  rcases (T.classification hc hd hf).mp hm with ⟨a,_,ha⟩ | h
  · exact (hn ⟨a,ha⟩).elim
  · exact h

-- Check the product implication for unrelated input bases.
example {c : Fin 2 → ℝ} {d : ℝ} {F : (Fin 2 → ℝ) → ℝ}
    (hc : ∀ i, 1 < c i) (hd : 1 < d) (T : ∀ i, WeakPrimeTree (c i))
    (hF : AnalyticOnNhd ℝ F (Box 1)) (hm : MapsTo F (Grid (fun i => W (c i))) (W d))
    (hne : ∀ (i : Fin 2) (s : ℤ), 1 ≤ s → d ≠ c i ^ s) :
    ∃ a ∈ W d, ∀ x ∈ Box 1, F x = a := by
  rcases (WeakPrimeTree.productClassification hc hd T hF).mp hm with h | ⟨i,s,_,hs,_,he,_⟩
  · exact h
  · exact (hne i s hs he).elim

set_option pp.funBinderTypes true

#print MillsRigidity.WeakBranches
#print MillsRigidity.WeakPrimeTree

#check MillsRigidity.Branches.weak
#check MillsRigidity.WeakBranches.dilate
#check MillsRigidity.WeakBranches.backward_example
#check MillsRigidity.WeakBranches.alignment
#check MillsRigidity.WeakBranches.accumulation
#check MillsRigidity.WeakBranches.pointwise
#check MillsRigidity.WeakBranches.onTree
#check MillsRigidity.WeakBranches.onLog
#check MillsRigidity.WeakBranches.classification
#check MillsRigidity.WeakBranches.logProduct
#check MillsRigidity.WeakBranches.productClassification
#check MillsRigidity.PrimeTree.toWeak
#check MillsRigidity.WeakPrimeTree.label
#check MillsRigidity.WeakPrimeTree.in_L
#check MillsRigidity.WeakPrimeTree.ancestors
#check MillsRigidity.WeakPrimeTree.realize
#check MillsRigidity.WeakPrimeTree.representatives
#check MillsRigidity.WeakPrimeTree.branches
#check MillsRigidity.WeakPrimeTree.classification
#check MillsRigidity.WeakPrimeTree.productClassification

#print axioms MillsRigidity.Branches.weak
#print axioms MillsRigidity.WeakBranches.dilate
#print axioms MillsRigidity.WeakBranches.backward_example
#print axioms MillsRigidity.WeakBranches.alignment
#print axioms MillsRigidity.WeakBranches.accumulation
#print axioms MillsRigidity.WeakBranches.pointwise
#print axioms MillsRigidity.WeakBranches.onTree
#print axioms MillsRigidity.WeakBranches.onLog
#print axioms MillsRigidity.WeakBranches.classification
#print axioms MillsRigidity.WeakBranches.logProduct
#print axioms MillsRigidity.WeakBranches.productClassification
#print axioms MillsRigidity.PrimeTree.toWeak
#print axioms MillsRigidity.WeakPrimeTree.label
#print axioms MillsRigidity.WeakPrimeTree.in_L
#print axioms MillsRigidity.WeakPrimeTree.ancestors
#print axioms MillsRigidity.WeakPrimeTree.realize
#print axioms MillsRigidity.WeakPrimeTree.representatives
#print axioms MillsRigidity.WeakPrimeTree.branches
#print axioms MillsRigidity.WeakPrimeTree.classification
#print axioms MillsRigidity.WeakPrimeTree.productClassification
