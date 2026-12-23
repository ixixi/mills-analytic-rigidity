module

import MillsRigidity.OpenDomain

open MillsRigidity Real Set Filter

-- A local test includes only inputs lying in the domain. For base 3
-- in each coordinate, base 2 at the output forces local constancy.
example {Ω : Set (Fin 2 → ℝ)} {F : (Fin 2 → ℝ) → ℝ}
    (hΩ : Ω ⊆ Box 1) (ho : IsOpen Ω) (hi : IsConnected Ω)
    (hne : (Ω ∩ Grid (fun _ => exp '' cubeTree.toWeak.paths)).Nonempty)
    (hF : AnalyticOnNhd ℝ F Ω) (hm : MapsTo F (Ω ∩ Grid (fun _ => W 3)) (W 2)) :
    ∃ b, ∀ x ∈ Ω, F x = b := by
  by_contra hn
  obtain ⟨_,s,_,hs,he,_⟩ := WeakPrimeTree.openDomain
    (c:=fun _ : Fin 2 => 3) (fun _ => by norm_num) (by norm_num : (1:ℝ) < 2)
    (fun _ => cubeTree.toWeak) hΩ ho hi hne hF hm hn
  have h := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 3) hs
  rw [zpow_one,← he] at h
  norm_num at h

-- Every prime interval has the local cube-root inclusion.
example : MapsTo (fun x : ℝ => x ^ (1/3 : ℝ)) (Ioo 2 3 ∩ W 3) (W 3) := by
  simpa [show (2:ℝ)+1 = 3 by norm_num] using cubeRoot_prime_section Nat.prime_two

-- There is no alternative pair of indices satisfying the global restriction.
example : ∀ᶠ p : ℕ in atTop, Nat.Prime p →
    ¬ ∃ s k : ℤ, 1 ≤ s ∧ 1 ≤ s+k ∧ (3:ℝ) = 3^s ∧
      ∀ x ∈ Ioo (p:ℝ) (p+1), x^(1/3:ℝ) = x ^ ((3:ℝ)^k) := by
  filter_upwards [cubeRoot_openDomain] with p hp using fun h => (hp h).2.2.2.2.2.2.2

set_option pp.funBinderTypes true

#check MillsRigidity.WeakBranches.restrict
#check MillsRigidity.WeakBranches.localPhase
#check MillsRigidity.WeakBranches.onInterval
#check MillsRigidity.WeakBranches.logGrid
#check MillsRigidity.WeakBranches.logDomain
#check MillsRigidity.WeakBranches.openDomainOnGrid
#check MillsRigidity.WeakBranches.openDomain
#check MillsRigidity.Branches.openDomain
#check MillsRigidity.WeakPrimeTree.openDomain
#check MillsRigidity.PrimeTree.openDomain
#check MillsRigidity.cubeRoot_prime_section
#check MillsRigidity.cubeRoot_openDomain

#print axioms MillsRigidity.WeakBranches.restrict
#print axioms MillsRigidity.WeakBranches.localPhase
#print axioms MillsRigidity.WeakBranches.onInterval
#print axioms MillsRigidity.WeakBranches.logGrid
#print axioms MillsRigidity.WeakBranches.logDomain
#print axioms MillsRigidity.WeakBranches.openDomainOnGrid
#print axioms MillsRigidity.WeakBranches.openDomain
#print axioms MillsRigidity.Branches.openDomain
#print axioms MillsRigidity.WeakPrimeTree.openDomain
#print axioms MillsRigidity.PrimeTree.openDomain
#print axioms MillsRigidity.cubeRoot_prime_section
#print axioms MillsRigidity.cubeRoot_openDomain
