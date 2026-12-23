module

public import MillsRigidity.SeveralVariables

/-! The weaker branching criterion of Section 2. The two prime
counts exclude an intermediate output level once the number of available
children beats every fixed multiple of exp(R-P) / P². -/
@[expose] public section
noncomputable section
open Real Filter Topology Set Function

namespace MillsRigidity

/-- Every positive multiplier works eventually. The threshold may depend
on the point and the multiplier. Representatives need only lie in E. -/
def WeakBranches (c : ℝ) (E : Set ℝ) : Prop :=
  E.Nonempty ∧ E ⊆ L c ∧ ∀ u ∈ E, ∀ B : ℝ, 0 < B →
    ∀ᶠ n : ℕ in atTop, let P := c^n*u
      ∃ (S : Finset ℕ) (y : ℕ → ℝ), 2 ≤ S.card ∧
        B*exp (c*P-P) ≤ P^2*S.card ∧
        ∀ q ∈ S, Nat.Prime q ∧ y q ∈ E ∧
          |c^n*(y q-u)| ≤ 2 / exp P ∧ ⌊exp (c*c^n*y q)⌋₊ = q

theorem Branches.weak {c : ℝ} {E : Set ℝ} (h : Branches c E) (hc : 1 < c) :
    WeakBranches c E := by
  refine ⟨h.1,h.2.1,fun u hu B hB => ?_⟩
  obtain ⟨A,_,he⟩ := h.2.2 u hu
  have hu' := (h.2.1 hu).1
  filter_upwards [he,(parents_grow hc hu').eventually (eventually_ge_atTop (B*A))]
    with n hn hlarge
  obtain ⟨S,y,hS,hl,hy⟩ := hn
  refine ⟨S,y,hS,?_,hy⟩
  have hp := mul_pos (pow_pos (zero_lt_one.trans hc) n) hu'
  calc
    _ ≤ B * (A * (c^n*u) * S.card) := mul_le_mul_of_nonneg_left hl hB.le
    _ = B*A * (c^n*u) * S.card := by ring
    _ ≤ (c^n*u)*(c^n*u) * S.card := by gcongr
    _ = _ := by rw [sq]

/-- Discarding finitely many input levels preserves the branching estimates. -/
theorem WeakBranches.dilate {c : ℝ} {E : Set ℝ} (h : WeakBranches c E) (hc : 1 < c) (a : ℕ) :
    WeakBranches c ((fun u => c ^ a * u) '' E) := by
  refine ⟨h.1.image _, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact forward hc (h.2.1 hu) a
  rintro _ ⟨u, hu, rfl⟩
  intro B hB
  have he := h.2.2 u hu B hB
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro n hn
  obtain ⟨S, y, hS, hcard, hy⟩ := hN (n+a) (by omega)
  refine ⟨S, fun q => c ^ a * y q, hS, ?_, ?_⟩
  · simpa only [pow_add, mul_assoc] using hcard
  intro q hq
  obtain ⟨hp, hm, hdist, heq⟩ := hy q hq
  refine ⟨hp, ⟨y q, hm, rfl⟩, ?_, ?_⟩
  · simpa only [← mul_sub, pow_add, mul_assoc] using hdist
  · simpa only [pow_add, mul_assoc] using heq

/-- On some test set even an arbitrarily long backward shift is allowed.
The same map fails the inclusion on the whole logarithmic input set. -/
theorem WeakBranches.backward_example {c : ℝ} {E : Set ℝ} (h : WeakBranches c E) (hc : 1 < c)
    (a : ℕ) :
    let k : ℤ := -((a : ℤ) + 1)
    let f := fun u : ℝ => exp (c ^ k * u)
    (∃ E' : Set ℝ, WeakBranches c E' ∧ MapsTo f E' (W c)) ∧ ¬ MapsTo f (L c) (W c) := by
  have cp := zero_lt_one.trans hc
  constructor
  · refine ⟨_, h.dilate hc (a+1), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [exp_mem_W, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ cp.ne',
      Nat.cast_add, Nat.cast_one, neg_add_cancel, zpow_zero, one_mul]
    exact h.2.1 hu
  · intro hf
    have hind := firstLevel hc (h.1.mono h.2.1) (s := 1) (k := -((a : ℤ) + 1))
      (fun u hu => by rw [zpow_one]; exact exp_mem_W.mp (hf hu))
    omega

namespace WeakBranches

variable {c d u : ℝ} {E : Set ℝ} {f : ℝ → ℝ}

private theorem contradiction {P R δ C S : ℝ} (hδ : 0 < δ)
    (lower : (C^2/δ^2 + 1)*exp (R-P) ≤ P^2*S)
    (upper : S*(δ*P)^2 ≤ C^2*exp (R-P)) : False := by
  have he := mul_le_mul_of_nonneg_left lower (sq_nonneg δ)
  rw [← mul_assoc, mul_add, mul_div_cancel₀ _ (sq_pos_of_pos hδ).ne'] at he
  linarith only [he,upper,mul_pos (sq_pos_of_pos hδ) (exp_pos (R-P))]

/-- The comparison is local in the input. Both prime counts are supplied
by the same diameter bound as for the stronger branching condition. -/
theorem alignment {g : ℝ → ℝ}
    (hc : 1 < c) (hd : 1 < d) (tree : WeakBranches c E)
    (map : ∀ᶠ y in 𝓝 u, y ∈ E → g y ∈ L d) (hu : u ∈ E) (reg : Regular g u) :
    Aligned c d u (g u) := by
  obtain ⟨L,hL,U,hU,hreg⟩ := reg
  have up := (tree.2.1 hu).1
  have vp := (map.self_of_nhds hu).1
  let K := max c (max (c*L*u/g u) (c*L*g u/u))
  have hk : c ≤ K := le_max_left _ _
  let C := 9 * (4 * exp 1 * exp 1 * K + 1)
  intro δ hδ
  obtain ⟨N,_,sieve⟩ := primeDiameter
  have ht := parents_grow hc up
  have hbr := tree.2.2 u hu (C^2/δ^2 + 1) (by positivity)
  filter_upwards [hbr, near_parent hc up (inter_mem hU map),
    (Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop (2*K)),
    (Real.tendsto_exp_atTop.comp (ht.const_mul_atTop hδ)).eventually (eventually_ge_atTop N)]
    with n hn hnear hlarge hN
  obtain ⟨S,y,_,lower,hs⟩ := hn
  intro j hj h₁ h₂
  have hm := pow_pos (zero_lt_one.trans hc) n
  have hD := pow_pos (zero_lt_one.trans hd) j
  have hp := mul_pos hm up
  have hdp := mul_pos hδ hp
  have huy (q) (hq : q ∈ S) := hnear (y q) (hs q hq).2.2.1
  have scale {y z : ℝ} := scaled_regular (y := y) (z := z) hc up vp hL
    (show c*L*u/g u ≤ K from (le_max_left _ _).trans (le_max_right _ _))
    (show c*L*g u/u ≤ K from (le_max_right _ _).trans (le_max_right _ _))
    hm hD (by linarith only [h₁,hdp]) (by linarith only [h₂,hdp]) (g := g)
  apply contradiction (C := C) hδ lower
  apply admissible (hc.le.trans hk) hlarge hp hδ hN sieve h₁ h₂ S
    (fun q => c^n*(y q-u)) (fun q => d^j*g (y q)) (fun q => c*c^n*y q)
  · intro q hq
    exact ⟨(hs q hq).1,(hs q hq).2.2.2,((huy q hq).2 (hs q hq).2.1).2 j hj⟩
  · exact fun q hq => (hs q hq).2.2.1
  · exact fun q hq => (scale (hreg _ (huy q hq).1 u (mem_of_mem_nhds hU))).1
  · intro q hq
    rw [← mul_assoc, ← mul_sub, mul_assoc c, abs_mul, abs_of_pos (zero_lt_one.trans hc)]
    exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  · intro q hq r hr
    exact (scale (hreg _ (huy q hq).1 _ (huy r hr).1)).2

theorem accumulation (hc : 1 < c) (tree : WeakBranches c E) (hu : u ∈ E) :
    ∃ᶠ y in 𝓝[≠] u, y ∈ E := by
  rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
  intro U hU ho
  have h := tree.2.2 u hu 1 zero_lt_one
  obtain ⟨n,⟨S,y,hS,_,hs⟩,hnear⟩ :=
    (h.and (near_parent hc (tree.2.1 hu).1 (ho.mem_nhds hU))).exists
  by_contra hno
  have sub : S ⊆ {⌊exp (c*c^n*u)⌋₊} := by
    intro q hq
    obtain ⟨_,hy,hb,he⟩ := hs q hq
    have hye : y q = u := by
      by_contra hn
      exact hno ⟨y q,hnear _ hb,hy,hn⟩
    rw [hye] at he
    exact Finset.mem_singleton.mpr he.symm
  have hle := Finset.card_le_card sub
  rw [Finset.card_singleton] at hle
  omega

theorem pointwise (hc : 1 < c) (hd : 1 < d) (tree : WeakBranches c E)
    (hf : AnalyticOnNhd ℝ f (Ioi 0)) (map : ∀ x ∈ E, f x ∈ W d)
    (hu : u ∈ E) (hne : deriv f u ≠ 0) :
    (∃ s : ℤ, 1 ≤ s ∧ d = c^s) ∧ ∃ k : ℤ, f u = exp (c^k*u) := by
  have hp := (tree.2.1 hu).1
  have h := alignment hc hd tree (g := fun x => log (f x))
    (Eventually.of_forall fun y hy => log_mem_L (map y hy)) hu (regular_log (hf u hp) (map u hu).1 hne)
  obtain ⟨hs,k,hk⟩ := phase hc hd hp (log_pos (map u hu).1) h
  exact ⟨hs,k,by rw [← hk,exp_log (zero_lt_one.trans (map u hu).1)]⟩

/-- No lower bound on s+k is asserted for a test on the selected tree alone. -/
theorem onTree (hc : 1 < c) (hd : 1 < d) (tree : WeakBranches c E)
    (hf : AnalyticOnNhd ℝ f (Ioi 0)) (map : ∀ x ∈ E, f x ∈ W d)
    (hn : ¬ ∃ a, ∀ x : ℝ, 0 < x → f x = a) :
    ∃ s k : ℤ, 1 ≤ s ∧ d = c^s ∧ ∀ x : ℝ, 0 < x → f x = exp (c^k*x) := by
  have ex : ∃ u ∈ E, deriv f u ≠ 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := tree.1
    have eq : EqOn (deriv f) (fun _ => 0) (Ioi 0) :=
      hf.deriv.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        isPreconnected_Ioi (tree.2.1 hx).1 ((accumulation hc tree hx).mono h)
    exact hn (isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt) eq)
  obtain ⟨u,hu,hne⟩ := ex
  have hp := (tree.2.1 hu).1
  obtain ⟨⟨s,hs,hc'⟩,k,hk⟩ := pointwise hc hd tree hf map hu hne
  have hl := lock hc (hf u hp).continuousAt continuousAt_id hp hk
  have hnz := (hf.deriv u hp).continuousAt.eventually_ne hne
  have hg : AnalyticOnNhd ℝ (fun x : ℝ => exp (c^k*x)) (Ioi 0) := by
    intro x _
    exact analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
  refine ⟨s,k,hs,hc',fun x hx => ?_⟩
  apply hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_Ioi
    (show u ∈ Ioi (0:ℝ) from hp) _ hx
  apply ((accumulation hc tree hu).and_eventually ((hl.and hnz).filter_mono nhdsWithin_le_nhds)).mono
  rintro y ⟨hy,hl',hd'⟩
  obtain ⟨l,h⟩ := (pointwise hc hd tree hf map hy hd').2
  rwa [hl' l h] at h

theorem onLog (hc : 1 < c) (hd : 1 < d) (tree : WeakBranches c E)
    (hf : AnalyticOnNhd ℝ f (Ioi 0)) (map : ∀ x ∈ L c, f x ∈ W d)
    (hn : ¬ ∃ a, ∀ x : ℝ, 0 < x → f x = a) :
    ∃ s k : ℤ, 1 ≤ s ∧ 1 ≤ s+k ∧ d = c^s ∧ ∀ x : ℝ, 0 < x → f x = exp (c^k*x) := by
  obtain ⟨s,k,hs,hc',he⟩ := onTree hc hd tree hf (fun _ hx => map _ (tree.2.1 hx)) hn
  refine ⟨s,k,hs,firstLevel hc (tree.1.mono tree.2.1) ?_,hc',he⟩
  intro y hy
  rw [← exp_mem_W, ← hc', ← he y hy.1]
  exact map y hy

/-- One-variable classification under the weak branching hypothesis. -/
theorem classification (hc : 1 < c) (hd : 1 < d) (tree : WeakBranches c E)
    (hf : AnalyticOnNhd ℝ f (Ioi 1)) :
    MapsTo f (W c) (W d) ↔
      (∃ a ∈ W d, ∀ x : ℝ, 1 < x → f x = a) ∨
      ∃ s k : ℤ, 1 ≤ s ∧ 1 ≤ s+k ∧ d = c^s ∧ ∀ x : ℝ, 1 < x → f x = x ^ (c^k) := by
  constructor
  · intro h
    have ha : AnalyticOnNhd ℝ (fun x => f (exp x)) (Ioi 0) :=
      fun x hx => (hf _ (one_lt_exp_iff.mpr hx)).comp analyticAt_rexp
    have hm : ∀ u ∈ L c, f (exp u) ∈ W d := fun _ hu => h (exp_mem_W.mpr hu)
    by_cases hn : ∃ a, ∀ x : ℝ, 0 < x → f (exp x) = a
    · obtain ⟨a,he⟩ := hn
      obtain ⟨u,hu⟩ := tree.1.mono tree.2.1
      exact .inl ⟨a,he u hu.1 ▸ hm u hu,fun x hx => by
        simpa only [exp_log (zero_lt_one.trans hx)] using he (log x) (log_pos hx)⟩
    obtain ⟨s,k,hs,hk,hd',he⟩ := onLog hc hd tree ha hm hn
    refine .inr ⟨s,k,hs,hk,hd',fun x hx => ?_⟩
    rw [rpow_def_of_pos (zero_lt_one.trans hx),mul_comm]
    simpa only [exp_log (zero_lt_one.trans hx)] using he (log x) (log_pos hx)
  · rintro (⟨a,ha,he⟩|⟨s,k,hs,hk,rfl,he⟩) x hx
    · rw [he x hx.1]; exact ha
    · rw [he x hx.1]; exact sufficient hc hs hk hx

section Product

variable {ι : Type*} [Fintype ι] {c : ι → ℝ} {E : ι → Set ℝ} {d : ℝ} {F : (ι → ℝ) → ℝ}

theorem logProduct (hc : ∀ i, 1 < c i) (hd : 1 < d) (T : ∀ i, WeakBranches (c i) (E i))
    (hF : AnalyticOnNhd ℝ F (Box 0))
    (hm : ∀ x ∈ Grid (fun i => L (c i)), F x ∈ W d) :
    (∃ b ∈ W d, ∀ x ∈ Box 0, F x = b) ∨
    ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ 1 ≤ s+k ∧ d = c i ^ s ∧
      ∀ x ∈ Box 0, F x = exp (c i ^ k * x i) := by
  classical
  have hsub (i) : E i ⊆ L (c i) := (T i).2.1
  have hp (i) : E i ⊆ Ioi 0 := fun _ hx => (hsub i hx).1
  have pos {x} (hx : x ∈ Grid E) : x ∈ Box 0 := fun i => hp i (hx i)
  have acc (i) (u) (hu : u ∈ E i) := accumulation (hc i) (T i) hu
  have exist (i) : (E i).Nonempty := (T i).1
  choose a ha using exist
  have ha' : a ∈ Grid E := ha
  by_cases hconst : ∀ z ∈ Grid E, ∀ i, ∃ b, ∀ t : ℝ, 0 < t → F (update z i t) = b
  · have he : EqOn F (fun _ => F a) (Box 0) :=
      grid_identity hF analyticOnNhd_const hp acc ha'
        (Eventually.of_forall fun _ hx => grid_constant hconst hp ha' hx)
    exact .inl ⟨F a,hm a (fun i => hsub i (ha i)),fun _ hx => he hx⟩
  right
  obtain ⟨z,hz,i,hn⟩ : ∃ z ∈ Grid E, ∃ i, ¬ ∃ b, ∀ t : ℝ, 0 < t → F (update z i t) = b := by
    simpa only [not_forall,exists_prop] using hconst
  have applySlice (x : ι → ℝ) (hx : x ∈ Grid E)
      (hn : ¬ ∃ b, ∀ t : ℝ, 0 < t → F (update x i t) = b) :=
    onLog (hc i) hd (T i) (slices hF (pos hx) i)
      (fun t ht => hm _ (put (E := fun j => L (c j)) (fun j => hsub j (hx j)) i ht)) hn
  obtain ⟨s,k,hs,hk,hbase,he⟩ := applySlice z hz hn
  have cp := zero_lt_one.trans (hc i)
  have hp' : 0 < c i ^ k := zpow_pos cp _
  have hz1 : F z = exp (c i ^ k * z i) := by simpa using he _ (pos hz i)
  have hl := lock (hc i) (hF z (pos hz)).continuousAt
    (continuous_apply i).continuousAt (pos hz i) hz1
  have cont (t : ℝ) (ht : 0 < t) : ContinuousAt (fun y => F (update y i t)) z :=
    by
      have hu : ContinuousAt (fun y : ι → ℝ => update y i t) z :=
        continuousAt_id.update i (continuousAt_const (y := t))
      exact ContinuousAt.comp (f := fun y : ι → ℝ => update y i t) (g := F) (x := z)
        (hF _ (putBox (pos hz) i ht)).continuousAt hu
  have hne : F (update z i 1) - F (update z i 2) ≠ 0 := by
    rw [he _ zero_lt_one, he _ (by norm_num)]
    exact sub_ne_zero.mpr (exp_lt_exp.mpr (by linarith)).ne
  have hdif := ((cont 1 zero_lt_one).sub (cont 2 (by norm_num))).eventually_ne hne
  have hg : AnalyticOnNhd ℝ (fun x : ι → ℝ => exp (c i ^ k * x i)) (Box 0) := by
    intro x _
    exact analyticAt_rexp.comp (analyticAt_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt x))
  refine ⟨i,s,k,hs,hk,hbase,fun x hx => ?_⟩
  apply grid_identity hF hg hp acc hz _ hx
  filter_upwards [hl,hdif] with y hy hdiff
  intro hye
  have hn' : ¬ ∃ b, ∀ t : ℝ, 0 < t → F (update y i t) = b := by
    rintro ⟨b,hb⟩
    exact hdiff (sub_eq_zero.mpr ((hb 1 zero_lt_one).trans (hb 2 (by norm_num)).symm))
  obtain ⟨_,l,_,_,_,he'⟩ := applySlice y hye hn'
  have hyl : F y = exp (c i ^ l * y i) := by simpa using he' _ (pos hye i)
  rwa [hy l hyl] at hyl

/-- Product classification on the original positive domain. -/
theorem productClassification (hc : ∀ i, 1 < c i) (hd : 1 < d) (T : ∀ i, WeakBranches (c i) (E i))
    (hF : AnalyticOnNhd ℝ F (Box 1)) :
    MapsTo F (Grid (fun i => W (c i))) (W d) ↔
      (∃ b ∈ W d, ∀ x ∈ Box 1, F x = b) ∨
      ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ 1 ≤ s+k ∧ d = c i ^ s ∧
        ∀ x ∈ Box 1, F x = (x i) ^ (c i ^ k) := by
  constructor
  · intro hm
    let e := fun x : ι → ℝ => fun i => exp (x i)
    let l := fun x : ι → ℝ => fun i => log (x i)
    have he : AnalyticOnNhd ℝ (F ∘ e) (Box 0) := by
      intro x hx
      have ha : AnalyticAt ℝ e x := by
        apply AnalyticAt.pi (f := fun (i : ι) (x : ι → ℝ) => exp (x i))
        intro i
        exact analyticAt_rexp.comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt x)
      exact (hF (e x) (fun i => one_lt_exp_iff.mpr (hx i))).comp ha
    have hl {x : ι → ℝ} (hx : x ∈ Box 1) : l x ∈ Box 0 := fun i => log_pos (hx i)
    have hid {x : ι → ℝ} (hx : x ∈ Box 1) : (F ∘ e) (l x) = F x := by
      have h : e (l x) = x := funext fun i => exp_log (zero_lt_one.trans (hx i))
      rw [Function.comp_apply,h]
    rcases logProduct hc hd T he (fun x hx => hm (fun i => exp_mem_W.mpr (hx i))) with
      ⟨b,hb,h⟩ | ⟨i,s,k,hs,hk,hb,h⟩
    · exact .inl ⟨b,hb,fun x hx => (hid hx).symm.trans (h _ (hl hx))⟩
    · refine .inr ⟨i,s,k,hs,hk,hb,fun x hx => ?_⟩
      rw [rpow_def_of_pos (zero_lt_one.trans (hx i)),mul_comm]
      exact (hid hx).symm.trans (h _ (hl hx))
  · rintro (⟨b,hb,h⟩|⟨i,s,k,hs,hk,rfl,h⟩) x hx
    · rw [h x (fun i => (hx i).1)]; exact hb
    · rw [h x (fun j => (hx j).1)]; exact sufficient (hc i) hs hk (hx i)

end Product
end WeakBranches
end MillsRigidity
