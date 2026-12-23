module

public import MillsRigidity.WeakBranches

/-! Prime trees with the weaker growth condition of Section 2. -/
@[expose] public section
noncomputable section
open Real Filter Topology Set
open scoped Filter

namespace MillsRigidity

/-- The normalized number of children tends to infinity along the labels.
No rate of divergence is required. The values of children outside the
label set never enter the hypotheses or the construction. -/
structure WeakPrimeTree (c : ℝ) where
  labels : Set ℕ
  root : labels.Nonempty
  prime : ∀ p ∈ labels, Nat.Prime p
  children : ℕ → Finset ℕ
  two : ∀ p ∈ labels, 2 ≤ (children p).card
  edges : ∀ p ∈ labels, ∀ q ∈ children p, q ∈ labels ∧ Edge c p q
  growth : Tendsto (fun p : ℕ => (children p).card * (log p)^2 / (p:ℝ)^(c-1))
    (atTop ⊓ 𝓟 labels) atTop

/-- The original logarithmic lower bound implies the new limit for one
fixed choice of children at each label. -/
def PrimeTree.toWeak {c : ℝ} (T : PrimeTree c) : WeakPrimeTree c := by
  classical
  choose! S hS hcount hedges using T.children
  refine ⟨T.labels,T.root,T.prime,S,hS,hedges,?_⟩
  apply tendsto_atTop.mpr
  intro A
  let B := max A 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have ht : Tendsto (fun p : ℕ => log p) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_inf_principal.mpr
  filter_upwards [ht.eventually (eventually_ge_atTop (B*T.B))] with p hp
  intro hl
  have hpp : (1:ℝ) < p := by exact_mod_cast (T.prime p hl).one_lt
  have hlp := log_pos hpp
  apply le_trans (show A ≤ B from le_max_left _ _)
  rw [rpow_def_of_pos (zero_lt_one.trans hpp),le_div_iff₀ (exp_pos _)]
  calc
    _ = B * exp (c*log p-log p) := by ring_nf
    _ ≤ B * (T.B*log p*(S p).card) := mul_le_mul_of_nonneg_left (hcount p hl) hB.le
    _ = (S p).card * (B*T.B*log p) := by ring
    _ ≤ (S p).card * (log p * log p) := by gcongr
    _ = _ := by rw [sq]

namespace WeakPrimeTree

open PrimeTree (lo hi nest interval_label same_floor)

variable {c : ℝ} (T : WeakPrimeTree c)

/-- Reachability ensures every earlier level is controlled too. -/
def nodes : ℕ → Set ℕ
  | 0 => T.labels
  | n+1 => {q ∈ T.labels | ∃ p ∈ nodes n, q ∈ T.children p}

theorem label {n p : ℕ} (h : p ∈ T.nodes n) : p ∈ T.labels := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

def paths : Set ℝ := {u | ∀ n : ℕ, ⌊exp (c^n*u)⌋₊ ∈ T.nodes n}

theorem in_L : T.paths ⊆ L c := by
  intro u hu
  have H (n : ℕ) := T.prime _ (T.label (hu n))
  refine ⟨?_,fun n _ => H n⟩
  have h := H 0
  rw [pow_zero,one_mul] at h
  have hl : (2:ℝ) ≤ ⌊exp u⌋₊ := by exact_mod_cast h.two_le
  exact Real.one_lt_exp_iff.mp (lt_of_lt_of_le (by linarith) (Nat.floor_le (exp_pos _).le))

theorem ancestors (hc : 1 < c) {n p : ℕ} {u : ℝ} (hn : p ∈ T.nodes n)
    (h : lo c n p ≤ u ∧ u < hi c n p) :
    ∀ k ≤ n, ⌊exp (c^k*u)⌋₊ ∈ T.nodes k := by
  induction n generalizing p with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    rwa [interval_label hc (T.prime _ (T.label hn)) h]
  | succ n ih =>
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rwa [interval_label hc (T.prime _ (T.label hn)) h]
    obtain ⟨q,hq,hchild⟩ := hn.2
    have he := (T.edges q (T.label hq) p hchild).2
    have hnest := nest (n := n) hc he
    exact ih hq ⟨hnest.1.trans h.1,h.2.trans hnest.2⟩ k (by omega)

theorem realize (hc : 1 < c) {n p : ℕ} (hn : p ∈ T.nodes n) :
    ∃ u ∈ T.paths, ⌊exp (c^n*u)⌋₊ = p := by
  have ex (p : T.labels) : ∃ q : T.labels, q.val ∈ T.children p := by
    have hS := T.two p p.property
    have hs := T.edges p p.property
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (by omega : 0 < (T.children p).card)
    exact ⟨⟨q,(hs q hq).1⟩,hq⟩
  choose next he using ex
  let r : ℕ → T.labels := fun i => Nat.rec ⟨p,T.label hn⟩ (fun _ q => next q) i
  have edge (i : ℕ) : Edge c (r i).val (r (i+1)).val :=
    (T.edges _ (r i).property _ (he (r i))).2
  have hr (i : ℕ) : (r i).val ∈ T.nodes (n+i) := by
    induction i with
    | zero => exact hn
    | succ i ih => exact ⟨(r (i+1)).property, (r i).val, ih, he (r i)⟩
  let l (i : ℕ) := lo c (n+i) (r i).val
  let b (i : ℕ) := hi c (n+i) (r i).val
  have hl : Monotone l := monotone_nat_of_le_succ fun i => (nest (n := n+i) hc (edge i)).1
  have hb : StrictAnti b := strictAnti_nat_of_succ_lt fun i => (nest (n := n+i) hc (edge i)).2
  have hlb (i : ℕ) : l i ≤ b i := by
    have hp := (T.prime _ (r i).property).pos
    have cp := zero_lt_one.trans hc
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp)
      (by linarith)) (pow_pos cp _).le
  obtain ⟨u,hlo,hhi⟩ := exists_between_of_forall_le (range_nonempty l) (range_nonempty b)
    (by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact (hl (le_max_left i j)).trans
        ((hlb _).trans (hb.antitone (le_max_right i j))))
  have hu (i : ℕ) : l i ≤ u ∧ u < b i := ⟨hlo (mem_range_self i),
    lt_of_le_of_lt (hhi (mem_range_self (i+1))) (hb (Nat.lt_succ_self i))⟩
  have h0 : lo c n p ≤ u ∧ u < hi c n p := hu 0
  refine ⟨u,?_,interval_label hc (T.prime _ (T.label hn)) h0⟩
  intro k
  rcases le_total k n with hkn|hkn
  · exact T.ancestors hc hn h0 k hkn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [interval_label hc (T.prime _ (r i).property) (show lo c (n+i) (r i).val ≤ u ∧
    u < hi c (n+i) (r i).val from hu i)]
  exact hr i

/-- Every chosen child has a representative in the same parent,
irrespective of the rate in the growth condition. -/
theorem representatives (hc : 1 < c) {u : ℝ} (hu : u ∈ T.paths) (n : ℕ) :
    ∀ q ∈ T.children ⌊exp (c^n*u)⌋₊, ∃ y ∈ T.paths,
      |c^n*(y-u)| ≤ 2 / exp (c^n*u) ∧ ⌊exp (c*c^n*y)⌋₊ = q := by
  intro q hq
  let p := ⌊exp (c^n*u)⌋₊
  have hn : p ∈ T.nodes n := hu n
  have hp := T.prime p (T.label hn)
  have hs := T.edges p (T.label hn)
  have ex : ∃ y ∈ T.paths, ⌊exp (c*c^n*y)⌋₊ = q ∧ ⌊exp (c^n*y)⌋₊ = p := by
    have hq' : q ∈ T.nodes (n+1) := ⟨(hs q hq).1,p,hn,hq⟩
    obtain ⟨y,hy,he⟩ := T.realize hc hq'
    refine ⟨y,hy,by rwa [← pow_succ'],?_⟩
    have hnest := nest (n := n) hc (hs q hq).2
    have cp := zero_lt_one.trans hc
    have qp : 0 < (q:ℝ) := by exact_mod_cast (T.prime q (hs q hq).1).pos
    rw [Nat.floor_eq_iff (exp_pos _).le, ← Real.log_le_iff_le_exp qp,
      ← Real.lt_log_iff_exp_lt (by positivity), mul_comm (c^(n+1))] at he
    exact interval_label hc hp ⟨hnest.1.trans ((div_le_iff₀ (pow_pos cp _)).mpr he.1),
      ((lt_div_iff₀ (pow_pos cp _)).mpr he.2).trans hnest.2⟩
  obtain ⟨y,hy,he,hy'⟩ := ex
  refine ⟨y,hy,?_,he⟩
  rw [mul_sub]
  exact (same_floor hp rfl hy').1

/-- The normalized count at p controls the count at the true logarithmic
scale P. The constant exp c absorbs the floor in the parent. -/
private theorem transfer {c P B : ℝ} {p : ℕ} (hc : 1 < c) (hp : Nat.Prime p)
    (he : ⌊exp P⌋₊ = p) (hB : 0 < B) (S : Finset ℕ)
    (h : B * exp c ≤ S.card * (log p)^2 / (p:ℝ)^(c-1)) :
    B * exp (c*P-P) ≤ P^2 * S.card := by
  obtain ⟨_,hlo,hhi⟩ := same_floor hp he he
  have cp := zero_lt_one.trans hc
  have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have lp := log_pos pp
  rw [rpow_def_of_pos (zero_lt_one.trans pp)] at h
  calc
    _ ≤ B * (exp c * exp (log p * (c-1))) := by
      apply mul_le_mul_of_nonneg_left _ hB.le
      rw [← exp_add,exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hhi cp.le]
    _ ≤ S.card * (log p)^2 := by
      rw [← mul_assoc]
      exact (le_div_iff₀ (exp_pos _)).mp h
    _ ≤ _ := by rw [mul_comm (P^2)]; gcongr

/-- A weak prime tree supplies representatives with every required
multiplier, at every sufficiently large stage along each path. -/
theorem branches (hc : 1 < c) : WeakBranches c T.paths := by
  obtain ⟨p₀,h₀⟩ := T.root
  obtain ⟨x,hx,_⟩ := T.realize hc (n := 0) (p := p₀) h₀
  refine ⟨⟨x,hx⟩,T.in_L,fun u hu B hB => ?_⟩
  have ht : Tendsto (fun n : ℕ => ⌊exp (c^n*u)⌋₊) atTop (atTop ⊓ 𝓟 T.labels) :=
    tendsto_inf.mpr ⟨tendsto_nat_floor_atTop.comp
      (Real.tendsto_exp_atTop.comp (parents_grow hc (T.in_L hu).1)),
      tendsto_principal.mpr (Eventually.of_forall fun n => T.label (hu n))⟩
  filter_upwards [(T.growth.comp ht).eventually (eventually_ge_atTop (B * exp c))] with n hn'
  let p := ⌊exp (c^n*u)⌋₊
  let S := T.children p
  have hn : p ∈ T.nodes n := hu n
  have hp := T.prime p (T.label hn)
  have hS := T.two p (T.label hn)
  have hs := T.edges p (T.label hn)
  choose! y hy hdist hq using T.representatives hc hu n
  exact ⟨S,y,hS,transfer hc hp rfl hB S hn',fun q h =>
    ⟨T.prime _ (hs q h).1,hy q h,hdist q h,hq q h⟩⟩

/-- The weak prime-tree criterion for one variable. -/
theorem classification (T : WeakPrimeTree c) {d : ℝ} {f : ℝ → ℝ} (hc : 1 < c) (hd : 1 < d)
    (hf : AnalyticOnNhd ℝ f (Ioi 1)) :
    MapsTo f (W c) (W d) ↔
      (∃ a ∈ W d, ∀ x : ℝ, 1 < x → f x = a) ∨
      ∃ s k : ℤ, 1 ≤ s ∧ 1 ≤ s+k ∧ d = c^s ∧ ∀ x : ℝ, 1 < x → f x = x ^ (c^k) :=
  WeakBranches.classification hc hd (T.branches hc) hf

/-- Theorem 4.3. The full equivalence for finite products under the weaker
asymptotic count, with the initial-level restriction unchanged. -/
theorem productClassification {ι : Type*} [Fintype ι] {c : ι → ℝ} {d : ℝ}
    {F : (ι → ℝ) → ℝ} (hc : ∀ i, 1 < c i) (hd : 1 < d)
    (T : ∀ i, WeakPrimeTree (c i)) (hF : AnalyticOnNhd ℝ F (Box 1)) :
    MapsTo F (Grid (fun i => W (c i))) (W d) ↔
      (∃ b ∈ W d, ∀ x ∈ Box 1, F x = b) ∨
      ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ 1 ≤ s+k ∧ d = c i ^ s ∧
        ∀ x ∈ Box 1, F x = (x i) ^ (c i ^ k) :=
  WeakBranches.productClassification hc hd (fun i => (T i).branches (hc i)) hF

end WeakPrimeTree
end MillsRigidity
