module

public import MillsRigidity.WeakTree
public import MillsRigidity.Backward

/-! The local classification of Section 4. The input domain need only
contain a point of the selected product. The exponent index may be negative
without any restriction from the first input level. -/
@[expose] public section
noncomputable section
open Real Filter Topology Set Function

namespace MillsRigidity

namespace WeakBranches

variable {c d : ℝ} {E I : Set ℝ} {f : ℝ → ℝ}

/-- At an interior point, all representatives of sufficiently late
generations already belong to the smaller test set. -/
theorem restrict (hc : 1 < c) (tree : WeakBranches c E) (ho : IsOpen I)
    (hne : (E ∩ I).Nonempty) : WeakBranches c (E ∩ I) := by
  refine ⟨hne,fun _ hx => tree.2.1 hx.1,?_⟩
  rintro u ⟨hu,hui⟩ B hB
  filter_upwards [tree.2.2 u hu B hB,near_parent hc (tree.2.1 hu).1
    (ho.mem_nhds hui)] with n hn hnear
  obtain ⟨S,y,hS,hl,hy⟩ := hn
  refine ⟨S,y,hS,hl,fun q hq => ?_⟩
  obtain ⟨hp,he,hb,hf⟩ := hy q hq
  exact ⟨hp,⟨he,hnear _ hb⟩,hb,hf⟩

/-- The local phase assertion in Section 3 only uses C¹ regularity. At
a regular point the same integer controls all nearby points of the test set. -/
theorem localPhase (hc : 1 < c) (hd : 1 < d) (tree : WeakBranches c E)
    (ho : IsOpen I) (hf : ContDiffOn ℝ 1 f I) (hm : MapsTo f (I ∩ E) (L d))
    {u : ℝ} (hu : u ∈ I ∩ E) (hne : deriv f u ≠ 0) :
    ∃ s k : ℤ, 1 ≤ s ∧ d = c^s ∧ f u = c^k*u ∧
      ∀ᶠ y in 𝓝 u, y ∈ E → f y = c^k*y ∧ log (f y/y)/log c = k := by
  have hf' := hf.contDiffAt (ho.mem_nhds hu.1)
  obtain ⟨K,hK,V,hV,hr⟩ := regular_of_strict (hf'.hasStrictDerivAt one_ne_zero) hne
  have h : ∀ᶠ y in 𝓝 u, y ∈ E →
      (∃ s : ℤ, 1 ≤ s ∧ d = c^s) ∧ ∃ k : ℤ, f y = c^k*y := by
    filter_upwards [ho.mem_nhds hu.1,eventually_eventually_nhds.mpr hV] with y hy hv
    intro he
    have ha : ∀ᶠ z in 𝓝 y, z ∈ E → f z ∈ L d := by
      filter_upwards [ho.mem_nhds hy] with z hz using fun hze => hm ⟨hz,hze⟩
    exact phase hc hd (tree.2.1 he).1 (hm ⟨hy,he⟩).1
      (alignment hc hd tree ha he ⟨K,hK,V,hv,hr⟩)
  obtain ⟨⟨s,hs,hb⟩,k,hk⟩ := h.self_of_nhds hu.2
  have hl := lock hc hf'.continuousAt.rexp continuousAt_id (tree.2.1 hu.2).1
    (Real.exp_eq_exp.mpr hk)
  refine ⟨s,k,hs,hb,hk,?_⟩
  filter_upwards [h,hl] with y hy hl'
  intro he
  obtain ⟨l,hf''⟩ := (hy he).2
  rw [hl' l (Real.exp_eq_exp.mpr hf'')] at hf''
  refine ⟨hf'',?_⟩
  rw [hf'',mul_div_cancel_right₀ _ (tree.2.1 he).1.ne',log_zpow,
    mul_div_cancel_right₀ _ (log_pos hc).ne']

/-- Unary rigidity on a connected open interval, for a test set already
restricted to the interval. -/
theorem onInterval (hc : 1 < c) (hd : 1 < d) (tree : WeakBranches c E)
    (ho : IsOpen I) (hi : IsPreconnected I) (hsub : E ⊆ I)
    (hf : AnalyticOnNhd ℝ f I) (map : MapsTo f E (W d))
    (hn : ¬ ∃ b, ∀ x ∈ I, f x = b) :
    ∃ s k : ℤ, 1 ≤ s ∧ d = c^s ∧ ∀ x ∈ I, f x = exp (c^k*x) := by
  have point {u : ℝ} (hu : u ∈ E) (hnu : deriv f u ≠ 0) :
      (∃ s : ℤ, 1 ≤ s ∧ d = c^s) ∧ ∃ k : ℤ, f u = exp (c^k*u) := by
    have h := alignment hc hd tree (g := fun x => log (f x))
      (Eventually.of_forall fun _ hy => log_mem_L (map hy)) hu
      (regular_log (hf u (hsub hu)) (map hu).1 hnu)
    obtain ⟨hs,k,hk⟩ := phase hc hd (tree.2.1 hu).1 (log_pos (map hu).1) h
    exact ⟨hs,k,by rw [← hk,exp_log (zero_lt_one.trans (map hu).1)]⟩
  have ex : ∃ u ∈ E, deriv f u ≠ 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := tree.1
    have eq : EqOn (deriv f) (fun _ => 0) I :=
      hf.deriv.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        hi (hsub hx) ((tree.accumulation hc hx).mono h)
    exact hn (ho.exists_is_const_of_deriv_eq_zero hi
      (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt) eq)
  obtain ⟨u,hu,hne⟩ := ex
  obtain ⟨⟨s,hs,hc'⟩,k,hk⟩ := point hu hne
  have hl := lock hc (hf u (hsub hu)).continuousAt continuousAt_id (tree.2.1 hu).1 hk
  have hnz := (hf.deriv u (hsub hu)).continuousAt.eventually_ne hne
  have hg : AnalyticOnNhd ℝ (fun x : ℝ => exp (c^k*x)) I := by
    intro x _
    exact analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)
  refine ⟨s,k,hs,hc',fun x hx => ?_⟩
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hi (hsub hu) _ hx
  apply ((tree.accumulation hc hu).and_eventually ((hl.and hnz).filter_mono
    nhdsWithin_le_nhds)).mono
  rintro y ⟨hy,hl',hd'⟩
  obtain ⟨l,h⟩ := (point hy hd').2
  rwa [hl' l h] at h

end WeakBranches

namespace OpenDomain

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {I : ι → Set ℝ}

private theorem slices {F : (ι → ℝ) → ℝ} (h : AnalyticOnNhd ℝ F (Grid I))
    {x : ι → ℝ} (hx : x ∈ Grid I) (i : ι) :
    AnalyticOnNhd ℝ (fun t => F (update x i t)) (I i) := by
  intro t ht
  have ha : AnalyticAt ℝ (fun r => update x i r) t := by
    apply AnalyticAt.pi (f := fun j r => update x i r j)
    intro j
    by_cases he : j = i
    · subst j; simp only [update_self]; exact analyticAt_id
    · simp only [update_of_ne he]; exact analyticAt_const
  exact (h _ (put hx i ht)).comp ha

private theorem grid_identity {F G : (ι → ℝ) → ℝ} {E : ι → Set ℝ}
    (hF : AnalyticOnNhd ℝ F (Grid I)) (hG : AnalyticOnNhd ℝ G (Grid I))
    (hp : ∀ i, E i ⊆ I i)
    (hic : ∀ i, IsPreconnected (I i))
    (hacc : ∀ i, ∀ t ∈ E i, ∃ᶠ y in 𝓝[≠] t, y ∈ E i)
    {a : ι → ℝ} (ha : a ∈ Grid E) (h : ∀ᶠ z in 𝓝 a, z ∈ Grid E → F z = G z) :
    EqOn F G (Grid I) := by
  have step (s : Finset ι) : ∀ᶠ z in 𝓝 a, z ∈ Grid E → ∀ x ∈ Grid I,
      (∀ j ∉ s, x j = z j) → F x = G x := by
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [h] with z hz
      intro hze x _ he
      have : x = z := funext fun j => he j (by simp)
      exact this.symm ▸ hz hze
    | @insert i s _ ih =>
      filter_upwards [eventually_eventually_nhds.mpr ih] with z hz
      intro hze x hx he
      have ht : Tendsto (fun t => update z i t) (𝓝 (z i)) (𝓝 z) := by
        simpa using (tendsto_const_nhds (x := z)).update i (show Tendsto (fun t : ℝ => t) (𝓝 (z i)) (𝓝 (z i)) from tendsto_id)
      have hi : ∃ᶠ t in 𝓝[≠] (z i), F (update x i t) = G (update x i t) := by
        apply ((hacc i _ (hze i)).and_eventually ((ht.eventually hz).filter_mono
          nhdsWithin_le_nhds)).mono
        rintro t ⟨hte,htz⟩
        apply htz (put hze i hte) _ (put hx i (hp i hte))
        intro j hj
        by_cases hji : j = i
        · subst j; simp
        · rw [update_of_ne hji, update_of_ne hji]
          exact he j (by simp [hji,hj])
      have hg := (slices hF hx i).eqOn_of_preconnected_of_frequently_eq
        (slices hG hx i) (hic i) (hp i (hze i)) hi
      simpa using hg (hx i)
  exact fun x hx => (step Finset.univ).self_of_nhds ha x hx (by simp)

private theorem grid_constant {F : (ι → ℝ) → ℝ} {E : ι → Set ℝ}
    (h : ∀ z ∈ Grid E, ∀ i, ∃ b, ∀ t : ℝ, t ∈ I i → F (update z i t) = b)
    (hp : ∀ i, E i ⊆ I i) {a x : ι → ℝ} (ha : a ∈ Grid E) (hx : x ∈ Grid E) :
    F x = F a := by
  have step (s : Finset ι) : ∀ z ∈ Grid E, (∀ i ∉ s, z i = a i) → F z = F a := by
    induction s using Finset.induction_on with
    | empty =>
      intro z _ he
      rw [show z = a from funext fun j => he j (by simp)]
    | @insert i s _ ih =>
      intro z hz he
      obtain ⟨b,hb⟩ := h z hz i
      have heq := hb (z i) (hp i (hz i))
      rw [update_eq_self] at heq
      rw [heq,← hb (a i) (hp i (ha i))]
      apply ih _ (put hz i (ha i))
      intro j hj
      by_cases hij : j = i
      · subst j; simp
      rw [update_of_ne hij]
      exact he j (by simp [hij,hj])
  exact step Finset.univ x hx (by simp)

end OpenDomain

namespace WeakBranches
variable {ι : Type*} [Fintype ι] {c : ι → ℝ} {E I : ι → Set ℝ} {d : ℝ}
  {F : (ι → ℝ) → ℝ} {U : Set (ι → ℝ)}

/-- Slice rigidity in a box of open intervals. Each coordinate test
set has already been restricted to the corresponding interval. -/
theorem logGrid (hc : ∀ i, 1 < c i) (hd : 1 < d) (T : ∀ i, WeakBranches (c i) (E i))
    (ho : ∀ i, IsOpen (I i)) (hi : ∀ i, IsPreconnected (I i))
    (hsub : ∀ i, E i ⊆ I i) (hF : AnalyticOnNhd ℝ F (Grid I))
    (hm : MapsTo F (Grid E) (W d)) :
    (∃ b ∈ W d, ∀ x ∈ Grid I, F x = b) ∨
    ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ d = c i ^ s ∧
      ∀ x ∈ Grid I, F x = exp (c i ^ k * x i) := by
  classical
  have inc {x} (hx : x ∈ Grid E) : x ∈ Grid I := fun i => hsub i (hx i)
  have acc (i) (u) (hu : u ∈ E i) := (T i).accumulation (hc i) hu
  have exist (i) : (E i).Nonempty := (T i).1
  choose a ha using exist
  have ha' : a ∈ Grid E := ha
  by_cases hconst : ∀ z ∈ Grid E, ∀ i, ∃ b, ∀ t ∈ I i, F (update z i t) = b
  · have he : EqOn F (fun _ => F a) (Grid I) :=
      OpenDomain.grid_identity hF analyticOnNhd_const hsub hi acc ha'
        (Eventually.of_forall fun _ hx => OpenDomain.grid_constant hconst hsub ha' hx)
    exact .inl ⟨F a,hm ha',fun _ hx => he hx⟩
  right
  obtain ⟨z,hz,i,hn⟩ : ∃ z ∈ Grid E, ∃ i, ¬ ∃ b, ∀ t ∈ I i, F (update z i t) = b := by
    simpa only [not_forall,exists_prop] using hconst
  have applySlice (x : ι → ℝ) (hx : x ∈ Grid E)
      (hn : ¬ ∃ b, ∀ t ∈ I i, F (update x i t) = b) :=
    (T i).onInterval (hc i) hd (ho i) (hi i) (hsub i) (OpenDomain.slices hF (inc hx) i)
      (fun _ ht => hm (put hx i ht)) hn
  obtain ⟨s,k,hs,hbase,he⟩ := applySlice z hz hn
  have hz1 : F z = exp (c i ^ k * z i) := by simpa using he _ (inc hz i)
  have hl := lock (hc i) (hF z (inc hz)).continuousAt
    (continuous_apply i).continuousAt ((T i).2.1 (hz i)).1 hz1
  -- Nonconstancy supplies the second parameter without fixing the interval.
  obtain ⟨t,ht,htz⟩ : ∃ t ∈ I i, F (update z i t) ≠ F z := by
    by_contra! h
    exact hn ⟨F z,h⟩
  have cont : ContinuousAt (fun y => F (update y i t)) z := by
    have hu : ContinuousAt (fun y : ι → ℝ => update y i t) z :=
      continuousAt_id.update i (continuousAt_const (y := t))
    exact ContinuousAt.comp (f := fun y : ι → ℝ => update y i t) (g := F) (x := z)
      (hF _ (put (inc hz) i ht)).continuousAt hu
  have hdif := (cont.sub (hF z (inc hz)).continuousAt).eventually_ne (sub_ne_zero.mpr htz)
  have hg : AnalyticOnNhd ℝ (fun x : ι → ℝ => exp (c i ^ k * x i)) (Grid I) := by
    intro x _
    exact analyticAt_rexp.comp (analyticAt_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt x))
  refine ⟨i,s,k,hs,hbase,fun x hx => ?_⟩
  apply OpenDomain.grid_identity hF hg hsub hi acc hz _ hx
  filter_upwards [hl,hdif] with y hy hdiff
  intro hye
  have hn' : ¬ ∃ b, ∀ t ∈ I i, F (update y i t) = b := by
    rintro ⟨b,hb⟩
    have heq := hb _ (inc hye i)
    rw [update_eq_self] at heq
    exact hdiff (sub_eq_zero.mpr ((hb t ht).trans heq.symm))
  obtain ⟨_,l,_,_,he'⟩ := applySlice y hye hn'
  have hyl : F y = exp (c i ^ l * y i) := by simpa using he' _ (inc hye i)
  rwa [hy l hyl] at hyl

/-- In logarithmic coordinates an open box suffices to determine the
function on the connected domain. -/
theorem logDomain (hc : ∀ i, 1 < c i) (hd : 1 < d) (T : ∀ i, WeakBranches (c i) (E i))
    (ho : IsOpen U) (hi : IsPreconnected U) (hne : (U ∩ Grid E).Nonempty)
    (hF : AnalyticOnNhd ℝ F U) (hm : MapsTo F (U ∩ Grid E) (W d))
    (hn : ¬ ∃ b, ∀ x ∈ U, F x = b) :
    ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ d = c i ^ s ∧
      ∀ x ∈ U, F x = exp (c i ^ k * x i) := by
  obtain ⟨a,ha,ha'⟩ := hne
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
  let I := fun i => Metric.ball (a i) r
  let A := fun i => E i ∩ I i
  have hball : Grid I = Metric.ball a r := by
    ext x
    exact (dist_pi_lt_iff hr).symm
  have hg : Grid I ⊆ U := by rwa [hball]
  have ht (i) : WeakBranches (c i) (A i) :=
    (T i).restrict (hc i) Metric.isOpen_ball ⟨a i,ha' i,Metric.mem_ball_self hr⟩
  have hm' : MapsTo F (Grid A) (W d) :=
    hm.mono_left fun x hx => ⟨hg (fun i => (hx i).2),fun i => (hx i).1⟩
  have extend {G : (ι → ℝ) → ℝ} (hG : AnalyticOnNhd ℝ G U) (h : ∀ x ∈ Grid I, F x = G x) :
      EqOn F G U := by
    apply hF.eqOn_of_preconnected_of_eventuallyEq hG hi ha
    rw [hball] at h
    filter_upwards [Metric.ball_mem_nhds a hr] with x hx using h x hx
  rcases logGrid hc hd ht (fun _ => Metric.isOpen_ball)
    (fun _ => (convex_ball _ _).isPreconnected) (fun _ => inter_subset_right)
    (hF.mono hg) hm' with ⟨b,_,he⟩ | ⟨i,s,k,hs',hb,he⟩
  · exact (hn ⟨b,fun _ hx => extend analyticOnNhd_const he hx⟩).elim
  · refine ⟨i,s,k,hs',hb,fun _ hx => extend (G := fun x => exp (c i ^ k * x i)) ?_ he hx⟩
    intro x _
    exact analyticAt_rexp.comp (analyticAt_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt x))

/-- Theorem 4.2. Local rigidity follows from preservation on the selected
product inside Ω. No hypothesis on earlier output levels is used. -/
theorem openDomainOnGrid (hc : ∀ i, 1 < c i) (hd : 1 < d) (T : ∀ i, WeakBranches (c i) (E i))
    {Ω : Set (ι → ℝ)} (hΩ : Ω ⊆ Box 1) (ho : IsOpen Ω) (hi : IsPreconnected Ω)
    (hne : (Ω ∩ Grid (fun i => exp '' E i)).Nonempty)
    (hF : AnalyticOnNhd ℝ F Ω) (hm : MapsTo F (Ω ∩ Grid (fun i => exp '' E i)) (W d))
    (hn : ¬ ∃ b, ∀ x ∈ Ω, F x = b) :
    ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ d = c i ^ s ∧ ∀ x ∈ Ω, F x = (x i) ^ (c i ^ k) := by
  let e := fun u : ι → ℝ => fun i => exp (u i)
  let l := fun x : ι → ℝ => fun i => log (x i)
  let U := e ⁻¹' Ω
  have he : Continuous e := continuous_pi fun i => continuous_exp.comp (continuous_apply i)
  have hl : ContinuousOn l Ω := continuousOn_pi.mpr fun i =>
    (continuous_apply i).continuousOn.log fun x hx => (zero_lt_one.trans (hΩ hx i)).ne'
  have hel {x} (hx : x ∈ Ω) : e (l x) = x :=
    funext fun i => exp_log (zero_lt_one.trans (hΩ hx i))
  have hmem {x} (hx : x ∈ Ω) : l x ∈ U := show e (l x) ∈ Ω by rwa [hel hx]
  have hu : U = l '' Ω := by
    ext u
    constructor
    · intro h
      exact ⟨e u,h,funext fun i => log_exp _⟩
    · rintro ⟨x,hx,rfl⟩
      exact hmem hx
  have ho' : IsOpen U := ho.preimage he
  have hi' : IsPreconnected U := hu.symm ▸ hi.image l hl
  have hne' : (U ∩ Grid E).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := hne
    refine ⟨l x,hmem hx,fun i => ?_⟩
    obtain ⟨y,hy,hy'⟩ := hx' i
    change log (x i) ∈ E i
    rwa [← hy',log_exp]
  have hG : AnalyticOnNhd ℝ (F ∘ e) U := by
    intro u hu'
    have ha : AnalyticAt ℝ e u := by
      apply AnalyticAt.pi (f := fun (i : ι) (x : ι → ℝ) => exp (x i))
      intro i
      exact analyticAt_rexp.comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt u)
    exact (hF (e u) hu').comp ha
  have hm' : MapsTo (F ∘ e) (U ∩ Grid E) (W d) :=
    fun u h => hm (x := e u) ⟨h.1,fun i => ⟨u i,h.2 i,rfl⟩⟩
  have hn' : ¬ ∃ b, ∀ u ∈ U, (F ∘ e) u = b := by
    rintro ⟨b,hb⟩
    exact hn ⟨b,fun x hx => by simpa only [comp_apply,hel hx] using hb (l x) (hmem hx)⟩
  obtain ⟨i,s,k,hs,hb,h⟩ := logDomain hc hd T ho' hi' hne' hG hm' hn'
  refine ⟨i,s,k,hs,hb,fun x hx => ?_⟩
  rw [rpow_def_of_pos (zero_lt_one.trans (hΩ hx i)),mul_comm]
  simpa only [comp_apply,hel hx] using h (l x) (hmem hx)

/-- Section 4, local domains. The connected open set may have arbitrary
shape. It must meet the product of the chosen test sets. -/
theorem openDomain (hc : ∀ i, 1 < c i) (hd : 1 < d) (T : ∀ i, WeakBranches (c i) (E i))
    {Ω : Set (ι → ℝ)} (hΩ : Ω ⊆ Box 1) (ho : IsOpen Ω) (hi : IsConnected Ω)
    (hne : (Ω ∩ Grid (fun i => exp '' E i)).Nonempty)
    (hF : AnalyticOnNhd ℝ F Ω) (hm : MapsTo F (Ω ∩ Grid (fun i => W (c i))) (W d))
    (hn : ¬ ∃ b, ∀ x ∈ Ω, F x = b) :
    ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ d = c i ^ s ∧ ∀ x ∈ Ω, F x = (x i) ^ (c i ^ k) := by
  apply openDomainOnGrid hc hd T hΩ ho hi.isPreconnected hne hF (hm.mono_left ?_) hn
  rintro x ⟨hx,hx'⟩
  refine ⟨hx,fun i => ?_⟩
  obtain ⟨y,hy,hy'⟩ := hx' i
  rw [← hy']
  exact exp_mem_W.mpr ((T i).2.1 hy)

end WeakBranches

variable {ι : Type*} [Fintype ι] {c : ι → ℝ} {E : ι → Set ℝ} {d : ℝ}
  {F : (ι → ℝ) → ℝ} {Ω : Set (ι → ℝ)}

/-- The local criterion for the original branching assumption. -/
theorem Branches.openDomain (hc : ∀ i, 1 < c i) (hd : 1 < d)
    (T : ∀ i, Branches (c i) (E i))
    (hΩ : Ω ⊆ Box 1) (ho : IsOpen Ω) (hi : IsConnected Ω)
    (hne : (Ω ∩ Grid (fun i => exp '' E i)).Nonempty)
    (hF : AnalyticOnNhd ℝ F Ω) (hm : MapsTo F (Ω ∩ Grid (fun i => W (c i))) (W d))
    (hn : ¬ ∃ b, ∀ x ∈ Ω, F x = b) :
    ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ d = c i ^ s ∧ ∀ x ∈ Ω, F x = (x i) ^ (c i ^ k) :=
  WeakBranches.openDomain hc hd (fun i => (T i).weak (hc i)) hΩ ho hi hne hF hm hn

/-- A family of weak prime trees suffices for the local conclusion. -/
theorem WeakPrimeTree.openDomain (hc : ∀ i, 1 < c i) (hd : 1 < d)
    (T : ∀ i, WeakPrimeTree (c i))
    (hΩ : Ω ⊆ Box 1) (ho : IsOpen Ω) (hi : IsConnected Ω)
    (hne : (Ω ∩ Grid (fun i => exp '' (T i).paths)).Nonempty)
    (hF : AnalyticOnNhd ℝ F Ω) (hm : MapsTo F (Ω ∩ Grid (fun i => W (c i))) (W d))
    (hn : ¬ ∃ b, ∀ x ∈ Ω, F x = b) :
    ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ d = c i ^ s ∧ ∀ x ∈ Ω, F x = (x i) ^ (c i ^ k) :=
  WeakBranches.openDomain hc hd (fun i => (T i).branches (hc i)) hΩ ho hi hne hF hm hn

theorem PrimeTree.openDomain (hc : ∀ i, 1 < c i) (hd : 1 < d)
    (T : ∀ i, PrimeTree (c i))
    (hΩ : Ω ⊆ Box 1) (ho : IsOpen Ω) (hi : IsConnected Ω)
    (hne : (Ω ∩ Grid (fun i => exp '' (T i).paths)).Nonempty)
    (hF : AnalyticOnNhd ℝ F Ω) (hm : MapsTo F (Ω ∩ Grid (fun i => W (c i))) (W d))
    (hn : ¬ ∃ b, ∀ x ∈ Ω, F x = b) :
    ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ d = c i ^ s ∧ ∀ x ∈ Ω, F x = (x i) ^ (c i ^ k) :=
  Branches.openDomain hc hd (fun i => (T i).branches (hc i)) hΩ ho hi hne hF hm hn

/-- The cube-root inclusion holds on the entire section for each prime,
even before one invokes nonemptiness for large primes. -/
theorem cubeRoot_prime_section {p : ℕ} (hp : Nat.Prime p) :
    MapsTo (fun x : ℝ => x ^ (1/3 : ℝ)) (Ioo (p:ℝ) (p+1) ∩ W 3) (W 3) := by
  rintro x ⟨hx,hw⟩
  apply (root_mem_iff (by norm_num : (1:ℝ) < 3) hw).mpr
  have he := (Nat.floor_eq_iff (zero_le_one.trans hw.1.le)).mpr ⟨hx.1.le,hx.2⟩
  rwa [he]

/-- On these open sections the local formula cannot be replaced by one
satisfying the full-domain initial-level restriction. The section even
meets the selected exponential image for the weak tree. -/
theorem cubeRoot_openDomain :
    ∀ᶠ p : ℕ in atTop, Nat.Prime p →
      let I := Ioo (p:ℝ) (p+1)
      let f := fun x : ℝ => x ^ (1/3 : ℝ)
      I ⊆ Ioi 1 ∧ IsOpen I ∧ IsConnected I ∧
      (I ∩ exp '' cubeTree.toWeak.paths).Nonempty ∧
      AnalyticOnNhd ℝ f I ∧ MapsTo f (I ∩ W 3) (W 3) ∧
      (¬ ∃ a, ∀ x ∈ I, f x = a) ∧
      ¬ ∃ s k : ℤ, 1 ≤ s ∧ 1 ≤ s+k ∧ (3:ℝ) = 3^s ∧ ∀ x ∈ I, f x = x ^ ((3:ℝ)^k) := by
  let N := (eventually_atTop.1 (cubeChildren shortCount)).choose
  filter_upwards [eventually_ge_atTop N] with p hN
  intro hp I f
  have hpp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos {x : ℝ} (hx : x ∈ I) : 1 < x := hpp.trans hx.1
  have hl : p ∈ cubeTree.toWeak.nodes 0 := ⟨hN,hp⟩
  obtain ⟨u,hu,he⟩ := cubeTree.toWeak.realize (by norm_num) hl
  rw [pow_zero,one_mul] at he
  obtain ⟨hlo,hhi⟩ := (Nat.floor_eq_iff (exp_pos _).le).mp he
  have hw := exp_mem_W.mpr (cubeTree.toWeak.in_L hu)
  have hx : exp u ∈ I := by
    refine ⟨lt_of_le_of_ne hlo ?_,hhi⟩
    intro h
    have hprime := hw.2 1 le_rfl
    rw [← h,pow_one,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,← Nat.cast_pow,Nat.floor_natCast] at hprime
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 3) hprime
  refine ⟨fun _ h => hpos h,isOpen_Ioo,isConnected_Ioo (by linarith),
    ⟨exp u,hx,u,hu,rfl⟩,?_,cubeRoot_prime_section hp,?_,?_⟩
  · have h : AnalyticOnNhd ℝ (fun x => exp (log x * (1/3:ℝ))) I := by
      intro x hx'
      exact analyticAt_rexp.comp ((analyticAt_log (zero_lt_one.trans (hpos hx'))).mul
        analyticAt_const)
    exact h.congr isOpen_Ioo fun _ hy => (rpow_def_of_pos (zero_lt_one.trans (hpos hy)) _).symm
  · rintro ⟨a,ha⟩
    obtain ⟨y,hy,hy'⟩ := exists_between hx.2
    have hlt : f (exp u) < f y := Real.rpow_lt_rpow (exp_pos _).le hy (by norm_num)
    exact hlt.ne ((ha _ hx).trans (ha y ⟨hx.1.trans hy,hy'⟩).symm)
  · rintro ⟨s,k,_,hk,hb,hf⟩
    have hs : s = 1 := (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 3)).injective
      (hb.symm.trans (zpow_one _).symm)
    have hle : (1:ℝ) ≤ (3:ℝ)^k := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show (0:ℤ) ≤ k by omega)
    have hlt : f (exp u) < exp u := rpow_lt_self_of_one_lt (hpos hx) (by norm_num)
    rw [hf _ hx] at hlt
    exact hlt.not_ge (self_le_rpow_of_one_le (hpos hx).le hle)

end MillsRigidity
