import Mathlib.Analysis.Analytic.Uniqueness
import Hilbert16.Flows.AnalyticPicard
/-!
# Local analytic flows of analytic time-dependent vector fields

Uniqueness of solutions for real-analytic time-dependent fields, and the local analytic flow
obtained from the scaled Picard equation: near each point of the domain, the solution of
`x' = f (p, t, x)` with initial state `x` at time `t₀` depends analytically on the parameter,
the initial state and the elapsed time.
-/

noncomputable section

open Set Filter Metric
open scoped Topology NNReal

namespace Hilbert16.Flows

universe uP uX

variable {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {X : Type uX} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A joint Lipschitz bound restricts to the state slice at a fixed time. -/
theorem lipschitzOnWith_time_slice {F : ℝ × X → X} {K : NNReal} {q : ℝ × X} {r : ℝ}
    (hLip : LipschitzOnWith K F (ball q r)) (t : ℝ) :
    LipschitzOnWith K (fun x => F (t, x)) {x | (t, x) ∈ ball q r} := by
  intro x hx y hy
  simpa [Prod.edist_eq] using hLip hx hy

/-- Local uniqueness to the right for an analytic time-dependent field: two right solutions on a
closed interval with the same initial value agree. -/
theorem eqOn_Icc_of_analytic_right {F : ℝ × X → X} {O : Set (ℝ × X)}
    (hF : AnalyticOnNhd ℝ F O) {a b : ℝ} {γ δ : ℝ → X}
    (hγc : ContinuousOn γ (Icc a b)) (hγO : ∀ t ∈ Icc a b, (t, γ t) ∈ O)
    (hγ' : ∀ t ∈ Ico a b, HasDerivWithinAt γ (F (t, γ t)) (Ici t) t)
    (hδc : ContinuousOn δ (Icc a b))
    (hδ' : ∀ t ∈ Ico a b, HasDerivWithinAt δ (F (t, δ t)) (Ici t) t)
    (h : γ a = δ a) : EqOn γ δ (Icc a b) := by
  let s : Set ℝ := {t | γ t = δ t}
  have hclosed : IsClosed (s ∩ Icc a b) := by
    have hpair : ContinuousOn (fun t => (γ t, δ t)) (Icc a b) := hγc.prodMk hδc
    have hc := hpair.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_diagonal (X := X))
    have heq : s ∩ Icc a b = Icc a b ∩ (fun t => (γ t, δ t)) ⁻¹' diagonal X := by
      ext t
      simp [s, and_comm]
    rw [heq]
    exact hc
  have hgt : ∀ x ∈ s ∩ Ico a b, s ∈ 𝓝[>] x := by
    rintro x ⟨hx, hxI⟩
    have hxIcc : x ∈ Icc a b := Ico_subset_Icc_self hxI
    obtain ⟨r, hr, K, hLip⟩ := exists_lipschitzOnWith_ball_of_analyticAt (hF _ (hγO x hxIcc))
    have hγw : ContinuousWithinAt (fun t => (t, γ t)) (Icc a b) x :=
      continuousWithinAt_id.prodMk (hγc x hxIcc)
    have hδw : ContinuousWithinAt (fun t => (t, δ t)) (Icc a b) x :=
      continuousWithinAt_id.prodMk (hδc x hxIcc)
    obtain ⟨εγ, hεγ, hγball⟩ := Metric.continuousWithinAt_iff.mp hγw r hr
    obtain ⟨εδ, hεδ, hδball⟩ := Metric.continuousWithinAt_iff.mp hδw r hr
    let b' : ℝ := min b (x + min εγ εδ / 2)
    have hxb' : x < b' := by
      apply lt_min hxI.2
      have : 0 < min εγ εδ := lt_min hεγ hεδ
      linarith
    have hb'b : b' ≤ b := min_le_left _ _
    have hsub : Icc x b' ⊆ Icc a b := Icc_subset_Icc hxIcc.1 hb'b
    have hnear : ∀ t ∈ Icc x b', dist t x < εγ ∧ dist t x < εδ := by
      intro t ht
      have h1 : t ≤ x + min εγ εδ / 2 := ht.2.trans (min_le_right _ _)
      have h2 : 0 < min εγ εδ := lt_min hεγ hεδ
      have hdist : dist t x = t - x := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      rw [hdist]
      constructor <;> linarith [min_le_left εγ εδ, min_le_right εγ εδ]
    let S : ℝ → Set X := fun t => {y | (t, y) ∈ ball (x, γ x) r}
    have hEq : EqOn γ δ (Icc x b') := by
      apply ODE_solution_unique_of_mem_Icc_right (v := fun t y => F (t, y)) (s := S) (K := K)
      · intro t _
        exact lipschitzOnWith_time_slice hLip t
      · exact hγc.mono hsub
      · intro t ht
        exact hγ' t ⟨(hsub (Ico_subset_Icc_self ht)).1, lt_of_lt_of_le ht.2 hb'b⟩
      · intro t ht
        have htI := Ico_subset_Icc_self ht
        exact hγball (hsub htI) (hnear t htI).1
      · exact hδc.mono hsub
      · intro t ht
        exact hδ' t ⟨(hsub (Ico_subset_Icc_self ht)).1, lt_of_lt_of_le ht.2 hb'b⟩
      · intro t ht
        have htI := Ico_subset_Icc_self ht
        have hd := hδball (hsub htI) (hnear t htI).2
        have hx' : (x, δ x) = (x, γ x) := by rw [hx]
        change (t, δ t) ∈ ball (x, γ x) r
        rw [← hx']
        exact hd
      · exact hx
    apply mem_of_superset (Ioo_mem_nhdsGT hxb')
    intro t ht
    exact hEq (Ioo_subset_Icc_self ht)
  have hsub := hclosed.Icc_subset_of_forall_mem_nhdsWithin h hgt
  intro t ht
  exact hsub ht

/-- Uniqueness on an open interval for an analytic time-dependent field. -/
theorem eqOn_Ioo_of_analytic {F : ℝ × X → X} {O : Set (ℝ × X)}
    (hF : AnalyticOnNhd ℝ F O) {a b t₁ : ℝ} {γ δ : ℝ → X}
    (hγ : ∀ t ∈ Ioo a b, (t, γ t) ∈ O ∧ HasDerivAt γ (F (t, γ t)) t)
    (hδ : ∀ t ∈ Ioo a b, (t, δ t) ∈ O ∧ HasDerivAt δ (F (t, δ t)) t)
    (ht₁ : t₁ ∈ Ioo a b) (h : γ t₁ = δ t₁) : EqOn γ δ (Ioo a b) := by
  have hloc : ∀ t ∈ Ioo a b, γ t = δ t → γ =ᶠ[𝓝 t] δ := by
    intro t ht heq
    obtain ⟨r, hr, K, hLip⟩ := exists_lipschitzOnWith_ball_of_analyticAt (hF _ (hγ t ht).1)
    let S : ℝ → Set X := fun u => {y | (u, y) ∈ ball (t, γ t) r}
    have hIoo : ∀ᶠ u in 𝓝 t, u ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
    have hγc : ContinuousAt (fun u => (u, γ u)) t :=
      continuousAt_id.prodMk (hγ t ht).2.continuousAt
    have hδc : ContinuousAt (fun u => (u, δ u)) t :=
      continuousAt_id.prodMk (hδ t ht).2.continuousAt
    have hγb : ∀ᶠ u in 𝓝 t, (u, γ u) ∈ ball (t, γ t) r :=
      hγc.eventually (ball_mem_nhds _ hr)
    have hδb : ∀ᶠ u in 𝓝 t, (u, δ u) ∈ ball (t, δ t) r :=
      hδc.eventually (ball_mem_nhds _ hr)
    apply ODE_solution_unique_of_eventually (v := fun u y => F (u, y)) (s := S) (K := K)
    · exact Eventually.of_forall fun u => lipschitzOnWith_time_slice hLip u
    · filter_upwards [hIoo, hγb] with u hu hub
      exact ⟨(hγ u hu).2, hub⟩
    · filter_upwards [hIoo, hδb] with u hu hub
      refine ⟨(hδ u hu).2, ?_⟩
      change (u, δ u) ∈ ball (t, γ t) r
      rw [heq]
      exact hub
    · exact heq
  let U : Set ℝ := {t | γ =ᶠ[𝓝 t] δ}
  have hUopen : IsOpen U := isOpen_iff_mem_nhds.mpr fun t ht => ht.eventuallyEq_nhds
  have hcont : ContinuousOn (fun t => (γ t, δ t)) (Ioo a b) := fun t ht =>
    ((hγ t ht).2.continuousAt.prodMk (hδ t ht).2.continuousAt).continuousWithinAt
  let W : Set ℝ := Ioo a b ∩ (fun t => (γ t, δ t)) ⁻¹' (diagonal X)ᶜ
  have hWopen : IsOpen W :=
    hcont.isOpen_inter_preimage isOpen_Ioo (isClosed_diagonal (X := X)).isOpen_compl
  have hcover : Ioo a b ⊆ U ∪ W := by
    intro t ht
    by_cases heq : γ t = δ t
    · exact Or.inl (hloc t ht heq)
    · exact Or.inr ⟨ht, heq⟩
  have hdisj : Disjoint U W := by
    rw [Set.disjoint_left]
    intro t htU htW
    exact htW.2 htU.eq_of_nhds
  have hsub := isPreconnected_Ioo.subset_left_of_subset_union hUopen hWopen hdisj hcover
    ⟨t₁, ht₁, hloc t₁ ht₁ h⟩
  intro t ht
  exact (hsub ht).eq_of_nhds

/-- The time-state slice of an analytic parameter-time-state field at a fixed parameter. -/
theorem analyticOnNhd_slice {f : P × ℝ × X → X} {S : Set (P × ℝ × X)}
    (hf : AnalyticOnNhd ℝ f S) (p : P) :
    AnalyticOnNhd ℝ (fun q : ℝ × X => f (p, q.1, q.2)) {q | (p, q.1, q.2) ∈ S} := by
  intro q hq
  have hin : AnalyticAt ℝ (fun q : ℝ × X => (p, q.1, q.2)) q :=
    analyticAt_const.prod (analyticAt_fst.prod analyticAt_snd)
  exact AnalyticAt.comp (g := f) (f := fun q : ℝ × X => (p, q.1, q.2)) (hf _ hq) hin

/-- The shifted time-state slice of an analytic parameter-time-state field. -/
theorem analyticOnNhd_slice_shift {f : P × ℝ × X → X} {S : Set (P × ℝ × X)}
    (hf : AnalyticOnNhd ℝ f S) (p : P) (t₀ : ℝ) :
    AnalyticOnNhd ℝ (fun q : ℝ × X => f (p, t₀ + q.1, q.2))
      {q | (p, t₀ + q.1, q.2) ∈ S} := by
  intro q hq
  have hin : AnalyticAt ℝ (fun q : ℝ × X => (p, t₀ + q.1, q.2)) q :=
    analyticAt_const.prod ((analyticAt_const.add analyticAt_fst).prod analyticAt_snd)
  exact AnalyticAt.comp (g := f) (f := fun q : ℝ × X => (p, t₀ + q.1, q.2)) (hf _ hq) hin

/-- The endpoint of the scaled Picard path is analytic wherever the path family is. -/
theorem analyticAt_scaledPicardEndpoint_of {q₀ : P × ℝ × X}
    {g : ((P × X) × ℝ) → UnitIntervalPath X} {a : (P × X) × ℝ} (hg : AnalyticAt ℝ g a) :
    AnalyticAt ℝ (scaledPicardEndpoint q₀ g) a := by
  let s₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hfst : AnalyticAt ℝ (fun a : (P × X) × ℝ => a.1) a := analyticAt_fst
  have hsnd : AnalyticAt ℝ (fun b : P × X => b.2) a.1 := analyticAt_snd
  have hdx : AnalyticAt ℝ (fun a : (P × X) × ℝ => a.1.2) a :=
    hsnd.comp_of_eq hfst rfl
  have hevalCLM : AnalyticAt ℝ
      (ContinuousMap.evalCLM ℝ s₁ : UnitIntervalPath X →L[ℝ] X) (g a) :=
    (ContinuousMap.evalCLM ℝ s₁ : UnitIntervalPath X →L[ℝ] X).analyticAt (g a)
  have heval : AnalyticAt ℝ (fun a : (P × X) × ℝ => g a s₁) a :=
    hevalCLM.comp_of_eq hg rfl
  change AnalyticAt ℝ (fun a : (P × X) × ℝ => q₀.2.2 + a.1.2 + g a s₁) a
  exact ((analyticAt_const (v := q₀.2.2) (x := a)).add hdx).add heval

/-- A Picard path solving the scaled residual equation is the scaled Volterra integral. -/
theorem scaledPicard_path_eq {N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X}
    {g : ((P × X) × ℝ) → UnitIntervalPath X} {a : (P × X) × ℝ}
    (hroot : scaledPicardResidual N (a, g a) = 0) :
    g a = a.2 • unitIntervalIntegral (N (scaledPicardInput (a, g a))) :=
  sub_eq_zero.mp (by simpa [scaledPicardResidual] using hroot)

/-- A Picard path solving the scaled residual equation starts at zero. -/
theorem scaledPicard_path_zero {N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X}
    {g : ((P × X) × ℝ) → UnitIntervalPath X} {a : (P × X) × ℝ}
    (hroot : scaledPicardResidual N (a, g a) = 0) :
    g a ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0 := by
  rw [scaledPicard_path_eq hroot, ContinuousMap.smul_apply, unitIntervalIntegral_apply]
  simp

/-- A Picard path of zero duration vanishes. -/
theorem scaledPicard_path_of_duration_zero
    {N : UnitIntervalPath (P × ℝ × X) → UnitIntervalPath X}
    {g : ((P × X) × ℝ) → UnitIntervalPath X} {a : (P × X) × ℝ}
    (hroot : scaledPicardResidual N (a, g a) = 0) (ha : a.2 = 0) : g a = 0 := by
  rw [scaledPicard_path_eq hroot, ha, zero_smul]

/-- Coordinates of a point of the scaled Picard input path. -/
theorem add_scaledPicardInput_eq (q₀ : P × ℝ × X) (a : (P × X) × ℝ) (u : UnitIntervalPath X)
    (σ : Set.Icc (0 : ℝ) 1) :
    q₀ + scaledPicardInput (a, u) σ = (q₀.1 + a.1.1, q₀.2.1 + a.2 * σ, q₀.2.2 + a.1.2 + u σ) := by
  rw [scaledPicardInput_apply]
  ext <;> simp [add_assoc]

/-- The normalized time of an actual time in a positive-duration segment. -/
theorem coe_projIcc_div {h t : ℝ} (hh : 0 < h) (ht : t ∈ Icc 0 h) :
    h * (Set.projIcc (0 : ℝ) 1 zero_le_one (t / h) : ℝ) = t := by
  have hmem : t / h ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hh.le, (div_le_one hh).2 ht.2⟩
  rw [Set.projIcc_of_mem (h := zero_le_one) hmem]
  field_simp

/-- Real-analytic dependence of local solutions: near each point of the domain, the solution
starting from a nearby initial state at the base time is analytic in the parameter, the initial
state and the elapsed time, for elapsed times in a fixed symmetric interval. -/
theorem exists_local_analytic_flow {f : P × ℝ × X → X} {S : Set (P × ℝ × X)}
    (hS : IsOpen S) (hf : AnalyticOnNhd ℝ f S) {q₀ : P × ℝ × X} (hq₀ : q₀ ∈ S) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ Ψ : (P × X) × ℝ → X,
      AnalyticOnNhd ℝ Ψ (ball (q₀.1, q₀.2.2) ρ ×ˢ Ioo (-ρ) ρ) ∧
      (∀ w ∈ ball (q₀.1, q₀.2.2) ρ, Ψ (w, 0) = w.2) ∧
      ∀ w ∈ ball (q₀.1, q₀.2.2) ρ, ∀ s ∈ Ioo (-ρ) ρ,
        (w.1, q₀.2.1 + s, Ψ (w, s)) ∈ S ∧
        HasDerivAt (fun u => Ψ (w, u)) (f (w.1, q₀.2.1 + s, Ψ (w, s))) s := by
  obtain ⟨N, g, hg, hg0, hev⟩ := exists_analytic_actualTime_picard_segment (hf q₀ hq₀)
  let E := scaledPicardEndpoint q₀ g
  have hE0 : E 0 = q₀.2.2 := scaledPicardEndpoint_at_zero hg0
  have hgev : ∀ᶠ a in 𝓝 (0 : (P × X) × ℝ), AnalyticAt ℝ g a := hg.eventually_analyticAt
  have hpath := eventually_scaledPicardInput_path_mem hg hg0 hS hq₀
  have hEmem : ∀ᶠ a in 𝓝 (0 : (P × X) × ℝ), (q₀.1 + a.1.1, q₀.2.1 + a.2, E a) ∈ S := by
    have hEc : ContinuousAt E 0 :=
      (analyticAt_scaledPicardEndpoint_of (q₀ := q₀) hg).continuousAt
    have hc : ContinuousAt (fun a : (P × X) × ℝ => (q₀.1 + a.1.1, q₀.2.1 + a.2, E a)) 0 :=
      (continuousAt_const.add (continuous_fst.comp continuous_fst).continuousAt).prodMk
        ((continuousAt_const.add continuous_snd.continuousAt).prodMk hEc)
    have hmem : S ∈ 𝓝 ((fun a : (P × X) × ℝ => (q₀.1 + a.1.1, q₀.2.1 + a.2, E a)) 0) := by
      have hval : (fun a : (P × X) × ℝ => (q₀.1 + a.1.1, q₀.2.1 + a.2, E a)) 0 = q₀ := by
        simp [hE0]
      rw [hval]
      exact hS.mem_nhds hq₀
    exact hc.preimage_mem_nhds hmem
  obtain ⟨ρ, hρ, hgood⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hev.and (hgev.and (hpath.and hEmem)))
  let c : (P × X) × ℝ := ((q₀.1, q₀.2.2), 0)
  let Ψ : (P × X) × ℝ → X := fun ws => E (ws - c)
  have hA : ∀ w ∈ ball (q₀.1, q₀.2.2) ρ, ∀ s ∈ Ioo (-ρ) ρ,
      (w, s) - c ∈ ball (0 : (P × X) × ℝ) ρ := by
    intro w hw s hs
    rw [mem_ball, dist_zero_right, ← dist_eq_norm, Prod.dist_eq]
    refine max_lt (by simpa [c] using hw) ?_
    simp only [c, Real.dist_eq, sub_zero]
    exact abs_lt.mpr ⟨hs.1, hs.2⟩
  have hc1 : ∀ (w : P × X) (s : ℝ), q₀.1 + ((w, s) - c).1.1 = w.1 := by
    intro w s
    simp [c]
  have hc2 : ∀ (w : P × X) (s : ℝ), ((w, s) - c).1.2 = w.2 - q₀.2.2 := by
    intro w s
    simp [c]
  have hc3 : ∀ (w : P × X) (s : ℝ), ((w, s) - c).2 = s := by
    intro w s
    simp [c]
  have hΨan : AnalyticOnNhd ℝ Ψ (ball (q₀.1, q₀.2.2) ρ ×ˢ Ioo (-ρ) ρ) := by
    rintro ⟨w, s⟩ ⟨hw, hs⟩
    have hEa : AnalyticAt ℝ E ((w, s) - c) :=
      analyticAt_scaledPicardEndpoint_of (hgood _ (hA w hw s hs)).2.1
    exact hEa.comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
  have hmem : ∀ w ∈ ball (q₀.1, q₀.2.2) ρ, ∀ s ∈ Ioo (-ρ) ρ,
      (w.1, q₀.2.1 + s, Ψ (w, s)) ∈ S := by
    intro w hw s hs
    have h := (hgood _ (hA w hw s hs)).2.2.2
    rw [hc1, hc3] at h
    exact h
  refine ⟨ρ, hρ, Ψ, hΨan, ?_, ?_⟩
  · intro w hw
    have hgood0 := hgood _ (hA w hw 0 ⟨by linarith, hρ⟩)
    have hzero : g ((w, 0) - c) = 0 :=
      scaledPicard_path_of_duration_zero hgood0.1.1 (hc3 w 0)
    change q₀.2.2 + ((w, 0) - c).1.2 + g ((w, 0) - c) ⟨1, _⟩ = w.2
    rw [hzero, hc2]
    simp
  intro w hw s hs
  refine ⟨hmem w hw s hs, ?_⟩
  let G : ℝ → X := fun u => Ψ (w, u)
  have hGan : AnalyticOnNhd ℝ G (Ioo (-ρ) ρ) := fun u hu =>
    (hΨan (w, u) ⟨hw, hu⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  let F : ℝ → X := fun u => f (w.1, q₀.2.1 + u, G u)
  have hFan : AnalyticOnNhd ℝ F (Ioo (-ρ) ρ) := fun u hu =>
    (hf _ (hmem w hw u hu)).comp_of_eq
      (analyticAt_const.prod ((analyticAt_const.add analyticAt_id).prod (hGan u hu))) rfl
  -- the path family through each positive duration
  have hseg : ∀ v ∈ Ioo 0 ρ,
      (∀ t ∈ Ico (0 : ℝ) v,
        HasDerivWithinAt
          (fun u => q₀.2.2 + (w.2 - q₀.2.2) +
            g ((w, v) - c) (Set.projIcc 0 1 zero_le_one (u / v)))
          (f (w.1, q₀.2.1 + t, q₀.2.2 + (w.2 - q₀.2.2) +
            g ((w, v) - c) (Set.projIcc 0 1 zero_le_one (t / v))))
          (Ici t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) v, (w.1, q₀.2.1 + t, q₀.2.2 + (w.2 - q₀.2.2) +
            g ((w, v) - c) (Set.projIcc 0 1 zero_le_one (t / v))) ∈ S) ∧
      G v = q₀.2.2 + (w.2 - q₀.2.2) +
            g ((w, v) - c) (Set.projIcc 0 1 zero_le_one (v / v)) ∧
      q₀.2.2 + (w.2 - q₀.2.2) +
            g ((w, v) - c) (Set.projIcc 0 1 zero_le_one (0 / v)) = w.2 := by
    intro v hv
    have hvI : v ∈ Ioo (-ρ) ρ := ⟨by linarith [hv.1], hv.2⟩
    obtain ⟨⟨hroot, hact⟩, -, hpth, -⟩ := hgood _ (hA w hw v hvI)
    have hpos : 0 < ((w, v) - c).2 := by rw [hc3]; exact hv.1
    obtain ⟨hder, hend⟩ := hact hpos
    rw [hc3, hc1, hc2] at hder
    rw [hc3, hc2] at hend
    refine ⟨hder, ?_, hend, ?_⟩
    · intro t ht
      have h := hpth (Set.projIcc 0 1 zero_le_one (t / v))
      rw [add_scaledPicardInput_eq, hc1, hc2, hc3, coe_projIcc_div hv.1 ht] at h
      exact h
    · rw [zero_div, Set.projIcc_left]
      rw [scaledPicard_path_zero hroot]
      simp
  -- right derivatives at positive times
  have hposDeriv : ∀ u ∈ Ioo 0 ρ, deriv G u = F u := by
    intro u hu
    obtain ⟨s', hs'def⟩ : ∃ s' : ℝ, s' = (u + ρ) / 2 := ⟨_, rfl⟩
    have hs' : s' ∈ Ioo 0 ρ := ⟨by linarith [hu.1, hu.2], by linarith [hu.2]⟩
    have hus' : u < s' := by linarith [hu.2]
    obtain ⟨hder₂, hmem₂, -, hstart₂⟩ := hseg s' hs'
    let Y : ℝ → X := fun t => q₀.2.2 + (w.2 - q₀.2.2) +
      g ((w, s') - c) (Set.projIcc 0 1 zero_le_one (t / s'))
    have hGY : ∀ v ∈ Ioc 0 s', G v = Y v := by
      intro v hv
      have hvρ : v ∈ Ioo 0 ρ := ⟨hv.1, lt_of_le_of_lt hv.2 hs'.2⟩
      obtain ⟨hder₁, hmem₁, hend₁, hstart₁⟩ := hseg v hvρ
      have hEq := eqOn_Icc_of_analytic_right
        (F := fun q : ℝ × X => f (w.1, q₀.2.1 + q.1, q.2))
        (O := {q : ℝ × X | (w.1, q₀.2.1 + q.1, q.2) ∈ S})
        (analyticOnNhd_slice_shift hf w.1 q₀.2.1) (a := 0) (b := v)
        (γ := fun t => q₀.2.2 + (w.2 - q₀.2.2) +
          g ((w, v) - c) (Set.projIcc 0 1 zero_le_one (t / v)))
        (δ := Y)
        (by
          apply Continuous.continuousOn
          exact continuous_const.add ((g ((w, v) - c)).continuous.comp
            (continuous_projIcc.comp (continuous_id.div_const v))))
        hmem₁ hder₁
        (by
          apply Continuous.continuousOn
          exact continuous_const.add ((g ((w, s') - c)).continuous.comp
            (continuous_projIcc.comp (continuous_id.div_const s'))))
        (fun t ht => hder₂ t ⟨ht.1, lt_of_lt_of_le ht.2 hv.2⟩)
        (hstart₁.trans hstart₂.symm)
      have h := hEq (right_mem_Icc.mpr hv.1.le)
      rw [hend₁]
      exact h
    have hright : HasDerivWithinAt G (F u) (Ici u) u := by
      have hY := hder₂ u ⟨hu.1.le, hus'⟩
      have hev' : G =ᶠ[𝓝[Ici u] u] Y := by
        filter_upwards [Ico_mem_nhdsGE hus'] with v hv
        exact hGY v ⟨lt_of_lt_of_le hu.1 hv.1, hv.2.le⟩
      have hGu : G u = Y u := hGY u ⟨hu.1, hus'.le⟩
      have hF : F u = f (w.1, q₀.2.1 + u, Y u) := by
        change f (w.1, q₀.2.1 + u, G u) = _
        rw [hGu]
      rw [hF]
      exact hY.congr_of_eventuallyEq hev' hGu
    have hGu : HasDerivAt G (deriv G u) u :=
      (hGan u ⟨by linarith [hu.1, hρ], hu.2⟩).differentiableAt.hasDerivAt
    exact (uniqueDiffWithinAt_Ici u).eq_deriv _ hGu.hasDerivWithinAt hright
  have hmid : ρ / 2 ∈ Ioo (-ρ) ρ := ⟨by linarith, by linarith⟩
  have hH : EqOn (deriv G - F) 0 (Ioo (-ρ) ρ) := by
    apply AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (hGan.deriv.sub hFan)
      isPreconnected_Ioo hmid
    filter_upwards [isOpen_Ioo.mem_nhds (show ρ / 2 ∈ Ioo 0 ρ from ⟨by linarith, by linarith⟩)]
      with u hu
    simp [hposDeriv u hu]
  have hds : deriv G s = F s := sub_eq_zero.mp (hH hs)
  have hdiff : HasDerivAt G (deriv G s) s := (hGan s hs).differentiableAt.hasDerivAt
  rw [hds] at hdiff
  exact hdiff

end Hilbert16.Flows
