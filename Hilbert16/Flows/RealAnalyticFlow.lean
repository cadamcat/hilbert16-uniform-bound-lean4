import Mathlib.Analysis.Complex.RealDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Flows.Complexification
/-!
# Real analytic local flows

The complex local flow of a real polynomial vector field restricts to its real flow by ODE
uniqueness. Its real-coordinate projection is analytic in time and initial state.
-/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace Hilbert16.Flows

def complexPlaneConjCLE : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  Complex.conjCLE.prodCongr Complex.conjCLE

theorem complexPlaneField_conj (V : PolynomialVectorField) (z : ℂ × ℂ) :
    complexifyPolynomialVectorField V (complexPlaneConjCLE z) =
      complexPlaneConjCLE (complexifyPolynomialVectorField V z) := by
  simpa [complexPlaneConjCLE, Complex.conjCLE_apply] using
    complexifyPolynomialVectorField_conj V z

private theorem complexPlaneToReal_complexify (z : Plane) :
    complexPlaneToRealCLM (complexifyPlanePoint z) = z := by
  ext <;> simp [complexPlaneToRealCLM, complexifyPlanePoint, Complex.reCLM_apply]

/-- A polynomial vector field has a real analytic local flow through every real initial point.
The flow solves the ODE for nearby initial states and short positive times. -/
theorem PolynomialVectorField.exists_real_analytic_local_flow
    (V : PolynomialVectorField) (x₀ : Plane) :
    ∃ (ε : ℝ), 0 < ε ∧ ∃ U : Set Plane, IsOpen U ∧ x₀ ∈ U ∧
      ∃ Φ : ℝ × Plane → Plane,
        AnalyticAt ℝ Φ (0, x₀) ∧
        (∀ x ∈ U, Φ (0, x) = x) ∧
        (∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) ε,
          HasDerivAt (fun s => Φ (s, x)) (V.toFun (Φ (t, x))) t) := by
  let z₀ : ℂ × ℂ := complexifyPlanePoint x₀
  let f : ℂ × ℂ → ℂ × ℂ := complexifyPolynomialVectorField V
  obtain ⟨F, hF, hF₀, hinit, hderiv⟩ :=
    Hilbert16.Flows.PolynomialVectorField.exists_analytic_complex_flow V z₀
  have hf : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have hcont : ContDiffAt ℝ ω f z :=
      (complexifyPolynomialVectorField_analyticAt V z).restrictScalars.contDiffAt
    exact hcont.of_le (by norm_num)
  have hR : 0 < ‖z₀‖ + 1 := by linarith [norm_nonneg z₀]
  let S : Set (ℂ × ℂ) := closedBall 0 (‖z₀‖ + 1)
  have hSconvex : Convex ℝ S := by
    exact convex_closedBall _ _
  have hScompact : IsCompact S := by
    simpa [S] using isCompact_closedBall (0 : ℂ × ℂ) (‖z₀‖ + 1)
  obtain ⟨K, hLip⟩ :=
    hf.contDiffOn.exists_lipschitzOnWith (by norm_num) hSconvex hScompact
  have hballF : Metric.ball (0 : ℂ × ℂ) (‖z₀‖ + 1) ∈ 𝓝 (F 0) := by
    have hz₀ : z₀ ∈ Metric.ball (0 : ℂ × ℂ) (‖z₀‖ + 1) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_add_of_pos_right _ zero_lt_one
    rw [hF₀]
    exact isOpen_ball.mem_nhds hz₀
  have hFnear : ∀ᶠ a in 𝓝 (0 : ℂ × (ℂ × ℂ)), F a ∈ S := by
    filter_upwards [hF.continuousAt.eventually_mem hballF] with a ha
    exact Metric.mem_closedBall.mpr ha.le
  have hstate : ∀ᶠ a in 𝓝 (0 : ℂ × (ℂ × ℂ)),
      HasDerivAt (fun t : ℂ => F (t, a.2)) (f (F a)) a.1 ∧ F a ∈ S :=
    hderiv.and hFnear
  obtain ⟨ρd, hρd, hstateBall⟩ := Metric.eventually_nhds_iff_ball.mp hstate
  obtain ⟨ρi, hρi, hinitBall⟩ := Metric.eventually_nhds_iff_ball.mp hinit
  let ρ := min ρd ρi
  have hρ : 0 < ρ := lt_min hρd hρi
  let ε := ρ / 2
  have hε : 0 < ε := half_pos hρ
  have hεd : ε < ρd := by
    dsimp [ε, ρ]
    exact (half_lt_self hρ).trans_le (min_le_left _ _)
  have hεi : ε < ρi := by
    dsimp [ε, ρ]
    exact (half_lt_self hρ).trans_le (min_le_right _ _)
  let shift : Plane → ℂ × ℂ := fun x => complexifyPlanePoint x - z₀
  let U : Set Plane := shift ⁻¹' Metric.ball 0 ε
  have hEmbedContinuous : Continuous complexifyPlanePoint := by
    exact (Complex.continuous_ofReal.comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd)
  have hshift : Continuous shift := by
    exact hEmbedContinuous.sub continuous_const
  have hU : IsOpen U := isOpen_ball.preimage hshift
  have hx₀ : x₀ ∈ U := by
    dsimp [U]
    change shift x₀ ∈ Metric.ball 0 ε
    rw [Metric.mem_ball, dist_zero_right]
    simpa [shift, z₀, complexifyPlanePoint] using hε
  let Φ : ℝ × Plane → Plane := fun p =>
    complexPlaneToRealCLM (F (complexFlowInput x₀ p))
  have hΦ : AnalyticAt ℝ Φ (0, x₀) :=
    analyticAt_realPartOfComplexFlow F x₀ hF
  refine ⟨ε, hε, U, hU, hx₀, Φ, hΦ, ?_, ?_⟩
  · intro x hx
    have hδ : shift x ∈ Metric.ball 0 ρi := by
      have hδ' : ‖shift x‖ < ε := by
        have := hx
        simpa [U, Metric.mem_ball, dist_zero_right] using this
      rw [Metric.mem_ball, dist_zero_right]
      exact hδ'.trans hεi
    have hstart := hinitBall (shift x) hδ
    have hp : z₀ + shift x = complexifyPlanePoint x := by
      simp [shift]
    have hFx : F (0, shift x) = complexifyPlanePoint x := by
      rw [hstart, hp]
    simpa [Φ, complexFlowInput, complexPlaneToRealCLM, Complex.reCLM_apply,
      shift, z₀, complexifyPlanePoint] using
      congrArg complexPlaneToRealCLM hFx
  · intro x hx t ht
    let δ := shift x
    have hδ : ‖δ‖ < ε := by
      have hmem := hx
      simpa [U, shift, Metric.mem_ball, dist_zero_right, δ] using hmem
    have hδd : ‖δ‖ < ρd := hδ.trans hεd
    have hδi : δ ∈ Metric.ball 0 ρi := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hδ.trans hεi
    have hstart := hinitBall δ hδi
    let γ : ℝ → ℂ × ℂ := fun s => F ((s : ℂ), δ)
    let γc : ℝ → ℂ × ℂ := fun s => complexPlaneConjCLE (γ s)
    have hinput (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
        ((s : ℂ), δ) ∈ Metric.ball 0 ρd := by
      have hsε : ‖(s : ℂ)‖ < ρd := by
        have hsnorm : ‖(s : ℂ)‖ = s := by
          rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
        rw [hsnorm]
        exact (hs.2.trans ht.2).trans_lt hεd
      rw [Metric.mem_ball, dist_zero_right]
      simp only [Prod.norm_def]
      exact max_lt hsε hδd
    have hγderiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
        HasDerivAt γ (f (γ s)) s := by
      have ha := hstateBall (↑s, δ) (hinput s hs)
      have hca : HasDerivAt (fun u : ℂ => F (u, δ))
          (f (F ((s : ℂ), δ))) (s : ℂ) := by
        simpa using ha.1
      have hcomp : HasDerivAt (fun u : ℝ => F ((u : ℂ), δ))
          (f (F ((s : ℂ), δ))) s := by
        have h := (hca.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s
          Complex.ofRealCLM.hasDerivAt
        have hcoef :
            (ContinuousLinearMap.restrictScalars ℝ
              (ContinuousLinearMap.toSpanSingleton ℂ (f (F ((s : ℂ), δ)))) (1 : ℂ)) =
              f (F ((s : ℂ), δ)) := by
          simp [ContinuousLinearMap.toSpanSingleton_apply]
        simpa [Function.comp_def, Complex.ofRealCLM_apply, hcoef] using h
      simpa [γ] using hcomp
    have hγmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : γ s ∈ S := by
      exact (hstateBall (↑s, δ) (hinput s hs)).2
    have hγcderiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
        HasDerivAt γc (f (γc s)) s := by
      have h := (complexPlaneConjCLE.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivAt s (hγderiv s hs))
      have hcomm : f (complexPlaneConjCLE (γ s)) =
          complexPlaneConjCLE (f (γ s)) := by
        simpa [complexPlaneConjCLE, Complex.conjCLE_apply] using
          (complexifyPolynomialVectorField_conj V (γ s))
      simpa [γc, Function.comp_def, hcomm] using h
    have hγcmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : γc s ∈ S := by
      have hn : ‖γc s‖ = ‖γ s‖ := by
        simp [γc, complexPlaneConjCLE, Prod.norm_def]
      simpa [S, Metric.mem_closedBall, dist_zero_right, hn] using hγmem s hs
    have hγcontinuous : ContinuousOn γ (Icc (0 : ℝ) t) :=
      HasDerivAt.continuousOn fun s hs => hγderiv s hs
    have hγccontinuous : ContinuousOn γc (Icc (0 : ℝ) t) :=
      HasDerivAt.continuousOn fun s hs => hγcderiv s hs
    have hstartEq : γ 0 = γc 0 := by
      have hpoint : z₀ + δ = complexifyPlanePoint x := by
        simp [δ, shift, z₀]
      have hγ0 : γ 0 = complexifyPlanePoint x := by
        simpa [γ, Complex.ofReal_zero, hpoint] using hstart
      calc
        γ 0 = complexifyPlanePoint x := hγ0
        _ = complexPlaneConjCLE (complexifyPlanePoint x) := by
          simp [complexPlaneConjCLE, complexifyPlanePoint]
        _ = γc 0 := by simp [γc, hγ0]
    have hEq : EqOn γ γc (Icc (0 : ℝ) t) := by
      apply ODE_solution_unique_of_mem_Icc_right
        (v := fun _ : ℝ => f) (s := fun _ : ℝ => S) (K := K)
        (fun _ _ => hLip)
        hγcontinuous
        (fun s hs => (hγderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
        (fun s hs => hγmem s (Ico_subset_Icc_self hs))
        hγccontinuous
        (fun s hs => (hγcderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
        (fun s hs => hγcmem s (Ico_subset_Icc_self hs)) hstartEq
    have htmem : t ∈ Icc (0 : ℝ) t := ⟨ht.1, le_rfl⟩
    have hconjEq := hEq htmem
    have hrealEq : complexifyPlanePoint (complexPlaneToRealCLM (γ t)) = γ t := by
      have hstar₁ : star (γ t).1 = (γ t).1 := by
        have h := congrArg Prod.fst hconjEq
        simpa [γc, complexPlaneConjCLE, Complex.conjCLE_apply] using h.symm
      have hstar₂ : star (γ t).2 = (γ t).2 := by
        have h := congrArg Prod.snd hconjEq
        simpa [γc, complexPlaneConjCLE, Complex.conjCLE_apply] using h.symm
      change (((γ t).1.re : ℂ), ((γ t).2.re : ℂ)) = ((γ t).1, (γ t).2)
      exact Prod.ext
        ((Complex.ofReal_eq_re_of_isSelfAdjoint hstar₁).mp rfl)
        ((Complex.ofReal_eq_re_of_isSelfAdjoint hstar₂).mp rfl)
    have hfield : f (γ t) = complexifyPlanePoint (V.toFun (complexPlaneToRealCLM (γ t))) := by
      rw [← hrealEq]
      exact complexifyPolynomialVectorField_real V _
    have hderivReal : HasDerivAt
        (fun s : ℝ => complexPlaneToRealCLM (γ s))
        (complexPlaneToRealCLM (f (γ t))) t := by
      exact (complexPlaneToRealCLM.hasFDerivAt.comp_hasDerivAt t (hγderiv t htmem))
    have hcoeff : complexPlaneToRealCLM (f (γ t)) =
        V.toFun (complexPlaneToRealCLM (γ t)) := by
      rw [hfield]
      exact complexPlaneToReal_complexify _
    have hfinal : HasDerivAt (fun s => Φ (s, x)) (V.toFun (Φ (t, x))) t := by
      simpa [Φ, complexFlowInput, δ, shift, γ, hcoeff] using hderivReal
    exact hfinal

/-- Two local solutions of a continuously differentiable polynomial field that agree initially
agree throughout a closed time interval. -/
theorem PolynomialVectorField.eqOn_of_hasDerivAt_Icc
    (V : PolynomialVectorField) (hV : ContDiff ℝ 1 V.toFun)
    {a b : ℝ} {γ δ : ℝ → Plane}
    (hγcontinuous : ContinuousOn γ (Icc a b))
    (hγderiv : ∀ t ∈ Ico a b, HasDerivAt γ (V.toFun (γ t)) t)
    (hδcontinuous : ContinuousOn δ (Icc a b))
    (hδderiv : ∀ t ∈ Ico a b, HasDerivAt δ (V.toFun (δ t)) t)
    (hstart : γ a = δ a) : EqOn γ δ (Icc a b) := by
  have hγcompact : IsCompact (γ '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn hγcontinuous
  have hδcompact : IsCompact (δ '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn hδcontinuous
  obtain ⟨R, hR⟩ := hγcompact.union hδcompact |>.isBounded.subset_closedBall (0 : Plane)
  let S : Set Plane := closedBall (0 : Plane) R
  have hSconvex : Convex ℝ S := convex_closedBall _ _
  have hScompact : IsCompact S := by simpa [S] using isCompact_closedBall (0 : Plane) R
  obtain ⟨K, hLip⟩ := hV.contDiffOn.exists_lipschitzOnWith (by norm_num) hSconvex hScompact
  have hγmem (t : ℝ) (ht : t ∈ Ico a b) : γ t ∈ S :=
    hR (Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
  have hδmem (t : ℝ) (ht : t ∈ Ico a b) : δ t ∈ S :=
    hR (Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ : ℝ => V.toFun) (s := fun _ : ℝ => S) (K := K)
    (fun _ _ => hLip) hγcontinuous
    (fun t ht => (hγderiv t ht).hasDerivWithinAt) hγmem hδcontinuous
    (fun t ht => (hδderiv t ht).hasDerivWithinAt) hδmem hstart

/-- A local analytic flow chart on a positive time interval. -/
structure PositiveAnalyticFlowChart (V : PolynomialVectorField) (x₀ : Plane) where
  timeRadius : ℝ
  timeRadius_pos : 0 < timeRadius
  stateNeighborhood : Set Plane
  stateNeighborhood_open : IsOpen stateNeighborhood
  center_mem : x₀ ∈ stateNeighborhood
  flow : ℝ × Plane → Plane
  flow_analytic : AnalyticOnNhd ℝ flow (Icc (0 : ℝ) timeRadius ×ˢ stateNeighborhood)
  flow_initial : ∀ x ∈ stateNeighborhood, flow (0, x) = x
  flow_deriv : ∀ x ∈ stateNeighborhood, ∀ t ∈ Icc (0 : ℝ) timeRadius,
    HasDerivAt (fun s => flow (s, x)) (V.toFun (flow (t, x))) t

/-- The local analytic flow theorem supplies a chart on a product neighborhood of its base point. -/
theorem PolynomialVectorField.exists_positive_analytic_flow_chart
    (V : PolynomialVectorField) (x₀ : Plane) :
    Nonempty (PositiveAnalyticFlowChart V x₀) := by
  obtain ⟨ε, hε, U, hU, hx₀, Φ, hΦ, hinit, hderiv⟩ :=
    V.exists_real_analytic_local_flow x₀
  obtain ⟨r, hr, hΦball⟩ := hΦ.exists_ball_analyticOnNhd
  let τ := min ε (r / 2)
  let U' := U ∩ Metric.ball x₀ (r / 2)
  have hτ : 0 < τ := by
    dsimp [τ]
    exact lt_min hε (half_pos hr)
  have hU' : IsOpen U' := hU.inter isOpen_ball
  have hx₀' : x₀ ∈ U' := by
    exact ⟨hx₀, Metric.mem_ball_self (half_pos hr)⟩
  have hΦanalytic : AnalyticOnNhd ℝ Φ (Icc (0 : ℝ) τ ×ˢ U') := by
    intro p hp
    rcases hp with ⟨ht, hx⟩
    have htime : ‖p.1‖ < r := by
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (ht.2.trans (min_le_right ε _)).trans_lt (half_lt_self hr)
    have hstate : ‖p.2 - x₀‖ < r := by
      have hxball : dist p.2 x₀ < r / 2 := Metric.mem_ball.mp hx.2
      have hxnorm : ‖p.2 - x₀‖ < r / 2 := by
        simpa [dist_eq_norm] using hxball
      exact hxnorm.trans (half_lt_self hr)
    have hball : (p.1, p.2) ∈ Metric.ball (0, x₀) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (p.1, p.2) - (0, x₀) = (p.1, p.2 - x₀) := by
        ext <;> simp
      rw [hsub, Prod.norm_def]
      exact max_lt htime hstate
    exact hΦball (p.1, p.2) hball
  refine ⟨⟨τ, hτ, U', hU', hx₀', Φ, hΦanalytic, ?_, ?_⟩⟩
  · intro x hx
    exact hinit x hx.1
  · intro x hx t ht
    exact hderiv x hx.1 t ⟨ht.1, ht.2.trans (min_le_left ε _)⟩

/-- A chart flow agrees with any global solution that starts at the same point. -/
theorem PositiveAnalyticFlowChart.matches_solution
    {V : PolynomialVectorField} {x₀ : Plane}
    (C : PositiveAnalyticFlowChart V x₀) (hV : ContDiff ℝ 1 V.toFun)
    {γ : ℝ → Plane} (hγ : IsSolution V γ) {s t : ℝ}
    (hs : γ s ∈ C.stateNeighborhood) (ht : t ∈ Icc (0 : ℝ) C.timeRadius) :
    C.flow (t, γ s) = γ (s + t) := by
  let α : ℝ → Plane := fun u => C.flow (u, γ s)
  let β : ℝ → Plane := fun u => γ (s + u)
  have hαderiv (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) :
      HasDerivAt α (V.toFun (α u)) u := by
    exact C.flow_deriv (γ s) hs u ⟨hu.1, hu.2.trans ht.2⟩
  have hβderiv (u : ℝ) (hu : u ∈ Icc (0 : ℝ) t) :
      HasDerivAt β (V.toFun (β u)) u := by
    simpa [β, Function.comp_def] using
      (hγ (s + u)).scomp u ((hasDerivAt_id u).const_add s)
  have hαcontinuous : ContinuousOn α (Icc (0 : ℝ) t) :=
    HasDerivAt.continuousOn fun u hu => hαderiv u hu
  have hβcontinuous : ContinuousOn β (Icc (0 : ℝ) t) :=
    HasDerivAt.continuousOn fun u hu => hβderiv u hu
  have hstart : α 0 = β 0 := by
    simp [α, β, C.flow_initial (γ s) hs]
  have hEq := PolynomialVectorField.eqOn_of_hasDerivAt_Icc V hV hαcontinuous
    (fun u hu => hαderiv u (Ico_subset_Icc_self hu)) hβcontinuous
    (fun u hu => hβderiv u (Ico_subset_Icc_self hu)) hstart
  have htmem : t ∈ Icc (0 : ℝ) t := ⟨ht.1, le_rfl⟩
  simpa [α, β] using hEq htmem

/-- One analytic segment of a trajectory transfer. -/
structure AnalyticFlowSegment (V : PolynomialVectorField) where
  chartCenter : Plane
  chart : PositiveAnalyticFlowChart V chartCenter
  start : Plane
  start_mem : start ∈ chart.stateNeighborhood
  finish : Plane
  time : ℝ
  time_pos : 0 < time
  time_mem : time ∈ Icc (0 : ℝ) chart.timeRadius
  flow_start : chart.flow (time, start) = finish

namespace AnalyticFlowSegment

def flow {V : PolynomialVectorField} (s : AnalyticFlowSegment V) : ℝ × Plane → Plane :=
  s.chart.flow

theorem flow_analytic {V : PolynomialVectorField} (s : AnalyticFlowSegment V) :
    AnalyticAt ℝ s.flow (s.time, s.start) :=
  s.chart.flow_analytic (s.time, s.start) ⟨s.time_mem, s.start_mem⟩

def map {V : PolynomialVectorField} (s : AnalyticFlowSegment V) : Plane → Plane :=
  fun x => s.flow (s.time, x)

theorem map_analyticAt {V : PolynomialVectorField} (s : AnalyticFlowSegment V) :
    AnalyticAt ℝ s.map s.start := by
  have hinput : AnalyticAt ℝ (fun x : Plane => (s.time, x)) s.start :=
    analyticAt_const.prod analyticAt_id
  exact AnalyticAt.comp (g := s.flow) (f := fun x : Plane => (s.time, x))
    (x := s.start) s.flow_analytic hinput

theorem map_start {V : PolynomialVectorField} (s : AnalyticFlowSegment V) :
    s.map s.start = s.finish := s.flow_start

end AnalyticFlowSegment

/-- A positive analytic flow chart supplies an analytic segment at any permitted time and
initial point in its state neighborhood. -/
def PositiveAnalyticFlowChart.segment {V : PolynomialVectorField} {x₀ : Plane}
    (C : PositiveAnalyticFlowChart V x₀) (h : ℝ) (hpos : 0 < h)
    (hh : h ∈ Icc (0 : ℝ) C.timeRadius)
    (x y : Plane) (hx : x ∈ C.stateNeighborhood)
    (hend : C.flow (h, x) = y) : AnalyticFlowSegment V := by
  exact ⟨x₀, C, x, hx, y, h, hpos, hh, hend⟩

/-- A finite chain of analytic flow segments, with matching base endpoints. -/
inductive AnalyticFlowChain (V : PolynomialVectorField) : Plane → Plane → Type
  | nil (x : Plane) : AnalyticFlowChain V x x
  | append {x y : Plane} (init : AnalyticFlowChain V x y)
      (last : AnalyticFlowSegment V) (hstart : last.start = y) :
      AnalyticFlowChain V x last.finish

namespace AnalyticFlowChain

/-- Append one analytic segment to the end of a finite flow chain. -/
def snoc {V : PolynomialVectorField} {x y : Plane}
    (C : AnalyticFlowChain V x y) (last : AnalyticFlowSegment V)
    (hstart : last.start = y) : AnalyticFlowChain V x last.finish :=
  .append C last hstart

/-- The transfer map obtained by composing a finite chain of analytic segments. -/
def transfer {V : PolynomialVectorField} {x y : Plane} :
    AnalyticFlowChain V x y → Plane → Plane
  | .nil _ => id
  | .append init last _ => last.map ∘ init.transfer

/-- The total time represented by a finite analytic flow chain. -/
def duration {V : PolynomialVectorField} {x y : Plane} :
    AnalyticFlowChain V x y → ℝ
  | .nil _ => 0
  | .append init last _ => init.duration + last.time

theorem duration_nonneg {V : PolynomialVectorField} {x y : Plane}
    (C : AnalyticFlowChain V x y) : 0 ≤ C.duration := by
  induction C with
  | nil => simp [duration]
  | append init last hstart ih =>
      simp only [duration]
      exact add_nonneg ih last.time_pos.le

theorem transfer_snoc {V : PolynomialVectorField} {x y : Plane}
    (C : AnalyticFlowChain V x y) (last : AnalyticFlowSegment V)
    (hstart : last.start = y) :
    (C.snoc last hstart).transfer = last.map ∘ C.transfer := rfl

theorem duration_snoc {V : PolynomialVectorField} {x y : Plane}
    (C : AnalyticFlowChain V x y) (last : AnalyticFlowSegment V)
    (hstart : last.start = y) :
    (C.snoc last hstart).duration = C.duration + last.time := rfl

theorem transfer_base {V : PolynomialVectorField} {x y : Plane}
    (C : AnalyticFlowChain V x y) : C.transfer x = y := by
  induction C with
  | nil => rfl
  | append init last hstart ih =>
      change last.map (init.transfer x) = last.finish
      have hbase : init.transfer x = last.start := ih.trans hstart.symm
      rw [hbase]
      exact last.map_start

theorem transfer_analyticAt {V : PolynomialVectorField} {x y : Plane}
    (C : AnalyticFlowChain V x y) : AnalyticAt ℝ C.transfer x := by
  induction C with
  | nil => simpa [transfer] using (analyticAt_id : AnalyticAt ℝ (fun z : Plane => z) _)
  | append init last hstart ih =>
      have hbase : init.transfer x = last.start :=
        init.transfer_base.trans hstart.symm
      have hlast : AnalyticAt ℝ last.map (init.transfer x) := by
        rw [hbase]
        exact last.map_analyticAt
      change AnalyticAt ℝ (last.map ∘ init.transfer) x
      exact AnalyticAt.comp (g := last.map) (f := init.transfer) (x := x)
        hlast ih

/-- A chain of analytic flow segments follows the reference solution at its terminal time. -/
theorem finish_eq_of_start_eq {V : PolynomialVectorField} {γ : ℝ → Plane}
    (hγ : IsSolution V γ) {s : ℝ} {x y : Plane}
    (C : AnalyticFlowChain V x y) (hstart : x = γ s) :
    y = γ (s + C.duration) := by
  induction C with
  | nil =>
      simpa [AnalyticFlowChain.duration] using hstart
  | append init last hseg ih =>
      have hlastStart : last.start = γ (s + init.duration) := hseg.trans ih
      have hstartMem : γ (s + init.duration) ∈ last.chart.stateNeighborhood := by
        rw [← hlastStart]
        exact last.start_mem
      have hmatch := last.chart.matches_solution (V.contDiff.of_le (by norm_num)) hγ
        (s := s + init.duration) (t := last.time) hstartMem last.time_mem
      have hfinish : last.finish = γ (s + init.duration + last.time) := by
        calc
          last.finish = last.chart.flow (last.time, last.start) := last.flow_start.symm
          _ = last.chart.flow (last.time, γ (s + init.duration)) := by rw [hlastStart]
          _ = γ (s + init.duration + last.time) := hmatch
      simpa [AnalyticFlowChain.duration, add_assoc] using hfinish

end AnalyticFlowChain

/-- A periodic trajectory can be covered by a finite chain of analytic flow charts, followed by
one chart segment returning to its initial point. -/
theorem PolynomialVectorField.exists_analytic_period_flow_chain
    (V : PolynomialVectorField) {γ : ℝ → Plane} {T : ℝ}
    (hγ : IsSolution V γ) (hT : 0 < T) (hperiodic : Function.Periodic γ T) :
    ∃ (x x₀ : Plane) (δ : ℝ)
      (prechain : AnalyticFlowChain V (γ 0) x)
      (C : PositiveAnalyticFlowChart V x₀),
      x ∈ C.stateNeighborhood ∧ 0 < δ ∧ δ < C.timeRadius ∧
        prechain.duration + δ = T ∧ C.flow (δ, x) = γ 0 := by
  let orbit : Set Plane := Set.range γ
  have horbitCompact : IsCompact orbit := periodicOrbit_isCompact hγ hT hperiodic
  let chart : ∀ x : orbit, PositiveAnalyticFlowChart V x.1 := fun x =>
    Classical.choice (PolynomialVectorField.exists_positive_analytic_flow_chart V x.1)
  let coverU : orbit → Set Plane := fun x => (chart x).stateNeighborhood
  have hcoverOpen : ∀ x, IsOpen (coverU x) := fun x => (chart x).stateNeighborhood_open
  have hcover : orbit ⊆ ⋃ x : orbit, coverU x := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, (chart ⟨x, hx⟩).center_mem⟩
  obtain ⟨cover, hfiniteCover⟩ :=
    horbitCompact.elim_finite_subcover coverU hcoverOpen hcover
  have hzeroCover := hfiniteCover (show γ 0 ∈ orbit from ⟨0, rfl⟩)
  obtain ⟨c₀, hc₀, -⟩ := Set.mem_iUnion₂.mp hzeroCover
  have hcoverNonempty : cover.Nonempty := ⟨c₀, hc₀⟩
  let minTime := cover.inf' hcoverNonempty (fun c => (chart c).timeRadius)
  have hminTime : 0 < minTime := by
    rw [Finset.lt_inf'_iff]
    intro c hc
    exact (chart c).timeRadius_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (T / minTime)
  have hNposReal : 0 < (N : ℝ) := by
    have hratio : 0 < T / minTime := div_pos hT hminTime
    linarith
  have hNpos : 0 < N := by exact_mod_cast hNposReal
  let step : ℝ := T / (N : ℝ)
  have hstepPos : 0 < step := div_pos hT hNposReal
  have hprod : T < minTime * (N : ℝ) := by
    have := (div_lt_iff₀ hminTime).1 hN
    simpa [mul_comm] using this
  have hstepLt : step < minTime :=
    (div_lt_iff₀ hNposReal).2 hprod
  have hstepN : step * (N : ℝ) = T := by
    dsimp [step]
    exact div_mul_cancel₀ T (by exact_mod_cast (Nat.ne_of_gt hNpos))
  let time (n : ℕ) : ℝ := step * (n : ℝ)
  have htimeLe (n : ℕ) (hn : n ≤ N) : time n ≤ T := by
    calc
      time n ≤ step * (N : ℝ) := by
        dsimp [time]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (le_of_lt hstepPos)
      _ = T := hstepN
  have htimeSucc (n : ℕ) : time (n + 1) = time n + step := by
    simp [time, Nat.cast_add, mul_add, add_comm]
  have hbuild : ∀ n : ℕ, n ≤ N →
      ∃ C : AnalyticFlowChain V (γ 0) (γ (time n)), C.duration = time n := by
    intro n
    induction n with
    | zero =>
        intro _
        have htime0 : time 0 = 0 := by simp [time]
        rw [htime0]
        exact ⟨AnalyticFlowChain.nil (V := V) (γ 0), rfl⟩
    | succ n ih =>
        intro hn
        have hnlt : n < N := Nat.lt_of_succ_le hn
        obtain ⟨hprev, hprevDur⟩ := ih (Nat.le_of_lt hnlt)
        have hxOrbit : γ (time n) ∈ orbit := ⟨time n, rfl⟩
        let coverWitness := Set.mem_iUnion₂.mp (hfiniteCover hxOrbit)
        let c : orbit := Classical.choose coverWitness
        have hrest := Classical.choose_spec coverWitness
        have hc : c ∈ cover := Classical.choose hrest
        have hxchart : γ (time n) ∈ coverU c := Classical.choose_spec hrest
        let C := chart c
        have htimeChartLt : step < C.timeRadius :=
          hstepLt.trans_le (Finset.inf'_le _ hc)
        have htimeChart : step ∈ Icc (0 : ℝ) C.timeRadius :=
          ⟨le_of_lt hstepPos, le_of_lt htimeChartLt⟩
        let α : ℝ → Plane := fun u => C.flow (u, γ (time n))
        let β : ℝ → Plane := fun u => γ (time n + u)
        have hαderiv (u : ℝ) (hu : u ∈ Icc (0 : ℝ) step) :
            HasDerivAt α (V.toFun (α u)) u := by
          have huC : u ∈ Icc (0 : ℝ) C.timeRadius := by
            refine ⟨hu.1, le_trans hu.2 (le_of_lt htimeChartLt)⟩
          simpa [α] using C.flow_deriv (γ (time n)) hxchart u huC
        have hβderiv (u : ℝ) (hu : u ∈ Icc (0 : ℝ) step) :
            HasDerivAt β (V.toFun (β u)) u := by
          simpa [β, Function.comp_def] using
            (hγ (time n + u)).scomp u ((hasDerivAt_id u).const_add (time n))
        have hαcontinuous : ContinuousOn α (Icc (0 : ℝ) step) :=
          HasDerivAt.continuousOn fun u hu => hαderiv u hu
        have hβcontinuous : ContinuousOn β (Icc (0 : ℝ) step) :=
          HasDerivAt.continuousOn fun u hu => hβderiv u hu
        have hstart : α 0 = β 0 := by
          simp [α, β, C.flow_initial (γ (time n)) hxchart]
        have hEq := PolynomialVectorField.eqOn_of_hasDerivAt_Icc V
          (V.contDiff.of_le (by norm_num)) hαcontinuous
          (fun u hu => hαderiv u (Ico_subset_Icc_self hu)) hβcontinuous
          (fun u hu => hβderiv u (Ico_subset_Icc_self hu)) hstart
        have hend : C.flow (step, γ (time n)) = γ (time (n + 1)) := by
          have h := hEq ⟨le_of_lt hstepPos, le_rfl⟩
          simpa [α, β, htimeSucc] using h
        let segment := PositiveAnalyticFlowChart.segment C step hstepPos htimeChart
          (γ (time n)) (γ (time (n + 1))) hxchart hend
        have hsegmentStart : segment.start = γ (time n) := by
          simp [segment, PositiveAnalyticFlowChart.segment]
        refine ⟨hprev.snoc segment hsegmentStart, ?_⟩
        calc
          (hprev.snoc segment hsegmentStart).duration = hprev.duration + segment.time :=
            AnalyticFlowChain.duration_snoc hprev segment hsegmentStart
          _ = time n + step := by rw [hprevDur]; rfl
          _ = time (n + 1) := (htimeSucc n).symm
  have htimeN : time N = T := by
    dsimp [time]
    exact hstepN
  have hNone : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hNpos)
  let m := N - 1
  have hmplus : m + 1 = N := by
    dsimp [m]
    exact Nat.sub_add_cancel hNone
  have hmle : m ≤ N := by omega
  obtain ⟨prechain, hprefixDuration⟩ := hbuild m hmle
  have hprefixTime : time m + step = T := by
    calc
      time m + step = time (m + 1) := (htimeSucc m).symm
      _ = time N := by rw [hmplus]
      _ = T := htimeN
  have hchainDuration : prechain.duration + step = T := by
    rw [hprefixDuration]
    exact hprefixTime
  have hxOrbit : γ (time m) ∈ orbit := ⟨time m, rfl⟩
  let coverWitness := Set.mem_iUnion₂.mp (hfiniteCover hxOrbit)
  let c : orbit := Classical.choose coverWitness
  have hrest := Classical.choose_spec coverWitness
  have hc : c ∈ cover := Classical.choose hrest
  have hxchart : γ (time m) ∈ coverU c := Classical.choose_spec hrest
  let C := chart c
  have htimeChartLt : step < C.timeRadius :=
    hstepLt.trans_le (Finset.inf'_le _ hc)
  have hlast : C.flow (step, γ (time m)) = γ 0 := by
    have hh := C.matches_solution (V.contDiff.of_le (by norm_num)) hγ
      (s := time m) (t := step) hxchart ⟨le_of_lt hstepPos, htimeChartLt.le⟩
    have htime : time m + step = T := hprefixTime
    have hreturn : γ T = γ 0 := by simpa [zero_add] using hperiodic 0
    have hhT : C.flow (step, γ (time m)) = γ T := by simpa [htime] using hh
    exact hhT.trans hreturn
  exact ⟨γ (time m), c.1, step, prechain, C, hxchart, hstepPos,
    htimeChartLt, hchainDuration, hlast⟩

/-- A periodic solution has a jointly analytic flow transfer near one full period. -/
theorem PolynomialVectorField.exists_analytic_period_flow
    (V : PolynomialVectorField) {γ : ℝ → Plane} {T : ℝ}
    (hγ : IsSolution V γ) (hT : 0 < T) (hperiodic : Function.Periodic γ T) :
    ∃ Φ : ℝ × Plane → Plane,
      AnalyticAt ℝ Φ (T, γ 0) ∧ Φ (T, γ 0) = γ 0 ∧
        ∀ᶠ t in 𝓝 T, Φ (t, γ 0) = γ t := by
  let orbit : Set Plane := Set.range γ
  have horbitCompact : IsCompact orbit := by
    exact periodicOrbit_isCompact hγ hT hperiodic
  let chart : ∀ x : orbit, PositiveAnalyticFlowChart V x.1 := fun x =>
    Classical.choice (PolynomialVectorField.exists_positive_analytic_flow_chart V x.1)
  let coverU : orbit → Set Plane := fun x => (chart x).stateNeighborhood
  have hcoverOpen : ∀ x, IsOpen (coverU x) := fun x => (chart x).stateNeighborhood_open
  have hcover : orbit ⊆ ⋃ x : orbit, coverU x := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, (chart ⟨x, hx⟩).center_mem⟩
  obtain ⟨cover, hfiniteCover⟩ :=
    horbitCompact.elim_finite_subcover coverU hcoverOpen hcover
  have hzeroCover := hfiniteCover (show γ 0 ∈ orbit from ⟨0, rfl⟩)
  obtain ⟨c₀, hc₀, -⟩ := Set.mem_iUnion₂.mp hzeroCover
  have hcoverNonempty : cover.Nonempty := ⟨c₀, hc₀⟩
  let minTime := cover.inf' hcoverNonempty (fun c => (chart c).timeRadius)
  have hminTime : 0 < minTime := by
    rw [Finset.lt_inf'_iff]
    intro c hc
    exact (chart c).timeRadius_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (T / minTime)
  have hNposReal : 0 < (N : ℝ) := by
    have hratio : 0 < T / minTime := div_pos hT hminTime
    linarith
  have hNpos : 0 < N := by exact_mod_cast hNposReal
  let step : ℝ := T / (N : ℝ)
  have hstepPos : 0 < step := div_pos hT hNposReal
  have hprod : T < minTime * (N : ℝ) := by
    have := (div_lt_iff₀ hminTime).1 hN
    simpa [mul_comm] using this
  have hstepLt : step < minTime :=
    (div_lt_iff₀ hNposReal).2 hprod
  have hstepN : step * (N : ℝ) = T := by
    dsimp [step]
    exact div_mul_cancel₀ T (by exact_mod_cast (Nat.ne_of_gt hNpos))
  let time (n : ℕ) : ℝ := step * (n : ℝ)
  have htimeNonneg (n : ℕ) : 0 ≤ time n :=
    mul_nonneg (le_of_lt hstepPos) (Nat.cast_nonneg n)
  have htimeLe (n : ℕ) (hn : n ≤ N) : time n ≤ T := by
    calc
      time n ≤ step * (N : ℝ) := by
        dsimp [time]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (le_of_lt hstepPos)
      _ = T := hstepN
  have htimeSucc (n : ℕ) : time (n + 1) = time n + step := by
    simp [time, Nat.cast_add, mul_add, add_comm]
  have hbuild : ∀ n : ℕ, n ≤ N →
      ∃ C : AnalyticFlowChain V (γ 0) (γ (time n)), C.duration = time n := by
    intro n
    induction n with
    | zero =>
        intro _
        have htime0 : time 0 = 0 := by simp [time]
        rw [htime0]
        exact ⟨AnalyticFlowChain.nil (V := V) (γ 0), rfl⟩
    | succ n ih =>
        intro hn
        have hnlt : n < N := Nat.lt_of_succ_le hn
        obtain ⟨hprev, hprevDur⟩ := ih (Nat.le_of_lt hnlt)
        have hxOrbit : γ (time n) ∈ orbit := ⟨time n, rfl⟩
        let coverWitness := Set.mem_iUnion₂.mp (hfiniteCover hxOrbit)
        let c : orbit := Classical.choose coverWitness
        have hrest := Classical.choose_spec coverWitness
        have hc : c ∈ cover := Classical.choose hrest
        have hxchart : γ (time n) ∈ coverU c := Classical.choose_spec hrest
        let C := chart c
        have htimeChartLt : step < C.timeRadius :=
          hstepLt.trans_le (Finset.inf'_le _ hc)
        have htimeChart : step ∈ Icc (0 : ℝ) C.timeRadius :=
          ⟨le_of_lt hstepPos, le_of_lt htimeChartLt⟩
        let α : ℝ → Plane := fun u => C.flow (u, γ (time n))
        let β : ℝ → Plane := fun u => γ (time n + u)
        have hαderiv (u : ℝ) (hu : u ∈ Icc (0 : ℝ) step) :
            HasDerivAt α (V.toFun (α u)) u := by
          have huC : u ∈ Icc (0 : ℝ) C.timeRadius := by
            refine ⟨hu.1, le_trans hu.2 (le_of_lt htimeChartLt)⟩
          simpa [α] using C.flow_deriv (γ (time n)) hxchart u huC
        have hβderiv (u : ℝ) (hu : u ∈ Icc (0 : ℝ) step) :
            HasDerivAt β (V.toFun (β u)) u := by
          simpa [β, Function.comp_def] using
            (hγ (time n + u)).scomp u ((hasDerivAt_id u).const_add (time n))
        have hαcontinuous : ContinuousOn α (Icc (0 : ℝ) step) :=
          HasDerivAt.continuousOn fun u hu => hαderiv u hu
        have hβcontinuous : ContinuousOn β (Icc (0 : ℝ) step) :=
          HasDerivAt.continuousOn fun u hu => hβderiv u hu
        have hstart : α 0 = β 0 := by
          simp [α, β, C.flow_initial (γ (time n)) hxchart]
        have hEq := PolynomialVectorField.eqOn_of_hasDerivAt_Icc V
          (V.contDiff.of_le (by norm_num)) hαcontinuous
          (fun u hu => hαderiv u (Ico_subset_Icc_self hu)) hβcontinuous
          (fun u hu => hβderiv u (Ico_subset_Icc_self hu)) hstart
        have hend : C.flow (step, γ (time n)) = γ (time (n + 1)) := by
          have h := hEq ⟨le_of_lt hstepPos, le_rfl⟩
          simpa [α, β, htimeSucc] using h
        let segment := PositiveAnalyticFlowChart.segment C step hstepPos htimeChart
          (γ (time n)) (γ (time (n + 1))) hxchart hend
        have hsegmentStart : segment.start = γ (time n) := by
          simp [segment, PositiveAnalyticFlowChart.segment]
        refine ⟨hprev.snoc segment hsegmentStart, ?_⟩
        calc
          (hprev.snoc segment hsegmentStart).duration = hprev.duration + segment.time :=
            AnalyticFlowChain.duration_snoc hprev segment hsegmentStart
          _ = time n + step := by rw [hprevDur]; rfl
          _ = time (n + 1) := (htimeSucc n).symm
  have htimeN : time N = T := by
    dsimp [time]
    exact hstepN
  have hNone : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hNpos)
  let m := N - 1
  have hmplus : m + 1 = N := by
    dsimp [m]
    exact Nat.sub_add_cancel hNone
  have hmle : m ≤ N := by omega
  obtain ⟨prechain, hprefixDuration⟩ := hbuild m hmle
  have hprefixBase : prechain.transfer (γ 0) = γ (time m) := prechain.transfer_base
  have hprefixTime : time m + step = T := by
    calc
      time m + step = time (m + 1) := (htimeSucc m).symm
      _ = time N := by rw [hmplus]
      _ = T := htimeN
  have hbaseStep : T - prechain.duration = step := by
    rw [hprefixDuration]
    linarith [hprefixTime]
  have hxOrbit : γ (time m) ∈ orbit := ⟨time m, rfl⟩
  let coverWitness := Set.mem_iUnion₂.mp (hfiniteCover hxOrbit)
  let c : orbit := Classical.choose coverWitness
  have hrest := Classical.choose_spec coverWitness
  have hc : c ∈ cover := Classical.choose hrest
  have hxchart : γ (time m) ∈ coverU c := Classical.choose_spec hrest
  let C := chart c
  have htimeChartLt : step < C.timeRadius :=
    hstepLt.trans_le (Finset.inf'_le _ hc)
  have htimeChart : step ∈ Icc (0 : ℝ) C.timeRadius :=
    ⟨le_of_lt hstepPos, le_of_lt htimeChartLt⟩
  have hlast : C.flow (step, γ (time m)) = γ T := by
    have hh := C.matches_solution (V.contDiff.of_le (by norm_num)) hγ
      (s := time m) (t := step) hxchart htimeChart
    simpa [hprefixTime] using hh
  let input : ℝ × Plane → ℝ × Plane := fun p =>
    (p.1 - prechain.duration, prechain.transfer p.2)
  have htimeAnalytic : AnalyticAt ℝ
      (fun p : ℝ × Plane => p.1 - prechain.duration) (T, γ 0) :=
    analyticAt_fst.sub analyticAt_const
  have hstateAnalytic : AnalyticAt ℝ
      (fun p : ℝ × Plane => prechain.transfer p.2) (T, γ 0) :=
    AnalyticAt.comp (g := prechain.transfer) (f := fun p : ℝ × Plane => p.2)
      (x := (T, γ 0)) prechain.transfer_analyticAt analyticAt_snd
  have hinput : AnalyticAt ℝ input (T, γ 0) := by
    change AnalyticAt ℝ
      (fun p : ℝ × Plane => (p.1 - prechain.duration, prechain.transfer p.2)) (T, γ 0)
    exact htimeAnalytic.prod hstateAnalytic
  have hinputBase : input (T, γ 0) = (step, γ (time m)) := by
    change (T - prechain.duration, prechain.transfer (γ 0)) = (step, γ (time m))
    exact Prod.ext hbaseStep hprefixBase
  have hlastAnalytic : AnalyticAt ℝ C.flow (step, γ (time m)) :=
    C.flow_analytic (step, γ (time m)) ⟨htimeChart, hxchart⟩
  have houter : AnalyticAt ℝ C.flow (input (T, γ 0)) := by
    rw [hinputBase]
    exact hlastAnalytic
  let Φ : ℝ × Plane → Plane := fun p => C.flow (input p)
  have hΦ : AnalyticAt ℝ Φ (T, γ 0) := by
    change AnalyticAt ℝ (C.flow ∘ input) (T, γ 0)
    exact AnalyticAt.comp (g := C.flow) (f := input) (x := (T, γ 0)) houter hinput
  have hΦbase : Φ (T, γ 0) = γ 0 := by
    dsimp [Φ, input]
    rw [hbaseStep, hprefixBase, hlast]
    simpa [zero_add] using hperiodic 0
  have hgap : 0 < C.timeRadius - step := sub_pos.mpr htimeChartLt
  let η := min step (C.timeRadius - step) / 2
  have hη : 0 < η := half_pos (lt_min hstepPos hgap)
  have hηstep : η < step := by
    dsimp [η]
    exact (half_lt_self (lt_min hstepPos hgap)).trans_le (min_le_left _ _)
  have hηgap : η < C.timeRadius - step := by
    dsimp [η]
    exact (half_lt_self (lt_min hstepPos hgap)).trans_le (min_le_right _ _)
  have hwindow : Ioo (T - η) (T + η) ∈ 𝓝 T :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hnear : ∀ᶠ t in 𝓝 T, Φ (t, γ 0) = γ t := by
    filter_upwards [hwindow] with t ht
    have hq : t - prechain.duration = step + (t - T) := by
      rw [← hbaseStep]
      ring
    have hqpos : 0 ≤ t - prechain.duration := by
      rw [hq]
      linarith [ht.1]
    have hqle : t - prechain.duration ≤ C.timeRadius := by
      rw [hq]
      linarith [ht.2]
    have hqmem : t - prechain.duration ∈ Icc (0 : ℝ) C.timeRadius := ⟨hqpos, hqle⟩
    have hh := C.matches_solution (V.contDiff.of_le (by norm_num)) hγ
      (s := time m) (t := t - prechain.duration) hxchart hqmem
    dsimp [Φ, input]
    rw [hprefixBase]
    have hsum : time m + (t - prechain.duration) = t := by
      rw [hprefixDuration]
      ring
    rw [hsum] at hh
    exact hh
  exact ⟨Φ, hΦ, hΦbase, hnear⟩

/-- The state transfer at a positive period is an analytic map of the initial point. -/
theorem PolynomialVectorField.exists_analytic_period_transfer
    (V : PolynomialVectorField) {γ : ℝ → Plane} {T : ℝ}
    (hγ : IsSolution V γ) (hT : 0 < T) (hperiodic : Function.Periodic γ T) :
    ∃ P : Plane → Plane, AnalyticAt ℝ P (γ 0) ∧ P (γ 0) = γ 0 := by
  obtain ⟨Φ, hΦ, hbase, -⟩ :=
    PolynomialVectorField.exists_analytic_period_flow V hγ hT hperiodic
  let P : Plane → Plane := fun x => Φ (T, x)
  have hP : AnalyticAt ℝ P (γ 0) := by
    change AnalyticAt ℝ (Φ ∘ fun x : Plane => (T, x)) (γ 0)
    exact AnalyticAt.comp (g := Φ) (f := fun x : Plane => (T, x))
      (x := γ 0) hΦ (analyticAt_const.prod analyticAt_id)
  exact ⟨P, hP, hbase⟩

end Hilbert16.Flows
