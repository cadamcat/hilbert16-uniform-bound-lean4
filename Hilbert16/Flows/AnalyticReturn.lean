import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Challenge
import Hilbert16.Flows.AnalyticImplicit
import Hilbert16.Flows.Basic
import Hilbert16.Flows.ContinuousFlowTube
import Hilbert16.Flows.PeriodicExtension
import Hilbert16.Flows.RealAnalyticFlow
import Hilbert16.Flows.Transversal
/-!
# Analytic return times

Transversality makes the scalar section equation invertible in the time variable. The analytic
implicit-function theorem then gives a local analytic return time and an analytic return
coordinate.
-/

noncomputable section

open Filter
open Set
open scoped Topology

universe u

namespace Hilbert16.Flows

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A scalar continuous linear map is invertible when its value at `1` is nonzero. -/
theorem ContinuousLinearMap.isInvertible_of_apply_one_ne_zero
    {A : ℝ →L[ℝ] ℝ} (hA : A 1 ≠ 0) : A.IsInvertible := by
  rw [← ContinuousLinearMap.toSpanSingleton_apply_map_one (R₁ := ℝ) A]
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ (A 1)⁻¹) ?_ ?_
  · rw [ContinuousLinearMap.toSpanSingleton_comp_toSpanSingleton]
    ext
    simp [smul_eq_mul, hA]
  · rw [ContinuousLinearMap.toSpanSingleton_comp_toSpanSingleton]
    ext
    simp [smul_eq_mul, hA]

private theorem inr_fderiv_isInvertible_of_hasDerivAt
    {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f u)
    (hline : HasDerivAt (fun t => f (u.1, t)) c u.2)
    (hc : c ≠ 0) :
    ((fderiv ℝ f u) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  let A : ℝ →L[ℝ] ℝ := (fderiv ℝ f u) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hcomp : HasFDerivAt (fun t : ℝ => f (u.1, t)) A u.2 := by
    have hmap : HasFDerivAt (fun t : ℝ => (u.1, t))
        (ContinuousLinearMap.inr ℝ ℝ ℝ) u.2 :=
      hasFDerivAt_prodMk_right u.1 u.2
    have h := hf.hasFDerivAt.comp u.2 hmap
    simpa only [Function.comp_def, A] using h
  have hA : A 1 = c := by
    exact hcomp.hasDerivAt.unique hline
  change A.IsInvertible
  rw [← ContinuousLinearMap.toSpanSingleton_apply_map_one (R₁ := ℝ) A, hA]
  apply ContinuousLinearMap.isInvertible_of_apply_one_ne_zero
  simp [hc]

/-- A transverse analytic section crossing has an analytic hitting time near a periodic
return. The scalar section equation is the signed coordinate supplied by `sectionFunction`. -/
theorem exists_analytic_transversal_return_time
    (flow : ℝ × E → E) (sectionFunction : E → ℝ) (sec : ℝ → E)
    {r₀ T c : ℝ}
    (hT : 0 < T)
    (hflow : AnalyticAt ℝ flow (T, sec r₀))
    (hsectionFunction : AnalyticAt ℝ sectionFunction (flow (T, sec r₀)))
    (hsection : AnalyticAt ℝ sec r₀)
    (hreturn : flow (T, sec r₀) = sec r₀)
    (hzero : sectionFunction (sec r₀) = 0)
    (htrans : HasDerivAt (fun t => sectionFunction (flow (t, sec r₀))) c T)
    (hc : c ≠ 0) :
    ∃ τ : ℝ → ℝ, AnalyticAt ℝ τ r₀ ∧ τ r₀ = T ∧
      (∀ᶠ r in 𝓝 r₀, 0 < τ r) ∧
      ∀ᶠ r in 𝓝 r₀, sectionFunction (flow (τ r, sec r)) = 0 := by
  let equation : ℝ × ℝ → ℝ := fun z => sectionFunction (flow (z.2, sec z.1))
  have hpath : AnalyticAt ℝ (fun z : ℝ × ℝ => (z.2, sec z.1)) (r₀, T) := by
    exact analyticAt_snd.prod (AnalyticAt.comp hsection analyticAt_fst)
  have hequation : AnalyticAt ℝ equation (r₀, T) := by
    have hflow' : AnalyticAt ℝ (fun z : ℝ × ℝ => flow (z.2, sec z.1)) (r₀, T) := by
      exact AnalyticAt.comp hflow hpath
    exact AnalyticAt.comp hsectionFunction hflow'
  have hbase : equation (r₀, T) = 0 := by
    simp [equation, hreturn, hzero]
  have hline : HasDerivAt (fun t => equation (r₀, t)) c T := by
    simpa [equation] using htrans
  have hinv :
      ((fderiv ℝ equation (r₀, T)) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    inr_fderiv_isInvertible_of_hasDerivAt hequation.differentiableAt hline hc
  obtain ⟨τ, hτ, hτbase, hroot⟩ :=
    exists_analytic_implicit_root hequation hinv hbase
  have hτpos : ∀ᶠ r in 𝓝 r₀, 0 < τ r := by
    have hs : Ioi (0 : ℝ) ∈ 𝓝 (τ r₀) :=
      isOpen_Ioi.mem_nhds (by simpa [hτbase] using hT)
    exact hτ.continuousAt.eventually hs
  exact ⟨τ, hτ, hτbase, hτpos, hroot⟩

/-- The analytic hitting time from a transverse crossing gives an analytic return coordinate on
the chosen section. -/
theorem exists_analytic_poincare_return_coordinate
    (flow : ℝ × E → E) (sectionFunction : E → ℝ) (sec : ℝ → E)
    (coordinate : E → ℝ) {r₀ T c : ℝ}
    (hT : 0 < T)
    (hflow : AnalyticAt ℝ flow (T, sec r₀))
    (hsectionFunction : AnalyticAt ℝ sectionFunction (flow (T, sec r₀)))
    (hsection : AnalyticAt ℝ sec r₀)
    (hcoordinate : AnalyticAt ℝ coordinate (flow (T, sec r₀)))
    (hsectionCoordinate : ∀ x, sectionFunction x = 0 → sec (coordinate x) = x)
    (hreturn : flow (T, sec r₀) = sec r₀)
    (hzero : sectionFunction (sec r₀) = 0)
    (htrans : HasDerivAt (fun t => sectionFunction (flow (t, sec r₀))) c T)
    (hc : c ≠ 0) :
    ∃ τ : ℝ → ℝ, ∃ P : ℝ → ℝ,
      AnalyticAt ℝ τ r₀ ∧ τ r₀ = T ∧
      AnalyticAt ℝ P r₀ ∧
      (∀ᶠ r in 𝓝 r₀, 0 < τ r) ∧
      (∀ᶠ r in 𝓝 r₀, sectionFunction (flow (τ r, sec r)) = 0) ∧
      (∀ᶠ r in 𝓝 r₀, flow (τ r, sec r) = sec (P r)) := by
  obtain ⟨τ, hτ, hτbase, hτpos, hroot⟩ := exists_analytic_transversal_return_time
    flow sectionFunction sec hT hflow hsectionFunction hsection hreturn hzero htrans hc
  let P : ℝ → ℝ := fun r => coordinate (flow (τ r, sec r))
  have hP : AnalyticAt ℝ P r₀ := by
    apply analyticAt_poincareReturnCoordinate flow sec coordinate τ r₀
    · simpa [hτbase] using hflow
    · exact hsection
    · simpa [hτbase] using hcoordinate
    · exact hτ
  have hreturnSection : ∀ᶠ r in 𝓝 r₀, flow (τ r, sec r) = sec (P r) := by
    filter_upwards [hroot] with r hr
    dsimp [P]
    exact (hsectionCoordinate _ hr).symm
  exact ⟨τ, P, hτ, hτbase, hP, hτpos, hroot, hreturnSection⟩

/-- A periodic solution of a planar polynomial field has an analytic local return map on any
analytic section with a nonzero crossing derivative. -/
theorem PolynomialVectorField.exists_analytic_poincare_return_coordinate
    (V : PolynomialVectorField) {γ : ℝ → Plane} {T r₀ : ℝ}
    (hγ : IsSolution V γ) (hT : 0 < T) (hperiodic : Function.Periodic γ T)
    (sec : ℝ → Plane) (sectionFunction coordinate : Plane → ℝ)
    (hsection : AnalyticAt ℝ sec r₀)
    (hsectionFunction : AnalyticAt ℝ sectionFunction (γ 0))
    (hcoordinate : AnalyticAt ℝ coordinate (γ 0))
    (hsecBase : sec r₀ = γ 0)
    (hsectionCoordinate : ∀ x, sectionFunction x = 0 → sec (coordinate x) = x)
    (hzero : sectionFunction (γ 0) = 0)
    (hc : (fderiv ℝ sectionFunction (γ 0)) (V.toFun (γ 0)) ≠ 0) :
    ∃ Φ : ℝ × Plane → Plane, ∃ τ : ℝ → ℝ, ∃ P : ℝ → ℝ,
      AnalyticAt ℝ Φ (T, γ 0) ∧ Φ (T, γ 0) = γ 0 ∧
      AnalyticAt ℝ τ r₀ ∧ τ r₀ = T ∧ AnalyticAt ℝ P r₀ ∧
      (∀ᶠ r in 𝓝 r₀, 0 < τ r) ∧
      (∀ᶠ r in 𝓝 r₀, sectionFunction (Φ (τ r, sec r)) = 0) ∧
      (∀ᶠ r in 𝓝 r₀, Φ (τ r, sec r) = sec (P r)) := by
  obtain ⟨Φ, hΦ, hΦbase, hΦnear⟩ :=
    PolynomialVectorField.exists_analytic_period_flow V hγ hT hperiodic
  have hflow : AnalyticAt ℝ Φ (T, sec r₀) := by
    rw [hsecBase]
    exact hΦ
  have hΦreturn : Φ (T, sec r₀) = γ 0 := by
    rw [hsecBase]
    exact hΦbase
  have hreturn : Φ (T, sec r₀) = sec r₀ := by
    rw [hΦreturn, hsecBase]
  have hsectionFunction' : AnalyticAt ℝ sectionFunction (Φ (T, sec r₀)) := by
    rw [hΦreturn]
    exact hsectionFunction
  have hcoordinate' : AnalyticAt ℝ coordinate (Φ (T, sec r₀)) := by
    rw [hΦreturn]
    exact hcoordinate
  have hzero' : sectionFunction (sec r₀) = 0 := by
    simpa [hsecBase] using hzero
  have hperiodReturn : γ T = γ 0 := by
    simpa using hperiodic 0
  let c : ℝ := (fderiv ℝ sectionFunction (γ 0)) (V.toFun (γ 0))
  have htrajectoryDeriv :
      HasDerivAt (fun t => sectionFunction (γ t)) c T := by
    have hSFderiv : HasFDerivAt sectionFunction
        (fderiv ℝ sectionFunction (γ T)) (γ T) := by
      simpa [hperiodReturn] using hsectionFunction.differentiableAt.hasFDerivAt
    have h := hSFderiv.comp_hasDerivAt T (hγ T)
    simpa [Function.comp_def, c, hperiodReturn] using h
  have hflowNear : ∀ᶠ t in 𝓝 T, Φ (t, sec r₀) = γ t := by
    filter_upwards [hΦnear] with t ht
    simpa [hsecBase] using ht
  have hflowSectionEq :
      (fun t => sectionFunction (Φ (t, sec r₀))) =ᶠ[𝓝 T]
        (fun t => sectionFunction (γ t)) := by
    filter_upwards [hflowNear] with t ht
    rw [ht]
  have htrans : HasDerivAt
      (fun t => sectionFunction (Φ (t, sec r₀))) c T :=
    htrajectoryDeriv.congr_of_eventuallyEq hflowSectionEq
  have hc' : c ≠ 0 := by simpa [c] using hc
  obtain ⟨τ, P, hτ, hτbase, hP, hτpos, hroot, hreturnSection⟩ :=
    Hilbert16.Flows.exists_analytic_poincare_return_coordinate
      Φ sectionFunction sec coordinate
      hT hflow hsectionFunction' hsection hcoordinate' hsectionCoordinate hreturn hzero'
      htrans hc'
  exact ⟨Φ, τ, P, hΦ, hΦbase, hτ, hτbase, hP, hτpos, hroot, hreturnSection⟩

/-- The analytic return time and return coordinate agree with a continuous solution tube built
from the same period flow decomposition. -/
theorem PolynomialVectorField.exists_analytic_poincare_return_coordinate_with_tube
    (V : PolynomialVectorField) {γ : ℝ → Plane} {T r₀ : ℝ}
    (hγ : IsSolution V γ) (hT : 0 < T) (hperiodic : Function.Periodic γ T)
    (sec : ℝ → Plane) (sectionFunction coordinate : Plane → ℝ)
    (hsection : AnalyticAt ℝ sec r₀)
    (hsectionFunction : AnalyticAt ℝ sectionFunction (γ 0))
    (hcoordinate : AnalyticAt ℝ coordinate (γ 0))
    (hsecBase : sec r₀ = γ 0)
    (hsectionCoordinate : ∀ x, sectionFunction x = 0 → sec (coordinate x) = x)
    (hzero : sectionFunction (γ 0) = 0)
    (hc : (fderiv ℝ sectionFunction (γ 0)) (V.toFun (γ 0)) ≠ 0) :
    ∃ Φ : ℝ × Plane → Plane, ∃ τ : ℝ → ℝ, ∃ P : ℝ → ℝ,
      ∃ ε : ℝ, ∃ tube : ContinuousFlowTube V γ (T + ε),
      AnalyticAt ℝ Φ (T, γ 0) ∧ Φ (T, γ 0) = γ 0 ∧ 0 < ε ∧
      AnalyticAt ℝ τ r₀ ∧ τ r₀ = T ∧ AnalyticAt ℝ P r₀ ∧
      (∀ᶠ r in 𝓝 r₀, 0 < τ r) ∧
      (∀ᶠ r in 𝓝 r₀, sectionFunction (tube.flow (sec r, τ r)) = 0) ∧
      (∀ᶠ r in 𝓝 r₀, tube.flow (sec r, τ r) = sec (P r)) := by
  obtain ⟨Φ, hΦ, hΦbase, ε, hε, tube, hΦtube⟩ :=
    V.exists_analytic_period_flow_with_tube hγ hT hperiodic
  let path : ℝ → ℝ × Plane := fun t => (t, γ 0)
  have hpath : ContinuousAt path T := continuousAt_id.prodMk continuousAt_const
  have hΦtubeOnReference : ∀ᶠ t in 𝓝 T, Φ (t, γ 0) = tube.flow (γ 0, t) := by
    have h := hpath.eventually hΦtube
    simpa [path] using h
  have htimeWindow : Ioo (T / 2) (T + ε) ∈ 𝓝 T :=
    Ioo_mem_nhds (by linarith [hT]) (by linarith [hε])
  have hΦnear : ∀ᶠ t in 𝓝 T, Φ (t, γ 0) = γ t := by
    filter_upwards [hΦtubeOnReference, htimeWindow] with t ht htw
    have htime : t ∈ Icc (0 : ℝ) (T + ε) :=
      ⟨by linarith [hT, htw.1], htw.2.le⟩
    rw [ht, tube.flow_reference t htime]
  have hflow : AnalyticAt ℝ Φ (T, sec r₀) := by
    rw [hsecBase]
    exact hΦ
  have hΦreturn : Φ (T, sec r₀) = γ 0 := by
    rw [hsecBase]
    exact hΦbase
  have hreturn : Φ (T, sec r₀) = sec r₀ := by
    calc
      Φ (T, sec r₀) = γ 0 := hΦreturn
      _ = sec r₀ := hsecBase.symm
  have hsectionFunction' : AnalyticAt ℝ sectionFunction (Φ (T, sec r₀)) := by
    rw [hΦreturn]
    exact hsectionFunction
  have hcoordinate' : AnalyticAt ℝ coordinate (Φ (T, sec r₀)) := by
    rw [hΦreturn]
    exact hcoordinate
  have hzero' : sectionFunction (sec r₀) = 0 := by
    simpa [hsecBase] using hzero
  have hperiodReturn : γ T = γ 0 := by simpa using hperiodic 0
  let c : ℝ := (fderiv ℝ sectionFunction (γ 0)) (V.toFun (γ 0))
  have htrajectoryDeriv :
      HasDerivAt (fun t => sectionFunction (γ t)) c T := by
    have hSFderiv : HasFDerivAt sectionFunction
        (fderiv ℝ sectionFunction (γ T)) (γ T) := by
      simpa [hperiodReturn] using hsectionFunction.differentiableAt.hasFDerivAt
    have h := hSFderiv.comp_hasDerivAt T (hγ T)
    simpa [Function.comp_def, c, hperiodReturn] using h
  have hflowNearSection : ∀ᶠ t in 𝓝 T, Φ (t, sec r₀) = γ t := by
    filter_upwards [hΦnear] with t ht
    simpa [hsecBase] using ht
  have hflowSectionEq :
      (fun t => sectionFunction (Φ (t, sec r₀))) =ᶠ[𝓝 T]
        (fun t => sectionFunction (γ t)) := by
    filter_upwards [hflowNearSection] with t ht
    rw [ht]
  have htrans : HasDerivAt
      (fun t => sectionFunction (Φ (t, sec r₀))) c T :=
    htrajectoryDeriv.congr_of_eventuallyEq hflowSectionEq
  have hc' : c ≠ 0 := by simpa [c] using hc
  obtain ⟨τ, P, hτ, hτbase, hP, hτpos, hroot, hreturnSection⟩ :=
    Hilbert16.Flows.exists_analytic_poincare_return_coordinate
      Φ sectionFunction sec coordinate
      hT hflow hsectionFunction' hsection hcoordinate' hsectionCoordinate hreturn hzero'
      htrans hc'
  have hτTendsto : Tendsto τ (𝓝 r₀) (𝓝 T) := by
    rw [← hτbase]
    exact hτ.continuousAt
  have hgraphContinuous : ContinuousAt (fun r => (τ r, sec r)) r₀ :=
    hτ.continuousAt.prodMk hsection.continuousAt
  have hgraphBase : (τ r₀, sec r₀) = (T, γ 0) := by simp [hτbase, hsecBase]
  have hgraph : ∀ᶠ r in 𝓝 r₀,
      Φ (τ r, sec r) = tube.flow (sec r, τ r) := by
    have hmatch : ∀ᶠ p in 𝓝 (τ r₀, sec r₀),
        Φ p = tube.flow (p.2, p.1) := by
      rw [hgraphBase]
      exact hΦtube
    exact hgraphContinuous.eventually hmatch
  have hrootTube : ∀ᶠ r in 𝓝 r₀, sectionFunction (tube.flow (sec r, τ r)) = 0 := by
    filter_upwards [hroot, hgraph] with r hr hmatch
    rw [← hmatch]
    exact hr
  have hreturnSectionTube : ∀ᶠ r in 𝓝 r₀,
      tube.flow (sec r, τ r) = sec (P r) := by
    filter_upwards [hreturnSection, hgraph] with r hr hmatch
    rw [← hmatch]
    exact hr
  exact ⟨Φ, τ, P, ε, tube, hΦ, hΦbase, hε, hτ, hτbase, hP,
    hτpos, hrootTube, hreturnSectionTube⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- On a section with an injective parameterization, a fixed point is exactly a return to the
initial section point. -/
theorem poincare_fixedPoint_iff_return
    (flow : ℝ × E → E) (sec : ℝ → E) (P τ : ℝ → ℝ) (r : ℝ)
    (hinjective : Function.Injective sec)
    (hreturn : flow (τ r, sec r) = sec (P r)) :
    P r = r ↔ flow (τ r, sec r) = sec r := by
  constructor
  · intro hfix
    rw [hreturn, hfix]
  · intro hperiod
    apply hinjective
    calc
      sec (P r) = flow (τ r, sec r) := hreturn.symm
      _ = sec r := hperiod

/-- A fixed point of a selected return map extends the solution segment over one positive return
time to a global periodic solution. -/
theorem exists_global_periodic_solution_of_poincare_fixedPoint
    {V : PolynomialVectorField} (flow : ℝ × Plane → Plane) (sec : ℝ → Plane)
    (P τ : ℝ → ℝ) (r : ℝ)
    (hsegment : ∀ t ∈ Icc 0 (τ r),
      HasDerivAt (fun s => flow (s, sec r))
        (V.toFun (flow (t, sec r))) t)
    (hinitial : flow (0, sec r) = sec r)
    (hreturn : flow (τ r, sec r) = sec (P r))
    (hfix : P r = r) (hT : 0 < τ r) :
    ∃ Γ : ℝ → Plane, IsSolution V Γ ∧ Function.Periodic Γ (τ r) ∧
      ∀ t ∈ Icc 0 (τ r), Γ t = flow (t, sec r) := by
  let z : ℝ → Plane := fun t => flow (t, sec r)
  have hz : ∀ t ∈ Icc 0 (τ r), HasDerivAt z (V.toFun (z t)) t := by
    intro t ht
    simpa [z] using hsegment t ht
  have hreturn' : z (τ r) = z 0 := by
    calc
      z (τ r) = sec (P r) := hreturn
      _ = sec r := congrArg sec hfix
      _ = z 0 := hinitial.symm
  obtain ⟨Γ, hΓ, hΓperiod, hΓsegment⟩ :=
    exists_global_periodic_solution_of_segment hT hz hreturn'
  exact ⟨Γ, hΓ, hΓperiod, by simpa [z] using hΓsegment⟩

/-- A fixed point return with a nonconstant solution segment produces a periodic orbit, after the
segment is extended periodically to all real times. -/
theorem IsSolution.periodicOrbit_of_poincare_fixedPoint_of_segment
    {V : PolynomialVectorField} (flow : ℝ × Plane → Plane) (sec : ℝ → Plane)
    (P τ : ℝ → ℝ) (r : ℝ)
    (hsegment : ∀ t ∈ Icc 0 (τ r),
      HasDerivAt (fun s => flow (s, sec r))
        (V.toFun (flow (t, sec r))) t)
    (hinitial : flow (0, sec r) = sec r)
    (hreturn : flow (τ r, sec r) = sec (P r))
    (hfix : P r = r) (hT : 0 < τ r)
    (hnonconstant : ∃ s t, s ∈ Icc 0 (τ r) ∧ t ∈ Icc 0 (τ r) ∧
      flow (s, sec r) ≠ flow (t, sec r)) :
    IsPeriodicOrbit V (Set.range (periodicExtension (fun t => flow (t, sec r)) (τ r))) := by
  let z : ℝ → Plane := fun t => flow (t, sec r)
  have hz : ∀ t ∈ Icc 0 (τ r), HasDerivAt z (V.toFun (z t)) t := by
    intro t ht
    simpa [z] using hsegment t ht
  have hreturn' : z (τ r) = z 0 := by
    calc
      z (τ r) = sec (P r) := hreturn
      _ = sec r := congrArg sec hfix
      _ = z 0 := hinitial.symm
  let Γ := periodicExtension z (τ r)
  have hΓ : IsSolution V Γ := by
    exact periodicExtension_isSolution hT hz hreturn'
  have hΓperiod : Function.Periodic Γ (τ r) := by
    exact periodicExtension_periodic z hT
  have hΓsegment : ∀ t ∈ Icc 0 (τ r), Γ t = flow (t, sec r) := by
    intro t ht
    exact periodicExtension_eq_of_mem_Icc z hT hreturn' ht
  rcases hnonconstant with ⟨s, t, hs, ht, hst⟩
  have hΓnonconstant : Γ s ≠ Γ t := by
    intro heq
    apply hst
    calc
      flow (s, sec r) = Γ s := (hΓsegment s hs).symm
      _ = Γ t := heq
      _ = flow (t, sec r) := hΓsegment t ht
  exact ⟨Γ, τ r, hΓ, hT, hΓperiod, ⟨s, t, hΓnonconstant⟩, rfl⟩

/-- A fixed point of the section return map is equivalent to periodicity of the chosen trajectory
with the chosen return time. -/
theorem poincare_fixedPoint_iff_periodic
    {V : PolynomialVectorField} (hV : ContDiff ℝ 1 V.toFun)
    (flow : ℝ × Plane → Plane) (sec : ℝ → Plane) (P τ : ℝ → ℝ) (r : ℝ)
    (hsolution : IsSolution V (fun t => flow (t, sec r)))
    (hinitial : flow (0, sec r) = sec r)
    (hreturn : flow (τ r, sec r) = sec (P r))
    (hinjective : Function.Injective sec) :
    P r = r ↔ Function.Periodic (fun t => flow (t, sec r)) (τ r) := by
  constructor
  · intro hfix
    have hreturn' : flow (0 + τ r, sec r) = flow (0, sec r) := by
      rw [zero_add, hreturn, hfix, hinitial]
    exact hsolution.periodic_of_return hV hreturn'
  · intro hperiodic
    have hreturn' : flow (τ r, sec r) = sec r := by
      have h := hperiodic 0
      simpa [zero_add, hinitial] using h
    exact (poincare_fixedPoint_iff_return flow sec P τ r hinjective hreturn).2 hreturn'

/-- A fixed point of the return map gives a nonconstant periodic orbit of the planar polynomial
field whenever the selected trajectory is nonconstant and its return time is positive. -/
theorem IsSolution.periodicOrbit_of_poincare_fixedPoint
    {V : PolynomialVectorField} (hV : ContDiff ℝ 1 V.toFun)
    (flow : ℝ × Plane → Plane) (sec : ℝ → Plane) (P τ : ℝ → ℝ) (r : ℝ)
    (hsolution : IsSolution V (fun t => flow (t, sec r)))
    (hinitial : flow (0, sec r) = sec r)
    (hreturn : flow (τ r, sec r) = sec (P r))
    (hfix : P r = r) (hT : 0 < τ r)
    (hnonconstant : ∃ s t : ℝ, flow (s, sec r) ≠ flow (t, sec r)) :
    IsPeriodicOrbit V (Set.range fun t => flow (t, sec r)) := by
  have hreturn' : flow (0 + τ r, sec r) = flow (0, sec r) := by
    rw [zero_add, hreturn, hfix, hinitial]
  exact hsolution.periodicOrbit_of_return hV hT hreturn' hnonconstant

end Hilbert16.Flows
