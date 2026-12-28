import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Challenge
import Hilbert16.Flows.AnalyticReturn
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.ParameterFlow
import Hilbert16.Rotation.ParameterImplicit
import Hilbert16.Rotation.PolynomialVariation
import Hilbert16.Rotation.Section
/-!
# Analytic rotation return charts

The compact-trajectory family and the analytic implicit-function theorem construct a return
time and return coordinate jointly analytic in the section coordinate and rotation parameter.
-/

noncomputable section

namespace Hilbert16.Rotation

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A return chart for the rotated family near one nonconstant periodic trajectory. -/
structure AnalyticRotationReturn (V : PolynomialVectorField) (z : ℝ → Plane) (T : ℝ) where
  domain : Set (ℝ × Plane)
  domain_open : IsOpen domain
  domain_base : (0, z 0) ∈ domain
  flow : (ℝ × Plane) × ℝ → Plane
  flow_analytic : AnalyticOnNhd ℝ flow (domain ×ˢ Icc (0 : ℝ) (2 * T))
  flow_initial : ∀ μ x, (μ, x) ∈ domain → flow ((μ, x), 0) = x
  flow_ode : ∀ μ x, (μ, x) ∈ domain → ∀ t ∈ Icc (0 : ℝ) (2 * T),
    HasDerivAt (fun s => flow ((μ, x), s)) ((rotate V μ).toFun (flow ((μ, x), t))) t
  flow_base : ∀ t ∈ Icc (0 : ℝ) (2 * T), flow ((0, z 0), t) = z t
  transversal : LinearTransversal (V.toFun (z 0))
  returnTime : ℝ × ℝ → ℝ
  returnCoordinate : ℝ × ℝ → ℝ
  returnTime_analytic : AnalyticAt ℝ returnTime (0, 0)
  returnTime_base : returnTime (0, 0) = T
  returnCoordinate_analytic : AnalyticAt ℝ returnCoordinate (0, 0)
  returnCoordinate_base : returnCoordinate (0, 0) = 0
  returnTime_window : ∀ᶠ q in 𝓝 (0, 0), returnTime q ∈ Ioo (0 : ℝ) (2 * T)
  initial_mem : ∀ᶠ q in 𝓝 (0, 0), (q.2, transversal.parametrize (z 0) q.1) ∈ domain
  return_state : ∀ᶠ q in 𝓝 (0, 0),
    flow ((q.2, transversal.parametrize (z 0) q.1), returnTime q) =
      transversal.parametrize (z 0) (returnCoordinate q)

/-- A nonconstant positive-period solution has an analytic return chart for constant rotations. -/
theorem exists_analytic_rotation_return {V : PolynomialVectorField} {z : ℝ → Plane} {T : ℝ}
    (hz : IsSolution V z) (hT : 0 < T) (hperiodic : Function.Periodic z T)
    (hnonconstant : ∃ s t : ℝ, z s ≠ z t) : Nonempty (AnalyticRotationReturn V z T) := by
  obtain ⟨S⟩ := exists_linear_transversal (solution_field_ne_zero hz hnonconstant 0)
  obtain ⟨U, Φ, hU, hbase, hΦ, hinitial, hode, hΦbase⟩ :=
    exists_analytic_rotation_flow V hz (L := 2 * T) (by positivity)
  have hTmem : T ∈ Icc (0 : ℝ) (2 * T) := ⟨hT.le, by linarith⟩
  have hreturn : Φ ((0, z 0), T) = z 0 := by
    rw [hΦbase T hTmem]
    simpa using hperiodic 0
  let input : (ℝ × ℝ) × ℝ → (ℝ × Plane) × ℝ := fun p =>
    ((p.1.2, S.parametrize (z 0) p.1.1), p.2)
  let equation : (ℝ × ℝ) × ℝ → ℝ := fun p => S.normal (Φ (input p) - z 0)
  have hinput : AnalyticAt ℝ input ((0, 0), T) := by
    have hsec : AnalyticAt ℝ
        (fun p : (ℝ × ℝ) × ℝ => S.parametrize (z 0) p.1.1) ((0, 0), T) :=
      AnalyticAt.comp (g := S.parametrize (z 0)) (f := fun p : (ℝ × ℝ) × ℝ => p.1.1)
        (x := ((0, 0), T)) (S.analyticAt_section (z 0) 0)
        (analyticAt_fst.comp analyticAt_fst)
    have hμ : AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℝ => p.1.2) ((0, 0), T) :=
      analyticAt_snd.comp analyticAt_fst
    exact (hμ.prod hsec).prod analyticAt_snd
  have hinput0 : input ((0, 0), T) = ((0, z 0), T) := by simp [input]
  have hfield : AnalyticAt ℝ (fun p => Φ (input p)) ((0, 0), T) := by
    apply AnalyticAt.comp (g := Φ) (f := input) (x := ((0, 0), T))
    · rw [hinput0]
      exact hΦ _ ⟨hbase, hTmem⟩
    · exact hinput
  have hequation : AnalyticAt ℝ equation ((0, 0), T) :=
    (S.normal.analyticAt _).comp (hfield.sub analyticAt_const)
  have hequation0 : equation ((0, 0), T) = 0 := by
    simp [equation, hinput0, hreturn]
  have hline : HasDerivAt (fun t => equation ((0, 0), t))
      (S.normal (V.toFun (z 0))) T := by
    have h := S.normal.hasFDerivAt.comp_hasDerivAt T
      ((hode 0 (z 0) hbase T hTmem).sub_const (z 0))
    simpa [equation, input, hreturn, rotate_toFun, Function.comp_def] using h
  let A : ℝ →L[ℝ] ℝ := (fderiv ℝ equation ((0, 0), T)) ∘L
    ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have hline' : HasDerivAt (fun t => equation ((0, 0), t)) (A 1) T :=
    hequation.differentiableAt.hasFDerivAt.comp_hasDerivAt T
      ((hasDerivAt_const T ((0, 0) : ℝ × ℝ)).prodMk (hasDerivAt_id T))
  have hA : A 1 ≠ 0 := by rw [hline'.unique hline]; exact S.transverse
  obtain ⟨τ, hτ, hτ0, hτroot⟩ := exists_analytic_parameter_root hequation
    (Hilbert16.Flows.ContinuousLinearMap.isInvertible_of_apply_one_ne_zero hA) hequation0
  have hsectionparam : AnalyticAt ℝ (fun q : ℝ × ℝ => S.parametrize (z 0) q.1) (0, 0) :=
    AnalyticAt.comp (g := S.parametrize (z 0)) (f := fun q : ℝ × ℝ => q.1)
      (x := (0, 0)) (S.analyticAt_section (z 0) 0) analyticAt_fst
  let returned : ℝ × ℝ → Plane := fun q => Φ ((q.2, S.parametrize (z 0) q.1), τ q)
  let P : ℝ × ℝ → ℝ := fun q => S.coordinate (returned q - z 0)
  have hreturned : AnalyticAt ℝ returned (0, 0) := by
    apply AnalyticAt.comp (g := Φ)
      (f := fun q => ((q.2, S.parametrize (z 0) q.1), τ q)) (x := (0, 0))
    · simpa [hτ0] using hΦ _ ⟨hbase, hTmem⟩
    · exact (analyticAt_snd.prod hsectionparam).prod hτ
  have hP : AnalyticAt ℝ P (0, 0) :=
    (S.coordinate.analyticAt _).comp (hreturned.sub analyticAt_const)
  have hwindow : ∀ᶠ q in 𝓝 (0, 0), τ q ∈ Ioo (0 : ℝ) (2 * T) :=
    hτ.continuousAt.eventually (Ioo_mem_nhds (by simpa [hτ0] using hT) (by rw [hτ0]; linarith))
  have hmem : ∀ᶠ q in 𝓝 (0, 0), (q.2, S.parametrize (z 0) q.1) ∈ U := by
    have hc : ContinuousAt (fun q : ℝ × ℝ => (q.2, S.parametrize (z 0) q.1)) (0, 0) :=
      (analyticAt_snd.prod hsectionparam).continuousAt
    exact hc.eventually_mem (hU.mem_nhds (by simpa using hbase))
  refine ⟨{
    domain := U
    domain_open := hU
    domain_base := hbase
    flow := Φ
    flow_analytic := hΦ
    flow_initial := hinitial
    flow_ode := hode
    flow_base := hΦbase
    transversal := S
    returnTime := τ
    returnCoordinate := P
    returnTime_analytic := hτ
    returnTime_base := hτ0
    returnCoordinate_analytic := hP
    returnCoordinate_base := by simp [P, returned, hτ0, hreturn]
    returnTime_window := hwindow
    initial_mem := hmem
    return_state := ?_ }⟩
  filter_upwards [hτroot] with q hq
  exact (S.section_coordinate (by simpa [returned, equation, input] using hq)).symm

end Hilbert16.Rotation
