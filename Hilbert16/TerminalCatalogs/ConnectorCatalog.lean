import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ConnectorCatalog
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.EndpointFlow.EndpointFlowGerm
import Hilbert16.Flows.Basic
import Hilbert16.Flows.ODEDependence
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ClockIntervals
import Hilbert16.TerminalModels.ConnectorContinuity
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorLetters
import Hilbert16.TerminalModels.ConnectorNormalization
import Hilbert16.TerminalModels.ConnectorPresentations
import Hilbert16.TerminalModels.EndpointFlows
import Hilbert16.TerminalModels.FieldCoordinates
import Hilbert16.TerminalModels.ScalarDependence
/-! # Finite ordinary catalogs for short polynomial graph connectors

A fixed degree determines one ordinary kernel for the normalized connector
field near the coefficient point where the denominator is 1 and the numerator
is 0. The four choices of physical clock and sign are the catalog.
Source: 11-counting.tex:270–298; 10-terminal.tex:764–844.
-/

noncomputable section

namespace Hilbert16.TerminalCatalogs

open Hilbert16.Blueprint Hilbert16.TerminalModels Set Filter Metric
open scoped Topology

/-- Analytic dependence supplies a scalar family with the initial state kept
as its own final independent coordinate. The dependence theorem is the proved
transfer, not an admitted package. -/
theorem proved_scalar_flow (a : ℕ)
    (D : Set (Space a × ℝ × Space 1)) (hD : IsOpen D)
    (f : Space a × ℝ × Space 1 → Space 1) (hf : AnalyticOnNhd ℝ f D)
    (p₀ : Space a) (z : ℝ → ℝ)
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, (p₀, t, fun _ : Fin 1 => z t) ∈ D)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt z (f (p₀, t, fun _ : Fin 1 => z t) 0) t) :
    ∃ F : AnalyticScalarFlow (a + 1),
      Fin.snoc p₀ (z 0) ∈ F.domain ∧
      F.input = (fun x => x (Fin.last a)) ∧
      F.stateDomain = scalarState a ⁻¹' D ∧
      F.field = (fun x => f (scalarState a x) 0) := by
  have hpath : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun (s : ℝ) (_ : Fin 1) => z s)
        (f (p₀, t, fun _ : Fin 1 => z t)) t := by
    intro t ht
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    exact hz t ht
  obtain ⟨U, Φ, hU, hbase, hΦ, hinitial, hode⟩ :=
    Packages.analytic_ode_dependence_proof a 1 D hD f hf p₀
      (fun t _ => z t) hroom hpath
  have hone (y : Space 1) : (fun _ : Fin 1 => y 0) = y := by
    funext j
    fin_cases j
    rfl
  let F : AnalyticScalarFlow (a + 1) := {
    domain := scalarInput a ⁻¹' U
    domain_open := hU.preimage (continuous_iff_continuousAt.mpr
      (fun x => (scalarInput_analytic x).continuousAt))
    stateDomain := scalarState a ⁻¹' D
    stateDomain_open := hD.preimage (continuous_iff_continuousAt.mpr
      (fun x => (scalarState_analytic x).continuousAt))
    field := fun x => f (scalarState a x) 0
    field_analytic := by
      intro x hx
      exact analyticAt_pi_iff.mp ((hf _ hx).comp (scalarState_analytic x)) 0
    input := fun x => x (Fin.last a)
    input_analytic :=
      (ContinuousLinearMap.proj (Fin.last a) : Space (a + 1) →L[ℝ] ℝ).analyticOnNhd _
    solution := fun x t => Φ (scalarInput a x, t) 0
    initial := by
      intro x hx
      exact congrFun (hinitial _ _ hx) 0
    room := by
      intro x hx t ht
      change (Fin.init x, t, fun _ : Fin 1 => Φ (scalarInput a x, t) 0) ∈ D
      rw [hone]
      exact (hode _ _ hx t ht).1
    derivative := by
      intro x hx t ht
      have h := hasDerivAt_pi.mp (hode _ _ hx t ht).2 0
      simpa only [scalarInput, scalarState, hone] using h
    endpoint_analytic := by
      intro x hx
      have hmap : AnalyticAt ℝ (fun y => (scalarInput a y, (1 : ℝ))) x :=
        (scalarInput_analytic x).prod analyticAt_const
      have hcomp : AnalyticAt ℝ (fun y : Space (a + 1) => Φ (scalarInput a y, 1)) x :=
        AnalyticAt.comp (g := Φ) (f := fun y : Space (a + 1) => (scalarInput a y, (1 : ℝ)))
          (hΦ (scalarInput a x, 1) ⟨hx, by norm_num⟩) hmap
      exact analyticAt_pi_iff.mp hcomp 0 }
  refine ⟨F, ?_, rfl, rfl, rfl⟩
  change scalarInput a (Fin.snoc p₀ (z 0)) ∈ U
  simpa [scalarInput] using hbase

/-- A fixed degree fixes a single independent ordinary kernel near the zero
numerator and constant-one denominator. -/
theorem proved_connector_kernel (d : ℕ) : Nonempty (PolynomialConnectorKernel d) := by
  let a := connectorDimension d
  let D := {x : Space a × ℝ × Space 1 | connectorDenominator d x ≠ 0}
  have hD : IsOpen D := (isOpen_ne : IsOpen {y : ℝ | y ≠ 0}).preimage
    (continuous_iff_continuousAt.mpr fun x => (connectorDenominator_analytic d x).continuousAt)
  have hf : AnalyticOnNhd ℝ (connectorField d) D := by
    intro x hx
    exact AnalyticAt.pi fun _ =>
      (connectorNumerator_analytic d x).div (connectorDenominator_analytic d x) hx
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1,
      ((0 : Space a), t, fun _ : Fin 1 => (0 : ℝ)) ∈ D := by
    intro t ht
    simp [D, connectorDenominator, connectorPolynomial]
  have hz : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun _ : ℝ => (0 : ℝ))
        (connectorField d ((0 : Space a), t, fun _ : Fin 1 => (0 : ℝ)) 0) t := by
    intro t ht
    simpa [connectorField, connectorNumerator, connectorPolynomial] using
      (hasDerivAt_const t (0 : ℝ))
  obtain ⟨F, hcenter, hinput, hstate, hfield⟩ :=
    proved_scalar_flow a D hD (connectorField d) hf 0 (fun _ => 0) hroom hz
  have hzero : Fin.snoc (0 : Space a) (0 : ℝ) = (0 : Space (a + 1)) := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  rw [hzero] at hcenter
  obtain ⟨r, hr, hinside⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (F.domain_open.mem_nhds hcenter)
  let role : Fin (a + 1) → ArgumentRole :=
    fun j => if j = Fin.last a then .inputState else .fieldParameter
  have hhalf : 0 < r / 2 := half_pos hr
  have hhalfinside : closedBall (0 : Space (a + 1)) (r / 2) ⊆ F.domain :=
    (closedBall_subset_closedBall (by linarith only [hr])).trans hinside
  let K := F.kernelOnBall role 0 (r / 2) hhalf hhalfinside
  exact ⟨{
    radius := r / 2
    radius_positive := hhalf
    kernel := K
    domain := rfl
    input := hinput
    stateDomain := hstate
    field := hfield
    ordinary := F.ordinaryExtension role 0 (r / 2) hhalf hhalfinside
    operation := {
      center := 0
      radius := r / 2
      radius_positive := hhalf
      value := fun p => F.solution p 1
      analytic := by
        rw [show 2 * (r / 2) = r by ring]
        exact F.endpoint_analytic.mono (ball_subset_closedBall.trans hinside) }
    operation_center := rfl
    operation_radius := rfl
    operation_identity := fun _ => rfl }⟩

def connectorSign (positive : Bool) : ℝ := if positive then 1 else -1

theorem connectorSign_sq (positive : Bool) : connectorSign positive ^ 2 = 1 := by
  cases positive <;> norm_num [connectorSign]

theorem signed_velocity_region_open (V : PolynomialVectorField) (horizontal : Bool) (sign : ℝ) :
    IsOpen {z | 0 < sign * physicalClock horizontal (V.toFun z)} := by
  have hc : Continuous (fun z => sign * physicalClock horizontal (V.toFun z)) :=
    continuous_const.mul ((continuous_iff_continuousAt.mpr fun z =>
      (physicalClock_analytic horizontal z).continuousAt).comp
        (Hilbert16.Flows.PolynomialVectorField.contDiff V).continuous)
  exact isOpen_lt continuous_const hc

theorem connector_subarc {d : ℕ} (K : PolynomialConnectorKernel d)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane)
    (hcurve : IsSolution V curve) (start finish : ℝ) (horder : start < finish)
    (horizontal : Bool) (sign : ℝ) (hsign : sign ^ 2 = 1)
    (hvelocity : ∀ t ∈ Icc start finish, 0 < sign * physicalClock horizontal (V.toFun (curve t)))
    (hbase : Fin.append (fieldCoefficientParameter d V) (endpointPair (curve start) (curve finish)) ∈
      connectorBase d K horizontal sign) :
    Nonempty (TerminalSubarc (connectorLetter d K horizontal sign) V curve start finish) := by
  have htrans : physicalClock horizontal (V.toFun (curve finish)) ≠ 0 :=
    (mul_ne_zero_iff.mp (hvelocity finish ⟨horder.le, le_rfl⟩).ne').2
  obtain ⟨G, hG, hduration, hfollows, hstay⟩ :=
    Packages.endpoint_flow_germ_proof V curve hcurve start finish horder
      {z | 0 < sign * physicalClock horizontal (V.toFun z)}
      (signed_velocity_region_open V horizontal sign) hvelocity horizontal htrans
  obtain ⟨tied⟩ := connector_tied_endpoint K V hV horizontal sign hsign G hG hbase hstay
  exact ⟨{ flow := G, duration := hduration, follows := hfollows, tied := tied }⟩

/-- A nonzero component and its sign choose one of four fixed ordinary
letters. Every sufficiently short ordered subarc through the event is
represented by that letter. -/
theorem exists_short_connector_letter {d : ℕ} (K : PolynomialConnectorKernel d)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane)
    (hcurve : IsSolution V curve) (t : ℝ) (hv : V.toFun (curve t) ≠ 0) :
    ∃ horizontal positive : Bool, ∃ δ : ℝ, 0 < δ ∧ ∀ start finish,
      t - δ < start → start < finish → finish < t + δ →
      Nonempty (TerminalSubarc (connectorLetter d K horizontal (connectorSign positive))
        V curve start finish) := by
  obtain ⟨horizontal, hclock⟩ : ∃ horizontal : Bool,
      physicalClock horizontal (V.toFun (curve t)) ≠ 0 := by
    by_cases h : (V.toFun (curve t)).1 = 0
    · refine ⟨false, ?_⟩
      intro hsecond
      exact hv (Prod.ext h hsecond)
    · exact ⟨true, h⟩
  obtain ⟨positive, hpositive⟩ : ∃ positive : Bool,
      0 < connectorSign positive * physicalClock horizontal (V.toFun (curve t)) := by
    rcases lt_or_gt_of_ne hclock with hnegative | hpositive
    · exact ⟨false, by simpa [connectorSign] using neg_pos.mpr hnegative⟩
    · exact ⟨true, by simpa [connectorSign] using hpositive⟩
  let sign := connectorSign positive
  obtain ⟨δA, hδA, hargs⟩ := exists_connector_argument_room K V hV curve hcurve t horizontal sign hclock
  have hcurvecont : Continuous curve := continuous_iff_continuousAt.mpr
    (fun s => (hcurve s).continuousAt)
  have hspeed : Continuous (fun s => sign * physicalClock horizontal (V.toFun (curve s))) := by
    exact continuous_const.mul ((continuous_iff_continuousAt.mpr fun z =>
      (physicalClock_analytic horizontal z).continuousAt).comp
        ((Hilbert16.Flows.PolynomialVectorField.contDiff V).continuous.comp hcurvecont))
  obtain ⟨δB, hδB, hspeedroom⟩ := Metric.mem_nhds_iff.mp
    (hspeed.continuousAt (Ioi_mem_nhds hpositive))
  let δ := min δA δB
  have hδ : 0 < δ := lt_min hδA hδB
  refine ⟨horizontal, positive, δ, hδ, ?_⟩
  intro start finish hs horder hf
  have hvel (s : ℝ) (hs' : s ∈ Icc start finish) :
      0 < sign * physicalClock horizontal (V.toFun (curve s)) := by
    apply hspeedroom
    rw [mem_ball, Real.dist_eq, abs_lt]
    have hδB' : δ ≤ δB := min_le_right δA δB
    constructor <;> linarith only [hs, hf, hs'.1, hs'.2, hδB']
  have hinterval := signed_clock_interval horder
    (fun s hs' => physicalClock_derivative horizontal (hcurve s)) hvel
  apply connector_subarc K V hV curve hcurve start finish horder horizontal sign (connectorSign_sq positive) hvel
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [connectorDelta, connectorLeftClock, leftEndpoint, rightEndpoint, endpointPair] using hinterval.1
  · have hnonzero : physicalClock horizontal (V.toFun (curve start)) ≠ 0 :=
      (mul_ne_zero_iff.mp (hvel start ⟨le_rfl, horder.le⟩).ne').2
    simpa [connectorVelocity, connectorLeftClock, connectorLeftState, leftEndpoint, endpointPair,
      clockCoefficientArray_physical d V hV] using hnonzero
  · have hδA' : δ ≤ δA := min_le_left δA δB
    apply hargs start finish <;> linarith only [hs, horder, hf, hδA']

end Hilbert16.TerminalCatalogs

namespace Hilbert16.Blueprint.Packages

open Hilbert16.TerminalCatalogs Hilbert16.TerminalModels

theorem polynomial_connector_catalog_proof (d : ℕ) : Nonempty (ConnectorCatalog d) := by
  obtain ⟨K⟩ := proved_connector_kernel d
  let choice := Bool × Bool
  let letters : Fin (Fintype.card choice) → TerminalLetter := fun j =>
    let c := (Fintype.equivFin choice).symm j
    connectorLetter d K c.1 (connectorSign c.2)
  refine ⟨{
    count := Fintype.card choice
    letter := letters
    ordinary := fun _ => ⟨K.ordinary⟩
    complete := ?_ }⟩
  intro V hV curve hcurve t hv
  obtain ⟨horizontal, positive, δ, hδ, hcomplete⟩ :=
    exists_short_connector_letter K V hV curve hcurve t hv
  refine ⟨δ, hδ, ?_⟩
  intro start finish hs horder hf
  refine ⟨Fintype.equivFin choice (horizontal, positive), ?_⟩
  simpa [letters] using hcomplete start finish hs horder hf

#print axioms polynomial_connector_catalog_proof

end Hilbert16.Blueprint.Packages
