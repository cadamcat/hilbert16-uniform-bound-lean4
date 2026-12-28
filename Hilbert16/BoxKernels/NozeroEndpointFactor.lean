import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalModels.AnalyticStateDifference
import Hilbert16.TerminalModels.ConstantStateFlows
import Hilbert16.TerminalModels.EndpointFirstIntegral
/-!
# Chart-state factor at a transverse flow hit

The chart state of a proposed right endpoint and the chart state of the
flow hit differ by a nonzero analytic multiple of the transverse physical
mismatch. The identity holds on an open neighborhood of independently
proposed endpoints.
Source: 10-terminal.tex:764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Set Filter
open scoped Topology

/-- The chart-state difference between a proposed right endpoint and the
flow hit is a nonzero analytic multiple of the transverse mismatch.
Source: 10-terminal.tex:764–844. -/
theorem endpoint_hit_state_factor {V : PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) (f : Space 2 → ℝ)
    (hf : AnalyticAt ℝ f (planeCoordinates (rightEndpoint e)))
    (hactual : G.flow e (G.time e) = rightEndpoint e)
    (hregular : fderiv ℝ f (planeCoordinates (rightEndpoint e))
      (planeCoordinates (physicalStateDirection G.horizontalClock)) ≠ 0) :
    ∃ room : Set (Space 4), IsOpen room ∧ e ∈ room ∧ room ⊆ G.room ∧
      ∃ factor : Space 4 → ℝ, AnalyticOnNhd ℝ factor room ∧
        (∀ x ∈ room, factor x ≠ 0) ∧ ∀ x ∈ room,
          f (planeCoordinates (rightEndpoint x)) -
            f (planeCoordinates (G.flow x (G.time x))) =
              factor x * G.mismatch x := by
  let c := planeCoordinates (rightEndpoint e)
  let v := planeCoordinates (physicalStateDirection G.horizontalClock)
  obtain ⟨u, hu, hid, hu0⟩ := analytic_state_difference f c v hf
  let Z : Space 4 → Space 3 := fun x =>
    Fin.snoc (planeCoordinates (G.flow x (G.time x)) - c) (G.mismatch x)
  have hZ : AnalyticOnNhd ℝ Z G.room := by
    intro x hx
    have hb : AnalyticAt ℝ (fun x => planeCoordinates (G.flow x (G.time x)) - c) x :=
      ((planeCoordinates_analytic _).comp (G.endpoint_analytic x hx)).sub analyticAt_const
    apply AnalyticAt.pi
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Z, Fin.snoc_last] using endpoint_mismatch_analytic G x hx
    · simpa only [Z, Fin.snoc_castSucc] using analyticAt_pi_iff.mp hb i
  have hmismatch : G.mismatch e = 0 := by
    simp [EndpointFlowGerm.mismatch, hactual]
  have hZ0 : Z e = 0 := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change Fin.snoc (α := fun _ : Fin 3 => ℝ) (planeCoordinates (G.flow e (G.time e)) - c)
        (G.mismatch e) (Fin.last 2) = 0
      rw [Fin.snoc_last, hmismatch]
    · simp [Z, hactual, c]
  have hlimit : Tendsto Z (𝓝 e) (𝓝 0) := by
    simpa only [hZ0] using (hZ e G.contains).continuousAt.tendsto
  have hunit : u 0 ≠ 0 := by rwa [hu0]
  have hne : ∀ᶠ z in 𝓝 (0 : Space 3), u z ≠ 0 :=
    hu.continuousAt (eventually_ne_nhds hunit)
  have hGnear : ∀ᶠ x in 𝓝 e, x ∈ G.room := G.room_open.mem_nhds G.contains
  have hnear := hGnear.and
    (hlimit.eventually (hid.and (hu.eventually_analyticAt.and hne)))
  obtain ⟨room, hroom, hopen, he⟩ := eventually_nhds_iff.mp hnear
  refine ⟨room, hopen, he, fun x hx => (hroom x hx).1,
    fun x => u (Z x), ?_, ?_, ?_⟩
  · intro x hx
    exact AnalyticAt.comp (g := u) (f := Z)
      (hroom x hx).2.2.1 (hZ x (hroom x hx).1)
  · exact fun x hx => (hroom x hx).2.2.2
  · intro x hx
    have hG := (hroom x hx).1
    have hbase : c + stateDifferenceBase 2 (Z x) =
        planeCoordinates (G.flow x (G.time x)) := by
      ext i
      simp [stateDifferenceBase, Z]
    have hright : c + stateDifferenceBase 2 (Z x) + (Z x) (Fin.last 2) • v =
        planeCoordinates (rightEndpoint x) := by
      rw [hbase]
      change planeCoordinates (G.flow x (G.time x)) + G.mismatch x • v = _
      exact (same_clock_state_decomposition G.horizontalClock _ _ (G.hitting x hG)).symm
    have h := (hroom x hx).2.1
    rw [hright, hbase] at h
    simpa only [Z, Fin.snoc_last, mul_comm] using h

#print axioms endpoint_hit_state_factor

/-- A regular scalar chart has a coordinate with nonzero derivative in the
transverse physical direction. Source: 09-subdivision.tex:78–105;
10-terminal.tex:820–831. -/
theorem exists_chart_transverse_derivative
    {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ P.region) (horizontal : Bool) :
    fderiv ℝ (fun w : Plane =>
        (P.coordinate (Fin.append p (planeCoordinates w))).1) z
        (physicalStateDirection horizontal) ≠ 0 ∨
      fderiv ℝ (fun w : Plane =>
        (P.coordinate (Fin.append p (planeCoordinates w))).2) z
        (physicalStateDirection horizontal) ≠ 0 := by
  let H : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
  have hH : HasFDerivAt H (fderiv ℝ H z) z :=
    (P.coordinate_analytic p z hz).differentiableAt.hasFDerivAt
  have hfst : fderiv ℝ (fun w => (H w).1) z =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ H z) := hH.fst.fderiv
  have hsnd : fderiv ℝ (fun w => (H w).2) z =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ H z) := hH.snd.fderiv
  have hdir : physicalStateDirection horizontal ≠ 0 := by
    cases horizontal
    · intro h
      exact one_ne_zero (congrArg Prod.fst h)
    · intro h
      exact one_ne_zero (congrArg Prod.snd h)
  have hne : fderiv ℝ H z (physicalStateDirection horizontal) ≠ 0 := by
    intro hzero
    apply hdir
    apply (P.chart_regular p z hz).injective
    simpa [map_zero] using hzero
  rcases eq_or_ne (fderiv ℝ H z (physicalStateDirection horizontal)).1 0 with h1 | h1
  · rcases eq_or_ne (fderiv ℝ H z (physicalStateDirection horizontal)).2 0 with h2 | h2
    · exact (hne (Prod.ext h1 h2)).elim
    · right
      rw [hsnd, ContinuousLinearMap.comp_apply]
      simpa [LinearMap.snd_apply] using h2
  · left
    rw [hfst, ContinuousLinearMap.comp_apply]
    simpa [LinearMap.fst_apply] using h1

#print axioms exists_chart_transverse_derivative

end Hilbert16.BoxKernels
