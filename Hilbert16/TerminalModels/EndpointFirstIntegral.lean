import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalModels.AnalyticStateDifference
import Hilbert16.TerminalModels.ConstantStateFlows
import Hilbert16.TerminalModels.EndpointFlows
/-! # First-integral identities at independently proposed physical endpoints -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter
open scoped Topology

theorem planeCoordinates_analytic (z : Plane) : AnalyticAt ℝ planeCoordinates z := by
  apply AnalyticAt.pi
  intro j
  fin_cases j
  · exact analyticAt_fst
  · exact analyticAt_snd

theorem same_clock_state_decomposition (horizontal : Bool) (p q : Plane)
    (hclock : physicalClock horizontal p = physicalClock horizontal q) :
    planeCoordinates q = planeCoordinates p +
      (physicalClock (!horizontal) q - physicalClock (!horizontal) p) •
        planeCoordinates (physicalStateDirection horizontal) := by
  cases horizontal <;> ext j <;> fin_cases j <;>
    simp_all [physicalClock, physicalStateDirection, planeCoordinates]

theorem endpoint_mismatch_analytic {V : PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) : AnalyticOnNhd ℝ G.mismatch G.room := by
  intro x hx
  exact ((physicalClock_analytic (!G.horizontalClock) _).comp (rightEndpoint_analytic x)).sub
    ((physicalClock_analytic (!G.horizontalClock) _).comp (G.endpoint_analytic x hx))

/-- Conservation of a regular first integral identifies its endpoint
difference with a nonzero analytic multiple of the actual physical mismatch.
The identity holds throughout an open neighborhood of independently proposed
endpoints, before any matching equation is imposed.
Source: 10-terminal.tex:9–35,138–140; 11-counting.tex:447–473. -/
theorem endpoint_first_integral_factor {V : PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) (f : Space 2 → ℝ)
    (hf : AnalyticAt ℝ f (planeCoordinates (rightEndpoint e)))
    (hactual : G.flow e (G.time e) = rightEndpoint e)
    (hconserved : ∀ x ∈ G.room,
      f (planeCoordinates (G.flow x (G.time x))) = f (planeCoordinates (leftEndpoint x)))
    (hregular : fderiv ℝ f (planeCoordinates (rightEndpoint e))
      (planeCoordinates (physicalStateDirection G.horizontalClock)) ≠ 0) :
    ∃ room : Set (Space 4), IsOpen room ∧ e ∈ room ∧ room ⊆ G.room ∧
      ∃ factor : Space 4 → ℝ, AnalyticOnNhd ℝ factor room ∧
        (∀ x ∈ room, factor x ≠ 0) ∧ ∀ x ∈ room,
          f (planeCoordinates (rightEndpoint x)) - f (planeCoordinates (leftEndpoint x)) =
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
    rw [hright, hbase, hconserved x hG] at h
    simpa only [Z, Fin.snoc_last, mul_comm] using h

#print axioms endpoint_first_integral_factor

end Hilbert16.TerminalModels
