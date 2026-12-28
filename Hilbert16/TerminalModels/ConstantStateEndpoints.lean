import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ConstantStateFlows
import Hilbert16.TerminalModels.EndpointFirstIntegral
import Hilbert16.TerminalModels.EndpointFlows
/-! # Actual constant-state passage identities in physical endpoint coordinates -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter
open scoped Topology

def coordinatesPlane : Space 2 →L[ℝ] Plane :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)

@[simp] theorem coordinatesPlane_planeCoordinates (z : Plane) :
    coordinatesPlane (planeCoordinates z) = z := by
  ext <;> rfl

@[simp] theorem planeCoordinates_coordinatesPlane (z : Space 2) :
    planeCoordinates (coordinatesPlane z) = z := by
  ext j
  fin_cases j <;> rfl

/-- The original field never vanishes on a scalar chart with a nonzero
physical clock velocity. -/
theorem scalar_piece_nonsingular {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ P.region) :
    (A.field p).toFun z ≠ 0 := by
  intro hzero
  have h := P.clock_velocity p z hz
  rw [hzero, map_zero] at h
  exact P.clock_nonzero _ hz h

/-- An actual constant-state passage has its own physical flow germ and a
regular first-integral endpoint difference on a whole neighborhood. The
duration and trajectory are those of the supplied physical subarc.
Source: 09-subdivision.tex:749–757; 10-terminal.tex:9–35,138–140. -/
theorem constant_scalar_endpoint_identity {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A)
    (hzero : ∀ x ∈ P.region,
      P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (subarc : ScalarSubarc P V curve start finish) :
    ∃ G : EndpointFlowGerm V (endpointPair (curve start) (curve finish)),
      G.time (endpointPair (curve start) (curve finish)) = finish - start ∧
      (∀ t ∈ Icc (0 : ℝ) (finish - start),
        G.flow (endpointPair (curve start) (curve finish)) t = curve (start + t)) ∧
      ∃ room : Set (Space 4), IsOpen room ∧
        endpointPair (curve start) (curve finish) ∈ room ∧ room ⊆ G.room ∧
        ∃ factor : Space 4 → ℝ, AnalyticOnNhd ℝ factor room ∧
          (∀ x ∈ room, factor x ≠ 0) ∧ ∀ x ∈ room,
            (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (rightEndpoint x)))).2 -
              (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (leftEndpoint x)))).2 =
                factor x * G.mismatch x := by
  let p := A.parameter V
  have hrecovery : A.field p = V := A.recovery V subarc.degree
  have hfinish : Fin.append p (planeCoordinates (curve finish)) ∈ P.region :=
    subarc.admissible finish ⟨subarc.ordered.le, le_rfl⟩
  have hnonsingular : V.toFun (curve finish) ≠ 0 := by
    rw [← hrecovery]
    exact scalar_piece_nonsingular P p (curve finish) hfinish
  have hchoose : ∃ horizontal : Bool, physicalClock horizontal (V.toFun (curve finish)) ≠ 0 := by
    by_cases hx : (V.toFun (curve finish)).1 = 0
    · refine ⟨false, ?_⟩
      change (V.toFun (curve finish)).2 ≠ 0
      intro hy
      exact hnonsingular (Prod.ext hx hy)
    · exact ⟨true, hx⟩
  obtain ⟨horizontal, hclock⟩ := hchoose
  obtain ⟨G, ⟨hduration, hfollows⟩, hretained, hhorizontal⟩ :=
    exists_endpoint_flow_germ_in_region V curve subarc.solution start finish subarc.ordered
      {z | Fin.append p (planeCoordinates z) ∈ P.region} (P.region_fiber_open p)
      subarc.admissible horizontal hclock
  let e := endpointPair (curve start) (curve finish)
  have hrightEndpoint : rightEndpoint e = curve finish := by
    simp [e, rightEndpoint, endpointPair]
  let f : Space 2 → ℝ := fun y => (P.coordinate (Fin.append p y)).2
  let φ : Plane → ℝ := fun z => (P.coordinate (Fin.append p (planeCoordinates z))).2
  have hφ : AnalyticAt ℝ φ (curve finish) :=
    analyticAt_snd.comp (P.coordinate_analytic p (curve finish) hfinish)
  have hf : AnalyticAt ℝ f (planeCoordinates (rightEndpoint e)) := by
    have hφ' : AnalyticAt ℝ φ (coordinatesPlane (planeCoordinates (rightEndpoint e))) := by
      simpa only [coordinatesPlane_planeCoordinates, hrightEndpoint] using hφ
    simpa only [Function.comp_def, φ, f, planeCoordinates_coordinatesPlane] using
      AnalyticAt.comp (g := φ) (f := coordinatesPlane) hφ'
        (coordinatesPlane.analyticAt (planeCoordinates (rightEndpoint e)))
  have hactual : G.flow e (G.time e) = rightEndpoint e := by
    rw [hduration]
    have h := hfollows (finish - start) ⟨(sub_pos.mpr subarc.ordered).le, le_rfl⟩
    simpa [e, rightEndpoint, endpointPair] using h
  have hconserved : ∀ x ∈ G.room,
      f (planeCoordinates (G.flow x (G.time x))) = f (planeCoordinates (leftEndpoint x)) := by
    intro x hx
    have hsolution : ∀ t ∈ Icc (0 : ℝ) (G.time x),
        HasDerivAt (G.flow x) ((A.field p).toFun (G.flow x t)) t := by
      rw [hrecovery]
      exact G.solution x hx
    have h := constant_scalar_conserved P hzero p (G.flow x) 0 (G.time x)
      hsolution (hretained x hx) (G.time x) ⟨(G.time_positive x hx).le, le_rfl⟩
    simpa only [G.initial x hx, f] using h
  have hregular : fderiv ℝ f (planeCoordinates (rightEndpoint e))
      (planeCoordinates (physicalStateDirection G.horizontalClock)) ≠ 0 := by
    have hderiv : HasFDerivAt f
        ((fderiv ℝ φ (curve finish)).comp coordinatesPlane)
        (planeCoordinates (rightEndpoint e)) := by
      have hdφ : HasFDerivAt φ (fderiv ℝ φ (curve finish))
          (coordinatesPlane (planeCoordinates (rightEndpoint e))) := by
        simpa only [coordinatesPlane_planeCoordinates, hrightEndpoint] using!
          hφ.differentiableAt.hasFDerivAt
      simpa only [Function.comp_def, φ, f, planeCoordinates_coordinatesPlane] using!
        hdφ.comp (planeCoordinates (rightEndpoint e)) coordinatesPlane.hasFDerivAt
    rw [hderiv.fderiv, ContinuousLinearMap.comp_apply, coordinatesPlane_planeCoordinates]
    apply constant_scalar_transverse_derivative P hzero p (curve finish) hfinish
    simpa only [hrecovery, hhorizontal] using hclock
  obtain ⟨room, hopen, he, hroom, factor, hfactor, hnonzero, hidentity⟩ :=
    endpoint_first_integral_factor G f hf hactual hconserved hregular
  exact ⟨G, hduration, hfollows, room, hopen, he, hroom, factor,
    hfactor, hnonzero, hidentity⟩

#print axioms scalar_piece_nonsingular
#print axioms constant_scalar_endpoint_identity

end Hilbert16.TerminalModels
