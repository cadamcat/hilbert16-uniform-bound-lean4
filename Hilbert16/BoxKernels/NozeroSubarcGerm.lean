import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.EndpointGerm
import Hilbert16.BoxKernels.NozeroEndpointFactor
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ConstantStateEndpoints
import Hilbert16.TerminalModels.ConstantStateFlows
/-!
# Chart gap on a scalar subarc

A plane function with nonzero derivative in the transverse direction differs,
between a proposed right endpoint and the flow hit, by a nonvanishing
analytic multiple of the physical mismatch. Every scalar subarc admits a
flow germ for which one chart coordinate has this gap.
Source: 09-subdivision.tex:78–105; 10-terminal.tex:764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Set Filter
open scoped Topology

/-- A plane function with nonzero transverse derivative has
`φ(right) - φ(hit) = factor * mismatch` near the actual endpoint pair.
Source: 10-terminal.tex:764–844. -/
theorem plane_chart_hit_factor {V : PolynomialVectorField} {e : Space 4}
    (G : EndpointFlowGerm V e) (φ : Plane → ℝ) (z0 : Plane)
    (hφ : AnalyticAt ℝ φ z0) (hright : rightEndpoint e = z0)
    (hactual : G.flow e (G.time e) = rightEndpoint e)
    (horizontal : Bool) (hhorizontal : G.horizontalClock = horizontal)
    (htrans : fderiv ℝ φ z0 (physicalStateDirection horizontal) ≠ 0) :
    ∃ room : Set (Space 4), IsOpen room ∧ e ∈ room ∧ room ⊆ G.room ∧
      ∃ factor : Space 4 → ℝ, AnalyticOnNhd ℝ factor room ∧
        (∀ x ∈ room, factor x ≠ 0) ∧ ∀ x ∈ room,
          φ (rightEndpoint x) - φ (G.flow x (G.time x)) = factor x * G.mismatch x := by
  let f : Space 2 → ℝ := fun y => φ (coordinatesPlane y)
  have hf : AnalyticAt ℝ f (planeCoordinates (rightEndpoint e)) := by
    have hφ' : AnalyticAt ℝ φ (coordinatesPlane (planeCoordinates (rightEndpoint e))) := by
      simpa only [coordinatesPlane_planeCoordinates, hright] using hφ
    simpa only [Function.comp_def, f] using
      AnalyticAt.comp (g := φ) (f := coordinatesPlane) hφ'
        (coordinatesPlane.analyticAt (planeCoordinates (rightEndpoint e)))
  have hregular : fderiv ℝ f (planeCoordinates (rightEndpoint e))
      (planeCoordinates (physicalStateDirection G.horizontalClock)) ≠ 0 := by
    have hderiv : HasFDerivAt f ((fderiv ℝ φ z0).comp coordinatesPlane)
        (planeCoordinates (rightEndpoint e)) := by
      have hdφ : HasFDerivAt φ (fderiv ℝ φ z0)
          (coordinatesPlane (planeCoordinates (rightEndpoint e))) := by
        simpa only [coordinatesPlane_planeCoordinates, hright] using
          hφ.differentiableAt.hasFDerivAt
      simpa only [Function.comp_def, f] using
        hdφ.comp (planeCoordinates (rightEndpoint e)) coordinatesPlane.hasFDerivAt
    rw [hderiv.fderiv, ContinuousLinearMap.comp_apply, coordinatesPlane_planeCoordinates,
      hhorizontal]
    simpa [hright] using htrans
  obtain ⟨room, hopen, he, hroom, factor, hfactor, hnonzero, hidentity⟩ :=
    endpoint_hit_state_factor G f hf hactual hregular
  refine ⟨room, hopen, he, hroom, factor, hfactor, hnonzero, ?_⟩
  intro x hx
  simpa [f, coordinatesPlane_planeCoordinates] using hidentity x hx

def chartRead {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (p : Space a) (clock : Bool) (z : Plane) : ℝ :=
  if clock then (P.coordinate (Fin.append p (planeCoordinates z))).1
  else (P.coordinate (Fin.append p (planeCoordinates z))).2

/-- Every scalar subarc admits a flow germ whose chart-coordinate gap at the
hit is a nonvanishing multiple of the transverse mismatch.
Source: 09-subdivision.tex:78–105; 10-terminal.tex:764–844. -/
theorem exists_scalar_subarc_hit_factor
    {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (subarc : ScalarSubarc P V curve start finish) :
    ∃ G : EndpointFlowGerm V (endpointPair (curve start) (curve finish)),
      G.time (endpointPair (curve start) (curve finish)) = finish - start ∧
      (∀ t ∈ Icc (0 : ℝ) (finish - start),
        G.flow (endpointPair (curve start) (curve finish)) t = curve (start + t)) ∧
      ∃ clock : Bool, ∃ room : Set (Space 4), IsOpen room ∧
        endpointPair (curve start) (curve finish) ∈ room ∧ room ⊆ G.room ∧
        ∃ factor : Space 4 → ℝ, AnalyticOnNhd ℝ factor room ∧
          (∀ x ∈ room, factor x ≠ 0) ∧ ∀ x ∈ room,
            chartRead P (A.parameter V) clock (rightEndpoint x) -
              chartRead P (A.parameter V) clock (G.flow x (G.time x)) =
                factor x * G.mismatch x := by
  let p := A.parameter V
  let e := endpointPair (curve start) (curve finish)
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
  obtain ⟨G, ⟨hduration, hfollows⟩, -, hhorizontal, -⟩ :=
    Hilbert16.BoxKernels.exists_endpoint_flow_germ_in_region V curve subarc.solution
      start finish subarc.ordered
      {z | Fin.append p (planeCoordinates z) ∈ P.region} (P.region_fiber_open p)
      subarc.admissible horizontal hclock
  have hrightEndpoint : rightEndpoint e = curve finish := by
    simp [e, rightEndpoint, endpointPair]
  have hactual : G.flow e (G.time e) = rightEndpoint e := by
    rw [hduration]
    have h := hfollows (finish - start) ⟨(sub_pos.mpr subarc.ordered).le, le_rfl⟩
    simpa [e, rightEndpoint, endpointPair] using h
  rcases exists_chart_transverse_derivative P p (curve finish) hfinish horizontal with hτ | hz
  · let φ : Plane → ℝ := fun w => (P.coordinate (Fin.append p (planeCoordinates w))).1
    have hφ : AnalyticAt ℝ φ (curve finish) :=
      analyticAt_fst.comp (P.coordinate_analytic p (curve finish) hfinish)
    obtain ⟨room, hopen, he, hroom, factor, hfactor, hnonzero, hidentity⟩ :=
      plane_chart_hit_factor G φ (curve finish) hφ hrightEndpoint hactual horizontal
        hhorizontal hτ
    refine ⟨G, hduration, hfollows, true, room, hopen, he, hroom, factor, hfactor, hnonzero, ?_⟩
    intro x hx
    simpa [chartRead, p, φ] using hidentity x hx
  · let φ : Plane → ℝ := fun w => (P.coordinate (Fin.append p (planeCoordinates w))).2
    have hφ : AnalyticAt ℝ φ (curve finish) :=
      analyticAt_snd.comp (P.coordinate_analytic p (curve finish) hfinish)
    obtain ⟨room, hopen, he, hroom, factor, hfactor, hnonzero, hidentity⟩ :=
      plane_chart_hit_factor G φ (curve finish) hφ hrightEndpoint hactual horizontal
        hhorizontal hz
    refine ⟨G, hduration, hfollows, false, room, hopen, he, hroom, factor, hfactor, hnonzero, ?_⟩
    intro x hx
    simpa [chartRead, p, φ] using hidentity x hx

#print axioms plane_chart_hit_factor
#print axioms exists_scalar_subarc_hit_factor

end Hilbert16.BoxKernels
