import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.EndpointIntegrals.EndpointIdentities
import Hilbert16.TerminalAnnuli.L2Charts
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
/-!
# Chart values at subarc ends are logarithmic chart values

With both endpoints in atlas charts, the letter clock/state coordinates at
the ends equal the logarithmic chart clock and state there, by the atlas
identity. All four endpoint values at once, for reuse by both letter kinds.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Letter endpoint coordinates are chart values at region endpoints. -/
theorem subarc_chart_values (C : LogChartAtlas P)
    {r k : ℕ}
    (ord : Space a → Space k) (A₀ : Space a → ℝ) (χ : Space a → Space r)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (i j : Fin C.count)
    (hi : leftPt (Fin.append (logLetterParam C ord A₀ χ V)
      (endpointPair (curve start) (curve finish))) ∈ C.domain i)
    (hj : rightPt (Fin.append (logLetterParam C ord A₀ χ V)
      (endpointPair (curve start) (curve finish))) ∈ C.domain j)
    (θL vL θR vR : ℝ)
    (hθL : θL = (C.sign : ℝ) * Real.log (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve start)))).1)
    (hvL : vL = Real.log (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve start)))).2)
    (hθR : θR = (C.sign : ℝ) * Real.log (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).1)
    (hvR : vR = Real.log (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).2) :
    lΘL i (Fin.append (logLetterParam C ord A₀ χ V)
        (endpointPair (curve start) (curve finish))) = θL ∧
      lΥL i (Fin.append (logLetterParam C ord A₀ χ V)
        (endpointPair (curve start) (curve finish))) = vL ∧
      lΘR j (Fin.append (logLetterParam C ord A₀ χ V)
        (endpointPair (curve start) (curve finish))) = θR ∧
      lΥR j (Fin.append (logLetterParam C ord A₀ χ V)
        (endpointPair (curve start) (curve finish))) = vR := by
  have hstart : Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈
      P.region := h.admissible start (left_mem_Icc.mpr h.ordered.le)
  have hfinish : Fin.append (A.parameter V) (planeCoordinates (curve finish)) ∈
      P.region := h.admissible finish (right_mem_Icc.mpr h.ordered.le)
  have hleftPt : leftPt (Fin.append (logLetterParam C ord A₀ χ V)
      (endpointPair (curve start) (curve finish))) =
      Fin.append (C.param V) (planeCoordinates (curve start)) := by
    rw [leftPt_letter, leftEndpoint_endpointPair]
  have hrightPt : rightPt (Fin.append (logLetterParam C ord A₀ χ V)
      (endpointPair (curve start) (curve finish))) =
      Fin.append (C.param V) (planeCoordinates (curve finish)) := by
    rw [rightPt_letter, rightEndpoint_endpointPair]
  obtain ⟨hidL1, hidL2⟩ := C.identity V hV i (curve start) hstart
    (hleftPt.symm ▸ hi)
  obtain ⟨hidR1, hidR2⟩ := C.identity V hV j (curve finish) hfinish
    (hrightPt.symm ▸ hj)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show C.clock i (leftPt _) = _
    rw [hleftPt, hidL1, hθL]
  · show C.state i (leftPt _) = _
    rw [hleftPt, hidL2, hvL]
  · show C.clock j (rightPt _) = _
    rw [hrightPt, hidR1, hθR]
  · show C.state j (rightPt _) = _
    rw [hrightPt, hidR2, hvR]

#print axioms subarc_chart_values

end Hilbert16.TerminalAnnuli
