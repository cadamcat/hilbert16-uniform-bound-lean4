import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.EndpointIntegrals.EndpointIdentities
import Hilbert16.TerminalAnnuli.L2Orientation
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
/-!
# Atlas chart selection for actual subarcs

Both endpoints of a scalar subarc lie in the prepared region, so the
atlas covers each of them. Chart membership of the letter endpoints is
independent of the letter parameter functions.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Both subarc endpoints lie in atlas charts. -/
theorem subarc_charts (C : LogChartAtlas P)
    {r k : ℕ}
    (ord : Space a → Space k) (A₀ : Space a → ℝ) (χ : Space a → Space r)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) :
    ∃ i j, leftPt (Fin.append (logLetterParam C ord A₀ χ V)
        (endpointPair (curve start) (curve finish))) ∈ C.domain i ∧
      rightPt (Fin.append (logLetterParam C ord A₀ χ V)
        (endpointPair (curve start) (curve finish))) ∈ C.domain j := by
  have hstart : Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈
      P.region := h.admissible start (left_mem_Icc.mpr h.ordered.le)
  have hfinish : Fin.append (A.parameter V) (planeCoordinates (curve finish)) ∈
      P.region := h.admissible finish (right_mem_Icc.mpr h.ordered.le)
  obtain ⟨i, hi⟩ := C.covered V hV (curve start) hstart
  obtain ⟨j, hj⟩ := C.covered V hV (curve finish) hfinish
  refine ⟨i, j, ?_, ?_⟩
  · rw [leftPt_letter, leftEndpoint_endpointPair]
    exact hi
  · rw [rightPt_letter, rightEndpoint_endpointPair]
    exact hj

#print axioms subarc_charts

end Hilbert16.TerminalAnnuli
