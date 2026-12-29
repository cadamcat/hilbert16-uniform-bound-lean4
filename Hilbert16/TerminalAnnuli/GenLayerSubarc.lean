import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.EndpointIntegrals.EndpointIdentities
import Hilbert16.TerminalAnnuli.GenLayerPathZero
import Hilbert16.TerminalAnnuli.GenericSubarc
/-!
# Actual subarcs represented by one-rate letters

For an actual subarc, the one-rate letter mismatch in the proposed right
endpoint splits as chart state minus a flow side depending on the endpoint
only through its chart clock. The flow side is differentiable by analyticity
of the one-rate transfer, so the mismatch has the chart-state differential
up to a clock multiple; the atlas regularity direction killing the clock but
not the state makes it nonzero. With vanishing along every actual path, the
generic endpoint-tie machine represents the subarc.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)
variable (M : LayerRoom L.spec)

section RightFactor

variable (ordF : Space a → Space k) (ampF : Space a → ℝ) (chiF : Space a → Space r)
  (V : PolynomialVectorField) (eL : Plane)

/-- The right chart clock of a physical point. -/
def gRClock (z : Plane) : ℝ :=
  G.clock j (Fin.append (G.param V) (planeCoordinates z))

/-- The right chart state of a physical point. -/
def gRState (z : Plane) : ℝ :=
  G.state j (Fin.append (G.param V) (planeCoordinates z))

theorem gat_letter_pt (z : Plane) :
    gat (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      G.param V := by
  simp [gat, genLayerParam]

theorem gend_letter_pt (z : Plane) :
    gend (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      endpointPair eL z := by
  simp [gend]

theorem gleftPt_letter_pt (z : Plane) :
    gleftPt (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      Fin.append (G.param V) (planeCoordinates eL) := by
  simp [gleftPt, gat_letter_pt, gend_letter_pt, leftPlaneL_apply]

theorem grightPt_letter_pt (z : Plane) :
    grightPt (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      Fin.append (G.param V) (planeCoordinates z) := by
  simp [grightPt, gat_letter_pt, gend_letter_pt, rightPlaneL_apply]

theorem gThetaR_eq (z : Plane) :
    gΘR j (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      gRClock G j V z := by
  simp [gΘR, gRClock, grightPt_letter_pt]

theorem gUpsilonR_eq (z : Plane) :
    gΥR j (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      gRState G j V z := by
  simp [gΥR, gRState, grightPt_letter_pt]

/-- Left clock values do not see the right endpoint. -/
theorem gThetaL_const (w eR : Plane) :
    gΘL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
      gΘL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR)) := by
  simp [gΘL, gleftPt_letter_pt]

/-- Left state values do not see the right endpoint. -/
theorem gUpsilonL_const (w eR : Plane) :
    gΥL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
      gΥL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR)) := by
  simp [gΥL, gleftPt_letter_pt]

/-- Straightened slow amplitudes do not see the right endpoint. -/
theorem gYsL_const (w eR : Plane) :
    gYsL G i L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
      gYsL G i L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR)) := by
  funext s
  simp only [gYsL]
  rw [gchi_letter, gchi_letter,
    gThetaL_const G i ordF ampF chiF V eL w eR,
    gUpsilonL_const G i ordF ampF chiF V eL w eR]

/-- The proposed slope does not see the right endpoint. -/
theorem gPhat_const (w eR : Plane) :
    gPhat G i T L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
      gPhat G i T L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR)) := by
  have e : gYsL G i L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
      gYsL G i L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR)) :=
    gYsL_const G i L aq ordF ampF chiF V eL w eR
  simp only [gPhat, gBhat, gXsL, gA, geta_letter, gord_letter, e]

end RightFactor

end Hilbert16.TerminalAnnuli
