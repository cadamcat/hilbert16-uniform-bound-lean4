import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Inverse
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Generalized one-rate letters

The admitted base of a one-rate letter is a tower: chart membership, then
the straightening-inverse ball (where the un-straightened slow amplitudes
are analytic), then the average ball (where the slope is analytic and
nonzero), then kernel admission. The presentation pairs the one-rate room
kernel with the normalized output displacement; the certificate is the layer
normal form with its retestable library and uniform state room. The finite
expression system of the letter is an explicit input.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric
open scoped Topology Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)
variable (M : LayerRoom L.spec)

/-- The straightening-inverse point of the branch. -/
def gPsiPt (y : Space (genParamCount G (k := k) (r := r) + 4)) :
    ComplexSpace k × ComplexSpace S0.card :=
  (complexifyLinear k (gord y),
    complexifyLinear S0.card (gYsL G i L aq y))

/-- The average point of the branch. -/
def gUPt (y : Space (genParamCount G (k := k) (r := r) + 4)) :
    ComplexSpace (k + S0.card) :=
  Fin.append (complexifyLinear k (gord y)) (gXsL G i T L aq y)

/-- The Ψ-ball of the straightening cell: half the radii of the inverse
ball, so that the average of the un-straightened point is one bounded
analytic operation on it. -/
def gPsiBall : Set (ComplexSpace k × ComplexSpace S0.card) :=
  ball T.o0 (straightRadius T.F T.ρ / 4) ×ˢ
    ball (0 : ComplexSpace S0.card)
      (diagExpRadius (straightRadius T.F T.ρ) (2 * π * T.D)
        (4 * (2 * π * T.D) / straightRadius T.F T.ρ) T.βmax / 2)

theorem gPsiBall_sub : gPsiBall T ⊆
    ball T.o0 (straightRadius T.F T.ρ / 2) ×ˢ
    ball (0 : ComplexSpace S0.card)
      (diagExpRadius (straightRadius T.F T.ρ) (2 * π * T.D)
        (4 * (2 * π * T.D) / straightRadius T.F T.ρ) T.βmax) := by
  have hδ : 0 < straightRadius T.F T.ρ := T.δ_pos
  have hr : 0 < diagExpRadius (straightRadius T.F T.ρ) (2 * π * T.D)
      (4 * (2 * π * T.D) / straightRadius T.F T.ρ) T.βmax := T.r0_pos
  exact Set.prod_mono (ball_subset_ball (by linarith)) (ball_subset_ball (by linarith))

/-- Chart membership with the inverse point in its ball. -/
def gPsiBase : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  genChartSet i j ∩ gPsiPt G i L aq ⁻¹' gPsiBall T

theorem gPsiPt_continuousOn :
    ContinuousOn (gPsiPt G i L aq) (genChartSet i j) := by
  intro y hy
  have h : AnalyticAt ℝ (fun y : Space (genParamCount G (k := k) (r := r) + 4) =>
      (complexifyLinear k (gord y),
        complexifyLinear S0.card (gYsL G i L aq y))) y :=
    ((complexifyLinear k).analyticAt _ |>.comp (gord_analytic y)).prod
      ((complexifyLinear S0.card).analyticAt _ |>.comp
        (gYsL_analytic G i j L aq hy))
  exact h.continuousAt.continuousWithinAt

theorem gPsiBall_open : IsOpen (gPsiBall T) :=
  isOpen_ball.prod isOpen_ball

theorem gPsiBase_open : IsOpen (gPsiBase G i j T L aq) :=
  (gPsiPt_continuousOn G i j L aq).isOpen_inter_preimage
    genChartSet_open (gPsiBall_open T)

/-- Chart and inverse-ball membership with the average point in its ball. -/
def gUBase : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gPsiBase G i j T L aq ∩ gUPt G i T L aq ⁻¹' T.bhatU

theorem gUPt_continuousOn :
    ContinuousOn (gUPt G i T L aq) (gPsiBase G i j T L aq) := by
  intro y hy
  have h : AnalyticAt ℝ (fun y : Space (genParamCount G (k := k) (r := r) + 4) =>
      Fin.append (complexifyLinear k (gord y)) (gXsL G i T L aq y)) y :=
    cAppend_analytic
      ((complexifyLinear k).analyticAt _ |>.comp (gord_analytic y))
      (gXsL_analytic G i j T L aq hy.1 (gPsiBall_sub T hy.2))
  exact h.continuousAt.continuousWithinAt

theorem gUBase_open : IsOpen (gUBase G i j T L aq) :=
  (gUPt_continuousOn G i j T L aq).isOpen_inter_preimage
    (gPsiBase_open G i j T L aq) isOpen_ball

/-- Chart, inverse-ball and average-ball membership with kernel admission. -/
def gBase : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gUBase G i j T L aq ∩ gBranch G i j T L aq ⁻¹' M.domain

theorem gBranch_continuousOn :
    ContinuousOn (gBranch G i j T L aq) (gUBase G i j T L aq) := by
  intro y hy
  exact (gBranch_analytic G i j T L aq hy.1.1 (gPsiBall_sub T hy.1.2) hy.2).continuousAt.continuousWithinAt

theorem gBase_open : IsOpen (gBase G i j T L aq M) :=
  (gBranch_continuousOn G i j T L aq).isOpen_inter_preimage
    (gUBase_open G i j T L aq) M.domain_open

/-- The physical mismatch of a one-rate letter. -/
def gMismatch (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gOutput G i j T L aq y - M.kernel.transfer (gBranch G i j T L aq y)

/-- The presentation of a one-rate letter. -/
def gPresentation :
    TerminalPresentation (genParamCount G (k := k) (r := r) + 4)
      (1 + (nL + (nR + (1 + layerParDim k S0.card)))) where
  kernel := M.kernel
  arguments := explicitGraph (gBase G i j T L aq M) (gBase_open G i j T L aq M)
    (gBranch G i j T L aq)
    (fun y hy => gBranch_analytic G i j T L aq hy.1.1.1 (gPsiBall_sub T hy.1.1.2) hy.1.2)
  argument_admissible := fun y hy => hy.2
  outputCoordinate := gOutput G i j T L aq
  output_analytic := fun y hy => gOutput_analytic G i j T L aq hy.1.1.1 (gPsiBall_sub T hy.1.1.2) hy.1.2
  physicalMismatch := gMismatch G i j T L aq M
  mismatch_analytic := fun y hy =>
    (gOutput_analytic G i j T L aq hy.1.1.1 (gPsiBall_sub T hy.1.1.2) hy.1.2).sub
      ((M.transfer_analytic _ hy.2).comp
        (gBranch_analytic G i j T L aq hy.1.1.1 (gPsiBall_sub T hy.1.1.2) hy.1.2))
  tied_identity := fun _ _ => rfl

/-- A one-rate letter, given its library and finite expression system. -/
def gLetter (hthr : 0 < M.thr) (lib : RetestablePrimitiveLibrary (.layer L.spec (M.certificate hthr)))
    (sys : TerminalLetterSystem (gPresentation G i j T L aq M))
    (ord : Space a → Space k) (amp : Space a → ℝ) (χ : Space a → Space r) :
    TerminalLetter where
  parameterCount := genParamCount G (k := k) (r := r)
  argumentCount := 1 + (nL + (nR + (1 + layerParDim k S0.card)))
  parameter := genLayerParam G ord amp χ
  presentation := gPresentation G i j T L aq M
  certificate := .primitive (.layer L.spec (M.certificate hthr)) lib M.stateRoom
  expressionSystem := sys

#print axioms gBase_open
#print axioms gPresentation
#print axioms gLetter
