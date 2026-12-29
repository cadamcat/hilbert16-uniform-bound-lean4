import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.LogLetter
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
