import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.ShortAvoid
import Hilbert16.TerminalAnnuli.ShortIdx
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# The domain of a short-letter system

Each endpoint chart reads its own coordinates from the system point: the
chart parameter block, one endpoint, and its chart block. The system domain
is the set of points whose two chart readings lie in the chart system domains
and which lie in the top level of the margin tower.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k)

/-- System coordinate of a chart parameter. -/
def paramIdx (p : Fin L0.paramCount) :
    Fin (shortDim L0 hu i j (k := k) (r := r)) :=
  Fin.castAdd _ (Fin.castAdd ((k + 1) + r) p)

/-- System coordinate of an endpoint coordinate. -/
def endIdx (q : Fin 4) : Fin (shortDim L0 hu i j (k := k) (r := r)) :=
  Fin.natAdd (shortPDim L0 hu (k := k) (r := r)) (Fin.castAdd _ q)

/-- The coordinates read by the left chart. -/
def fI : Fin ((L0.paramCount + 2) + L0.aux i) →
    Fin (shortDim L0 hu i j (k := k) (r := r)) :=
  Fin.addCases (Fin.addCases (paramIdx L0 hu i j) (fun q => endIdx L0 hu i j (Fin.castLE (by omega) q)))
    (cLIdx L0 hu i j)

/-- The coordinates read by the right chart. -/
def fJ : Fin ((L0.paramCount + 2) + L0.aux j) →
    Fin (shortDim L0 hu i j (k := k) (r := r)) :=
  Fin.addCases (Fin.addCases (paramIdx L0 hu i j) (fun q => endIdx L0 hu i j (Fin.natAdd 2 q)))
    (cRIdx L0 hu i j)

variable (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (o : ℝ)

theorem fI_read :
    (fun c => shortPt L0 hu i j xp e bi bj lg o (fI L0 hu i j c)) =
      Fin.append (piL L0 hu (Fin.append xp e)) bi := by
  funext c
  refine Fin.addCases (fun c1 => ?_) (fun c2 => ?_) c
  · refine Fin.addCases (fun p => ?_) (fun q => ?_) c1
    · simp only [fI, paramIdx, Fin.addCases_left]
      erw [Fin.append_left]
      simp only [piL, pairL_apply, ContinuousLinearMap.comp_apply]
      erw [Fin.append_left]
      simp [shortPt, blk1]
    · simp only [fI, endIdx, Fin.addCases_left, Fin.addCases_right]
      erw [Fin.append_left]
      simp only [piL, pairL_apply, ContinuousLinearMap.comp_apply]
      erw [Fin.append_right]
      simp [shortPt, leftPlaneL, blk2]
  · simp only [fI, Fin.addCases_right]
    erw [Fin.append_right]
    simp

theorem fJ_read :
    (fun c => shortPt L0 hu i j xp e bi bj lg o (fJ L0 hu i j c)) =
      Fin.append (piR L0 hu (Fin.append xp e)) bj := by
  funext c
  refine Fin.addCases (fun c1 => ?_) (fun c2 => ?_) c
  · refine Fin.addCases (fun p => ?_) (fun q => ?_) c1
    · simp only [fJ, paramIdx, Fin.addCases_left]
      erw [Fin.append_left]
      simp only [piR, pairL_apply, ContinuousLinearMap.comp_apply]
      erw [Fin.append_left]
      simp [shortPt, blk1]
    · simp only [fJ, endIdx, Fin.addCases_left, Fin.addCases_right]
      erw [Fin.append_left]
      simp only [piR, pairL_apply, ContinuousLinearMap.comp_apply]
      erw [Fin.append_right]
      simp [shortPt, rightPlaneL, blk2]
  · simp only [fJ, Fin.addCases_right]
    erw [Fin.append_right]
    simp

/-- Every auxiliary block is a short-letter auxiliary block. -/
theorem extra_eta (w : Space (((L0.aux i + L0.aux j) + 4) + 1)) :
    w = shortExtra L0 i j (blk1 _ _ (blk1 _ _ (blk1 _ 1 w))) (blk2 _ _ (blk1 _ _ (blk1 _ 1 w)))
      (blk2 _ 4 (blk1 _ 1 w)) (blk2 _ 1 w 0) := by
  unfold shortExtra
  have h1 : (fun _ : Fin 1 => blk2 (((L0.aux i + L0.aux j) + 4)) 1 w 0) =
      blk2 (((L0.aux i + L0.aux j) + 4)) 1 w := by
    funext t
    rw [Subsingleton.elim t 0]
  rw [h1, blk_append_eq, blk_append_eq, blk_append_eq]

variable (B : StepBox D.spec) (R : ℝ) (hR : 0 < R) (N : ℕ)

/-- The domain of the short-letter system. -/
def shortDom : Set (Space (shortDim L0 hu i j (k := k) (r := r))) :=
  {z | (fun c => z (fI L0 hu i j c)) ∈ (L0.chart i).system.domain ∧
    (fun c => z (fJ L0 hu i j c)) ∈ (L0.chart j).system.domain ∧
    z ∈ Vtower (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r))) L0 hu i j D B R hR N N}

theorem selL_continuous {D' D'' : ℕ} (f : Fin D' → Fin D'') :
    Continuous (fun z : Space D'' => fun c => z (f c)) :=
  continuous_pi fun c => continuous_apply _

theorem shortDom_open (hN : 0 < N) : IsOpen (shortDom L0 hu i j D B R hR N) := by
  have h1 := (L0.chart i).system.domain_open.preimage (selL_continuous (fI L0 hu i j (k := k) (r := r)))
  have h2 := (L0.chart j).system.domain_open.preimage (selL_continuous (fJ L0 hu i j (k := k) (r := r)))
  have h3 := (Vtower_reg (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r)))
    L0 hu i j D B R hR N hN N le_rfl).1
  exact h1.inter (h2.inter h3)

end Hilbert16.TerminalAnnuli
