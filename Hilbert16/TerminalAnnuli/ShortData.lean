import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.ShortDom
import Hilbert16.TerminalAnnuli.ShortGraph
import Hilbert16.TerminalAnnuli.ShortIdx
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# The finite expression system of a short logarithmic letter

From a literal chart presentation, a short letter (zero kernel, bounded
logarithmic clock length) gets a finite terminal expression system: the
equations are the transfer row, the relabeled chart equations, the four
logarithmic ties and the output tie; the margins are the relabeled chart
margins and the tower margins of the stepped passage that computes the
large-room transfer.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k) (M1 : MixedRoom D.spec) (Lmax : ℝ)
variable (B : StepBox D.spec) (R : ℝ) (hR : 0 < R) (N : ℕ)

/-- The chart slot read by a logarithmic tie, as a system coordinate. -/
def slotSys : Fin 4 → Fin (shortDim L0 hu i j (k := k) (r := r)) :=
  ![cLIdx L0 hu i j (L0.slotA hu.T i), cLIdx L0 hu i j (L0.slotB hu.T i),
    cRIdx L0 hu i j (L0.slotA hu.T j), cRIdx L0 hu i j (L0.slotB hu.T j)]

/-- A logarithmic tie row: `exp w - slot`. -/
def tieRow (t : Fin 4) : TerminalExpression (shortNoCalls (shortDim L0 hu i j (k := k) (r := r))) :=
  .add (.affineExponential 0 (shortSupp L0 hu i j (tieIdx L0 hu i j t) (shortCoef L0 hu t)))
    (.mul (.constant (-1)) (.coordinate (slotSys L0 hu i j t)))

/-- The output tie row. -/
def outRow : TerminalExpression (shortNoCalls (shortDim L0 hu i j (k := k) (r := r))) :=
  .add (.coordinate (outIdx L0 hu i j))
    (.mul (.constant (-1)) (outputE (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r)))
      L0 hu i j D B R hR N))

/-- The graph rows. -/
def gRow : Fin (((L0.aux i + L0.aux j) + 4) + 1) →
    TerminalExpression (shortNoCalls (shortDim L0 hu i j (k := k) (r := r))) :=
  Fin.addCases (Fin.addCases (Fin.addCases
    (fun c => liftFree (fI L0 hu i j) ((L0.chart i).equation c))
    (fun c => liftFree (fJ L0 hu i j) ((L0.chart j).equation c)))
    (tieRow L0 hu i j)) (fun _ => outRow L0 hu i j D B R hR N)

/-- All rows: the transfer row of the zero kernel, then the graph rows. -/
def shortEq : Fin (1 + (((L0.aux i + L0.aux j) + 4) + 1)) →
    TerminalExpression (shortNoCalls (shortDim L0 hu i j (k := k) (r := r))) :=
  Fin.append (fun _ : Fin 1 => .coordinate (outIdx L0 hu i j)) (gRow L0 hu i j D B R hR N)

theorem slotSys_read (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (o : ℝ) (t : Fin 4) :
    shortPt L0 hu i j xp e bi bj lg o (slotSys L0 hu i j t) =
      Fin.append bi bj (shortSlot L0 hu i j t) := by
  fin_cases t <;> simp [slotSys, shortSlot]

/-- The graph equation of the staged graph at a point with admitted chart
readings. -/
theorem shortStage2_equation (hN : 0 < N) (xp : Space (shortPDim L0 hu (k := k) (r := r)))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (o : ℝ) :
    (shortStage2 L0 hu i j D B R hR N hN).equation
      (Fin.append (Fin.append xp e) (shortExtra L0 i j bi bj lg o)) =
      Fin.append (Fin.append (Fin.append
        ((L0.chart i).graph.equation (Fin.append (piL L0 hu (Fin.append xp e)) bi))
        ((L0.chart j).graph.equation (Fin.append (piR L0 hu (Fin.append xp e)) bj)))
        (fun t => Real.exp (shortCoef L0 hu t * lg t) - Fin.append bi bj (shortSlot L0 hu i j t)))
        (fun _ => o - (outputE (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r)))
          L0 hu i j D B R hR N).eval (shortPt L0 hu i j xp e bi bj lg 0)) := by
  simp only [shortStage2, RegularGraph.stage, shortStage1, chartsProd, RegularGraph.prod,
    RegularGraph.pullback, shortExtra, stageOld_append, stageNew_append, RegularGraph.prodIn1_append,
    RegularGraph.prodIn2_append, RegularGraph.pullIn_append, stagePhi, shortOut, shortSysL_append,
    shortTie, blk2_append]
  erw [RegularGraph.pullIn_append, RegularGraph.pullIn_append]
  rfl

/-- The margin index of a short-letter system. -/
abbrev ShortMI : Type :=
  Fin (L0.chart i).system.marginCount ⊕ Fin (L0.chart j).system.marginCount ⊕
    TowerIdx D.spec.left.count D.spec.right.count D.spec.ordinaryDimension N

/-- The margins: relabeled chart margins and tower margins. -/
def shortM : ShortMI L0 i j D N → TerminalExpression (shortNoCalls (shortDim L0 hu i j (k := k) (r := r)))
  | .inl c => liftFree (fI L0 hu i j) ((L0.chart i).margin c)
  | .inr (.inl c) => liftFree (fJ L0 hu i j) ((L0.chart j).margin c)
  | .inr (.inr ι) => towerM (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r))) L0 hu i j D B R hR N ι

theorem shortM_regular (hN : 0 < N) (z : Space (shortDim L0 hu i j (k := k) (r := r)))
    (hz : z ∈ shortDom L0 hu i j D B R hR N) (m : ShortMI L0 i j D N) :
    (shortM L0 hu i j D B R hR N m).RegularAt z := by
  rcases m with c | c | ι
  · exact (liftFree_regularAt _ _ z).mpr ((L0.chart i).margin_regular _ hz.1 c)
  · exact (liftFree_regularAt _ _ z).mpr ((L0.chart j).margin_regular _ hz.2.1 c)
  · exact towerM_regular L0 hu i j D B R hR N hN z hz.2.2 ι

theorem shortM_pos (z : Space (shortDim L0 hu i j (k := k) (r := r)))
    (hz : z ∈ shortDom L0 hu i j D B R hR N) (m : ShortMI L0 i j D N) :
    0 < (shortM L0 hu i j D B R hR N m).eval z := by
  rcases m with c | c | ι
  · show 0 < (liftFree (fI L0 hu i j) ((L0.chart i).margin c)).eval z
    rw [liftFree_eval, ← (L0.chart i).margin_identity _ hz.1 c]
    exact (L0.chart i).system.margin_positive _ hz.1 c
  · show 0 < (liftFree (fJ L0 hu i j) ((L0.chart j).margin c)).eval z
    rw [liftFree_eval, ← (L0.chart j).margin_identity _ hz.2.1 c]
    exact (L0.chart j).system.margin_positive _ hz.2.1 c
  · exact towerM_pos L0 hu i j D B R hR N z hz.2.2 ι

theorem shortDom_complete (hN : 0 < N) (zs : ℕ → Space (shortDim L0 hu i j (k := k) (r := r)))
    (b : Space (shortDim L0 hu i j (k := k) (r := r)))
    (hzs : ∀ n, zs n ∈ shortDom L0 hu i j D B R hR N) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ m, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (shortM L0 hu i j D B R hR N m).eval (zs n)) :
    b ∈ shortDom L0 hu i j D B R hR N := by
  refine ⟨?_, ?_, ?_⟩
  · refine (L0.chart i).system.positive_margin_complete (fun n c => zs n (fI L0 hu i j c))
      (fun c => b (fI L0 hu i j c)) (fun n => (hzs n).1)
      (((selL_continuous (fI L0 hu i j (k := k) (r := r))).tendsto b).comp hlim) fun c => ?_
    obtain ⟨c0, hc0, h⟩ := hm (.inl c)
    refine ⟨c0, hc0, fun n => ?_⟩
    have h' := h n
    simp only [shortM, liftFree_eval] at h'
    rw [(L0.chart i).margin_identity _ (hzs n).1 c]
    exact h'
  · refine (L0.chart j).system.positive_margin_complete (fun n c => zs n (fJ L0 hu i j c))
      (fun c => b (fJ L0 hu i j c)) (fun n => (hzs n).2.1)
      (((selL_continuous (fJ L0 hu i j (k := k) (r := r))).tendsto b).comp hlim) fun c => ?_
    obtain ⟨c0, hc0, h⟩ := hm (.inr (.inl c))
    refine ⟨c0, hc0, fun n => ?_⟩
    have h' := h n
    simp only [shortM, liftFree_eval] at h'
    rw [(L0.chart j).margin_identity _ (hzs n).2.1 c]
    exact h'
  · exact tower_complete L0 hu i j D B R hR N zs b hN hlim (fun ι => hm (.inr (.inr ι)))

end Hilbert16.TerminalAnnuli
