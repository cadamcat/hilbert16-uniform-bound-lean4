import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortFit
import Hilbert16.TerminalAnnuli.ShortGraph
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Chart products and logarithmic ties over a general letter base

A letter base of dimension `p + 4` whose parameter block contains the
literal parameters of a chart presentation at the positions `ι`. Each
endpoint chart is pulled back along the linear map reading those positions
and the endpoint plane point; the first stage ties four new coordinates to
the clock and state slots of the two charts by logarithms.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {p : ℕ} (ι : Fin L0.paramCount → Fin p)

/-- The literal parameter block as a linear map. -/
def lgParam : Space p →L[ℝ] Space L0.paramCount :=
  ContinuousLinearMap.pi (fun s => ContinuousLinearMap.proj (ι s))

/-- Letter base point to left chart input. -/
def lgChL : Space (p + 4) →L[ℝ] Space (L0.paramCount + 2) :=
  pairL ((lgParam L0 ι).comp (blk1 p 4)) (leftPlaneL.comp (blk2 p 4))

/-- Letter base point to right chart input. -/
def lgChR : Space (p + 4) →L[ℝ] Space (L0.paramCount + 2) :=
  pairL ((lgParam L0 ι).comp (blk1 p 4)) (rightPlaneL.comp (blk2 p 4))

/-- The pulled-back product of the two endpoint charts. -/
def lgChartsProd : RegularGraph (p + 4) ((L0.aux i) + (L0.aux j)) :=
  RegularGraph.prod
    (RegularGraph.pullback (L0.chart i).graph (lgChL L0 ι))
    (RegularGraph.pullback (L0.chart j).graph (lgChR L0 ι))

/-- The tied chart slot value. -/
def lgTie (t : Fin 4) (u : Space ((p + 4) + (L0.aux i + L0.aux j))) : ℝ :=
  blk2 _ _ u (shortSlot L0 hu i j t)

theorem lgTie_analytic (t : Fin 4) :
    AnalyticOnNhd ℝ (lgTie L0 hu i j (p := p) t) univ := fun u _ =>
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (L0.aux i + L0.aux j) => ℝ)
    (shortSlot L0 hu i j t)).comp (blk2 _ _)).analyticAt u

/-- The first stage: four logarithmic ties. -/
def lgStage1 : RegularGraph (p + 4) ((L0.aux i + L0.aux j) + 4) :=
  RegularGraph.stage (lgChartsProd L0 i j ι) (fun t => some (shortCoef L0 hu t))
    (stageOK_coef L0 hu) isOpen_univ (lgTie_analytic L0 hu i j)

section Branch

variable (x : Space (p + 4))

/-- Left chart block of the product branch. -/
def lgBI : Space (L0.aux i) := (L0.chart i).graph.branch (lgChL L0 ι x)

/-- Right chart block of the product branch. -/
def lgBJ : Space (L0.aux j) := (L0.chart j).graph.branch (lgChR L0 ι x)

/-- The four logarithmic tie values. -/
def lgLgv : Space 4 := fun t =>
  stageInv (some (shortCoef L0 hu t))
    (lgTie L0 hu i j t (Fin.append x (Fin.append (lgBI L0 i ι x) (lgBJ L0 j ι x))))

theorem lgChartsProd_branch :
    (lgChartsProd L0 i j ι).branch x = Fin.append (lgBI L0 i ι x) (lgBJ L0 j ι x) := rfl

theorem lgStage1_branch :
    (lgStage1 L0 hu i j ι).branch x =
      Fin.append (Fin.append (lgBI L0 i ι x) (lgBJ L0 j ι x)) (lgLgv L0 hu i j ι x) := rfl

theorem lgTie_val (u : Space (L0.aux i)) (v : Space (L0.aux j)) :
    lgTie L0 hu i j 0 (Fin.append x (Fin.append u v)) = u (L0.slotA hu.T i) ∧
    lgTie L0 hu i j 1 (Fin.append x (Fin.append u v)) = u (L0.slotB hu.T i) ∧
    lgTie L0 hu i j 2 (Fin.append x (Fin.append u v)) = v (L0.slotA hu.T j) ∧
    lgTie L0 hu i j 3 (Fin.append x (Fin.append u v)) = v (L0.slotB hu.T j) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lgTie, shortSlot]

theorem lgLgv_val :
    lgLgv L0 hu i j ι x 0 = (shortAtlas L0 hu).clock i (lgChL L0 ι x) ∧
    lgLgv L0 hu i j ι x 1 = (shortAtlas L0 hu).state i (lgChL L0 ι x) ∧
    lgLgv L0 hu i j ι x 2 = (shortAtlas L0 hu).clock j (lgChR L0 ι x) ∧
    lgLgv L0 hu i j ι x 3 = (shortAtlas L0 hu).state j (lgChR L0 ι x) := by
  obtain ⟨h0, h1, h2, h3⟩ :=
    lgTie_val L0 hu i j x (lgBI L0 i ι x) (lgBJ L0 j ι x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [lgLgv, stageInv]
    rw [h0]
    show Real.log _ / (hu.T.cA : ℝ) = _
    rw [log_div_sign hu.T.hA]
    simp only [lgBI]
    rfl
  · simp only [lgLgv, stageInv]
    rw [h1]
    show Real.log _ / (hu.T.cB : ℝ) = _
    rw [log_div_sign hu.T.hB]
    simp only [lgBI]
    rfl
  · simp only [lgLgv, stageInv]
    rw [h2]
    show Real.log _ / (hu.T.cA : ℝ) = _
    rw [log_div_sign hu.T.hA]
    simp only [lgBJ]
    rfl
  · simp only [lgLgv, stageInv]
    rw [h3]
    show Real.log _ / (hu.T.cB : ℝ) = _
    rw [log_div_sign hu.T.hB]
    simp only [lgBJ]
    rfl

end Branch

#print axioms lgLgv_val

end Hilbert16.TerminalAnnuli
