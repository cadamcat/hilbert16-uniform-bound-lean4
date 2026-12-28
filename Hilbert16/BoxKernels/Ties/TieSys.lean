import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortDom
import Hilbert16.TerminalAnnuli.ShortGraph
/-!
# Assembly of letter systems with explicit ties over a general letter base

The rows of the system: the kernel row, the relabeled chart rows, the
logarithmic tie rows, the auxiliary tie rows and the argument and output tie
rows; its domain and staged graph.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
variable (i j : Fin L0.count) (T : TieSpec L0 i j) {p : ℕ} (nb na : ℕ) (ι : Fin L0.paramCount → Fin p)
variable {L : TerminalPresentation (p + 4) na}
variable (I : TGInput L0 i j T nb na ι L)

/-- The tied chart slot of a slot tie, as a system coordinate. -/
def tgSlotSys (t : Fin 4) : Fin (tgDim L0 i j p nb na) :=
  Fin.addCases (tgCL L0 i j p nb na) (tgCR L0 i j p nb na) (T.slot t)

theorem tgSlotSys_read (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb)
    (w : Space (na + 1)) (t : Fin 4) :
    tgPt L0 i j p nb na xp e bi bj lg v w (tgSlotSys L0 i j T nb na t) =
      Fin.append bi bj (T.slot t) := by
  unfold tgSlotSys
  induction T.slot t using Fin.addCases with
  | left c => simp
  | right c => simp

/-- The tie row expression of a stage kind. -/
def tieExpr {D cc : ℕ} {Qc : Fin cc → PrimitiveCall D} : Option ℝ → Fin D → TerminalExpression Qc
  | none, k => .coordinate k
  | some c, k => .affineExponential 0 (supp1 k c)

theorem tieExpr_eval {D cc : ℕ} {Qc : Fin cc → PrimitiveCall D} (κ : Option ℝ) (k : Fin D)
    (z : Space D) : (tieExpr (Qc := Qc) κ k).eval z = stagePhi κ (z k) := by
  cases κ with
  | none => rfl
  | some c =>
      simp only [tieExpr, TerminalExpression.eval, supp1_sum, zero_add, stagePhi]

theorem tieExpr_regular {D cc : ℕ} {Qc : Fin cc → PrimitiveCall D} (κ : Option ℝ) (k : Fin D)
    (z : Space D) : (tieExpr (Qc := Qc) κ k).RegularAt z := by
  cases κ <;> trivial

/-- The rows of the system. -/
def tgEq : Fin (1 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))) → TerminalExpression I.Qc :=
  Fin.append (fun _ : Fin 1 => I.T0)
    (Fin.addCases (Fin.addCases (Fin.addCases (Fin.addCases
      (fun c => liftFree (tgFI L0 i j nb na ι) ((L0.chart i).equation c))
      (fun c => liftFree (tgFJ L0 i j nb na ι) ((L0.chart j).equation c)))
      (fun t => .add (tieExpr (T.kind t) (tgTieI L0 i j p nb na t))
        (.mul (.constant (-1)) (.coordinate (tgSlotSys L0 i j T nb na t)))))
      (fun q => .add (.coordinate (tgB L0 i j p nb na q)) (.mul (.constant (-1)) (I.ψB q))))
      (fun q => .add (.coordinate (tgS2 L0 i j p nb na q)) (.mul (.constant (-1)) (I.ψE q))))

/-- The domain of the system. -/
def tgDom : Set (Space (tgDim L0 i j p nb na)) :=
  {z | (fun c => z (tgFI L0 i j nb na ι c)) ∈ (L0.chart i).system.domain ∧
    (fun c => z (tgFJ L0 i j nb na ι c)) ∈ (L0.chart j).system.domain ∧ z ∈ I.Ext ∧ z ∈ I.Adm}

theorem tgDom_open : IsOpen (tgDom L0 i j T nb na ι I) := by
  have h1 := (L0.chart i).system.domain_open.preimage
    (selL_continuous (tgFI L0 i j nb na ι))
  have h2 := (L0.chart j).system.domain_open.preimage
    (selL_continuous (tgFJ L0 i j nb na ι))
  exact h1.inter (h2.inter (I.Ext_open.inter I.Adm_open))

/-- The staged graph of the input. -/
abbrev tgG2 : RegularGraph (p + 4) ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)) :=
  tgStage2 L0 i j T nb na ι I.ExtB I.ExtB_open I.Ext I.Ext_open I.ψB I.ψE I.ψB_reg I.ψ_reg

/-- The auxiliary values at a first-stage graph point. -/
def tgVB (x : Space (p + 4)) : Space nb := fun q =>
  (I.ψB q).eval (tgSysB L0 i j nb na (Fin.append x ((tgStage1 L0 i j T ι).branch x)))

theorem tgStageB_branch (x : Space (p + 4)) :
    (tgStageB L0 i j T nb na ι I.ExtB I.ExtB_open I.ψB I.ψB_reg).branch x =
      Fin.append ((tgStage1 L0 i j T ι).branch x) (tgVB L0 i j T nb na ι I x) := rfl

theorem tgG2_branch (x : Space (p + 4)) :
    (tgG2 L0 i j T nb na ι I).branch x =
      Fin.append (Fin.append ((tgStage1 L0 i j T ι).branch x) (tgVB L0 i j T nb na ι I x))
        (fun q => (I.ψE q).eval (tgSysC L0 i j nb na (Fin.append x
          (Fin.append ((tgStage1 L0 i j T ι).branch x) (tgVB L0 i j T nb na ι I x))))) := rfl

theorem tgVB_eq (xp : Space p) (e : Space 4) :
    tgVB L0 i j T nb na ι I (Fin.append xp e) = fun q => (I.ψB q).eval (tgPt L0 i j p nb na xp e
      (tgBI L0 i ι (Fin.append xp e)) (tgBJ L0 j ι (Fin.append xp e))
      (tgLgv L0 i j T ι (Fin.append xp e)) 0 0) := by
  funext q
  simp only [tgVB, tgStage1_branch, tgSysB_append]

theorem tg_base_sub : L.arguments.base ⊆ (tgG2 L0 i j T nb na ι I).base := by
  intro x hx
  have hb := I.base_charts x hx
  rw [← blk_append_eq x] at hx hb ⊢
  set xp := blk1 p 4 x
  set e := blk2 p 4 x
  have hA := I.act_ext xp e hx
  refine ⟨⟨⟨⟨hb.1, hb.2.1⟩, trivial, ?_⟩, ?_, fun _ => trivial⟩, ?_, fun _ => trivial⟩
  · exact hb.2.2
  · show tgSysB L0 i j nb na (Fin.append (Fin.append xp e)
      ((tgStage1 L0 i j T ι).branch (Fin.append xp e))) ∈ I.ExtB
    rw [tgStage1_branch, tgSysB_append]
    exact I.ExtB_inv _ _ _ _ _ _ 0 0 0 (I.Ext_sub hA)
  · show tgSysC L0 i j nb na (Fin.append (Fin.append xp e)
      (Fin.append ((tgStage1 L0 i j T ι).branch (Fin.append xp e))
        (tgVB L0 i j T nb na ι I (Fin.append xp e)))) ∈ I.Ext
    rw [tgStage1_branch, tgSysC_append, tgVB_eq]
    exact hA

/-- The graph of the system. -/
def tgGraph : RegularGraph (p + 4) ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)) :=
  RegularGraph.restrict (tgG2 L0 i j T nb na ι I) L.arguments.base L.arguments.base_open
    (tg_base_sub L0 i j T nb na ι I)

/-- The auxiliary block of a graph point. -/
def tgExtra (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb)
    (w : Space (na + 1)) : Space ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)) :=
  Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) v) w

theorem tgExtra_eta (w : Space ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))) :
    w = tgExtra L0 i j nb na (blk1 _ _ (blk1 _ _ (blk1 _ nb (blk1 _ (na + 1) w))))
      (blk2 _ _ (blk1 _ _ (blk1 _ nb (blk1 _ (na + 1) w)))) (blk2 _ 4 (blk1 _ nb (blk1 _ (na + 1) w)))
      (blk2 _ nb (blk1 _ (na + 1) w)) (blk2 _ (na + 1) w) := by
  unfold tgExtra
  rw [blk_append_eq, blk_append_eq, blk_append_eq, blk_append_eq]

theorem tgG2_equation (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb)
    (w : Space (na + 1)) :
    (tgG2 L0 i j T nb na ι I).equation
        (Fin.append (Fin.append xp e) (tgExtra L0 i j nb na bi bj lg v w)) =
      Fin.append (Fin.append (Fin.append (Fin.append
        ((L0.chart i).graph.equation (Fin.append (tgChL L0 ι (Fin.append xp e)) bi))
        ((L0.chart j).graph.equation (Fin.append (tgChR L0 ι (Fin.append xp e)) bj)))
        (fun t => stagePhi (T.kind t) (lg t) - Fin.append bi bj (T.slot t)))
        (fun q => v q - (I.ψB q).eval (tgPt L0 i j p nb na xp e bi bj lg 0 0)))
        (fun q => w q - (I.ψE q).eval (tgPt L0 i j p nb na xp e bi bj lg v 0)) := by
  simp only [tgG2, tgStage2, tgStageB, RegularGraph.stage, tgStage1, tgChartsProd,
    RegularGraph.prod, RegularGraph.pullback, tgExtra, stageOld_append, stageNew_append,
    RegularGraph.prodIn1_append, RegularGraph.prodIn2_append, stagePhi, tgTieB, tgTieC,
    tgSysB_append, tgSysC_append, tgTie, blk2_append]
  erw [RegularGraph.pullIn_append, RegularGraph.pullIn_append]

end Hilbert16.BoxKernels
