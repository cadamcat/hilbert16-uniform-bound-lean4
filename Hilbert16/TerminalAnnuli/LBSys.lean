import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LBData
import Hilbert16.TerminalAnnuli.LBGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortAct
import Hilbert16.TerminalAnnuli.ShortDom
import Hilbert16.TerminalAnnuli.ShortGraph
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Assembly of letter systems with explicit ties

The rows of a letter system with explicit ties: the kernel row, the
relabeled chart rows, the logarithmic tie rows, the auxiliary tie rows and
the argument and output tie rows; its domain and staged graph.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {r k : ℕ} (nb na : ℕ)
variable {L : TerminalPresentation (shortPDim L0 hu (k := k) (r := r) + 4) na}
variable (I : LBInput L0 hu i j nb na L)

/-- The tied chart slot of a logarithmic tie, as a system coordinate. -/
def lbSlotSys : Fin 4 → Fin (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  ![lbCL L0 hu i j nb na (L0.slotA hu.T i), lbCL L0 hu i j nb na (L0.slotB hu.T i),
    lbCR L0 hu i j nb na (L0.slotA hu.T j), lbCR L0 hu i j nb na (L0.slotB hu.T j)]

theorem lbSlotSys_read (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb)
    (w : Space (na + 1)) (t : Fin 4) :
    lbPt L0 hu i j nb na xp e bi bj lg v w (lbSlotSys L0 hu i j nb na t) =
      Fin.append bi bj (shortSlot L0 hu i j t) := by
  fin_cases t <;> simp [lbSlotSys, shortSlot]

/-- The rows of the system. -/
def lbEq : Fin (1 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))) → TerminalExpression I.Qc :=
  Fin.append (fun _ : Fin 1 => I.T0)
    (Fin.addCases (Fin.addCases (Fin.addCases (Fin.addCases
      (fun c => liftFree (lbFI L0 hu i j nb na) ((L0.chart i).equation c))
      (fun c => liftFree (lbFJ L0 hu i j nb na) ((L0.chart j).equation c)))
      (fun t => .add (.affineExponential 0 (supp1 (lbTie L0 hu i j nb na t) (shortCoef L0 hu t)))
        (.mul (.constant (-1)) (.coordinate (lbSlotSys L0 hu i j nb na t)))))
      (fun q => .add (.coordinate (lbB L0 hu i j nb na q)) (.mul (.constant (-1)) (I.ψB q))))
      (fun q => .add (.coordinate (lbS2 L0 hu i j nb na q)) (.mul (.constant (-1)) (I.ψE q))))

/-- The domain of the system. -/
def lbDom : Set (Space (lbDim L0 hu i j nb na (k := k) (r := r))) :=
  {z | (fun c => z (lbFI L0 hu i j nb na c)) ∈ (L0.chart i).system.domain ∧
    (fun c => z (lbFJ L0 hu i j nb na c)) ∈ (L0.chart j).system.domain ∧ z ∈ I.Ext ∧ z ∈ I.Adm}

theorem lbDom_open : IsOpen (lbDom L0 hu i j nb na I) := by
  have h1 := (L0.chart i).system.domain_open.preimage
    (selL_continuous (lbFI L0 hu i j nb na (k := k) (r := r)))
  have h2 := (L0.chart j).system.domain_open.preimage
    (selL_continuous (lbFJ L0 hu i j nb na (k := k) (r := r)))
  exact h1.inter (h2.inter (I.Ext_open.inter I.Adm_open))

/-- The staged graph of the input. -/
abbrev lbG2 : RegularGraph (shortPDim L0 hu (k := k) (r := r) + 4)
    ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)) :=
  lbStage2 L0 hu i j nb na I.Ext I.Ext_open I.ψB I.ψE I.ψB_reg I.ψ_reg

/-- The auxiliary values at a first-stage graph point. -/
def lbVB (x : Space (shortPDim L0 hu (k := k) (r := r) + 4)) : Space nb := fun q =>
  (I.ψB q).eval (lbSysB L0 hu i j nb na (Fin.append x ((shortStage1 L0 hu i j).branch x)))

theorem lbStageB_branch (x : Space (shortPDim L0 hu (k := k) (r := r) + 4)) :
    (lbStageB L0 hu i j nb na I.Ext I.Ext_open I.ψB I.ψB_reg).branch x =
      Fin.append ((shortStage1 L0 hu i j).branch x) (lbVB L0 hu i j nb na I x) := rfl

theorem lbG2_branch (x : Space (shortPDim L0 hu (k := k) (r := r) + 4)) :
    (lbG2 L0 hu i j nb na I).branch x =
      Fin.append (Fin.append ((shortStage1 L0 hu i j).branch x) (lbVB L0 hu i j nb na I x))
        (fun q => (I.ψE q).eval (lbSysC L0 hu i j nb na (Fin.append x
          (Fin.append ((shortStage1 L0 hu i j).branch x) (lbVB L0 hu i j nb na I x))))) := rfl

theorem lbVB_eq (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4) :
    lbVB L0 hu i j nb na I (Fin.append xp e) = fun q => (I.ψB q).eval (lbPt L0 hu i j nb na xp e
      (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e)) (lgv L0 hu i j (Fin.append xp e)) 0 0) := by
  funext q
  simp only [lbVB, shortStage1_branch, lbSysB_append]

theorem lb_base_sub : L.arguments.base ⊆ (lbG2 L0 hu i j nb na I).base := by
  intro x hx
  have hb := I.base_charts x hx
  rw [← blk_append_eq x] at hx hb ⊢
  set xp := blk1 (shortPDim L0 hu (k := k) (r := r)) 4 x
  set e := blk2 (shortPDim L0 hu (k := k) (r := r)) 4 x
  obtain ⟨t0, t1, t2, t3⟩ := shortTie_val L0 hu i j (Fin.append xp e)
    (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
  have hA := I.act_ext xp e hx
  refine ⟨⟨⟨⟨hb.1.1, hb.2.1⟩, trivial, ?_⟩, ?_, fun _ => trivial⟩, ?_, fun _ => trivial⟩
  · intro t
    show 0 < shortTie L0 hu i j t (Fin.append (Fin.append xp e)
      (Fin.append (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))))
    fin_cases t
    · show 0 < shortTie L0 hu i j 0 _
      rw [t0]
      exact L0.slotA_pos hu.T _ _ hb.1
    · show 0 < shortTie L0 hu i j 1 _
      rw [t1]
      exact L0.slotB_pos hu.T _ _ hb.1
    · show 0 < shortTie L0 hu i j 2 _
      rw [t2]
      exact L0.slotA_pos hu.T _ _ hb.2
    · show 0 < shortTie L0 hu i j 3 _
      rw [t3]
      exact L0.slotB_pos hu.T _ _ hb.2
  · show lbSysB L0 hu i j nb na (Fin.append (Fin.append xp e)
      ((shortStage1 L0 hu i j).branch (Fin.append xp e))) ∈ I.Ext
    rw [shortStage1_branch, lbSysB_append]
    exact hA
  · show lbSysC L0 hu i j nb na (Fin.append (Fin.append xp e)
      (Fin.append ((shortStage1 L0 hu i j).branch (Fin.append xp e))
        (lbVB L0 hu i j nb na I (Fin.append xp e)))) ∈ I.Ext
    rw [shortStage1_branch, lbSysC_append]
    exact I.Ext_inv _ _ _ _ _ 0 0 _ 0 hA

/-- The graph of the system. -/
def lbGraph : RegularGraph (shortPDim L0 hu (k := k) (r := r) + 4)
    ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)) :=
  RegularGraph.restrict (lbG2 L0 hu i j nb na I) L.arguments.base L.arguments.base_open
    (lb_base_sub L0 hu i j nb na I)

/-- The auxiliary block of a graph point. -/
def lbExtra (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb)
    (w : Space (na + 1)) : Space ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)) :=
  Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) v) w

theorem lbExtra_eta (w : Space ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))) :
    w = lbExtra L0 i j nb na (blk1 _ _ (blk1 _ _ (blk1 _ nb (blk1 _ (na + 1) w))))
      (blk2 _ _ (blk1 _ _ (blk1 _ nb (blk1 _ (na + 1) w)))) (blk2 _ 4 (blk1 _ nb (blk1 _ (na + 1) w)))
      (blk2 _ nb (blk1 _ (na + 1) w)) (blk2 _ (na + 1) w) := by
  unfold lbExtra
  rw [blk_append_eq, blk_append_eq, blk_append_eq, blk_append_eq]

theorem lbG2_equation (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb)
    (w : Space (na + 1)) :
    (lbG2 L0 hu i j nb na I).equation (Fin.append (Fin.append xp e) (lbExtra L0 i j nb na bi bj lg v w)) =
      Fin.append (Fin.append (Fin.append (Fin.append
        ((L0.chart i).graph.equation (Fin.append (piL L0 hu (Fin.append xp e)) bi))
        ((L0.chart j).graph.equation (Fin.append (piR L0 hu (Fin.append xp e)) bj)))
        (fun t => Real.exp (shortCoef L0 hu t * lg t) - Fin.append bi bj (shortSlot L0 hu i j t)))
        (fun q => v q - (I.ψB q).eval (lbPt L0 hu i j nb na xp e bi bj lg 0 0)))
        (fun q => w q - (I.ψE q).eval (lbPt L0 hu i j nb na xp e bi bj lg v 0)) := by
  simp only [lbG2, lbStage2, lbStageB, RegularGraph.stage, shortStage1, chartsProd,
    RegularGraph.prod, RegularGraph.pullback, lbExtra, stageOld_append, stageNew_append,
    RegularGraph.prodIn1_append, RegularGraph.prodIn2_append, stagePhi, lbTieB, lbTieC,
    lbSysB_append, lbSysC_append, shortTie, blk2_append]
  erw [RegularGraph.pullIn_append, RegularGraph.pullIn_append]
  rfl

end Hilbert16.TerminalAnnuli
