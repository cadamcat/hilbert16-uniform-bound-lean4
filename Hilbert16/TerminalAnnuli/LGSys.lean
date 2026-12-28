import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGData
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LiteralCharts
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

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {p : ℕ} (nb na : ℕ) (ι : Fin L0.paramCount → Fin p)
variable {L : TerminalPresentation (p + 4) na}
variable (I : LGInput L0 hu i j nb na ι L)

/-- The tied chart slot of a logarithmic tie, as a system coordinate. -/
def lgSlotSys : Fin 4 → Fin (lgDim L0 i j p nb na) :=
  ![lgCL L0 i j p nb na (L0.slotA hu.T i), lgCL L0 i j p nb na (L0.slotB hu.T i),
    lgCR L0 i j p nb na (L0.slotA hu.T j), lgCR L0 i j p nb na (L0.slotB hu.T j)]

theorem lgSlotSys_read (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb)
    (w : Space (na + 1)) (t : Fin 4) :
    lgPt L0 i j p nb na xp e bi bj lg v w (lgSlotSys L0 hu i j nb na t) =
      Fin.append bi bj (shortSlot L0 hu i j t) := by
  fin_cases t <;> simp [lgSlotSys, shortSlot]

/-- The rows of the system. -/
def lgEq : Fin (1 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))) → TerminalExpression I.Qc :=
  Fin.append (fun _ : Fin 1 => I.T0)
    (Fin.addCases (Fin.addCases (Fin.addCases (Fin.addCases
      (fun c => liftFree (lgFI L0 i j nb na ι) ((L0.chart i).equation c))
      (fun c => liftFree (lgFJ L0 i j nb na ι) ((L0.chart j).equation c)))
      (fun t => .add (.affineExponential 0 (supp1 (lgTieI L0 i j p nb na t) (shortCoef L0 hu t)))
        (.mul (.constant (-1)) (.coordinate (lgSlotSys L0 hu i j nb na t)))))
      (fun q => .add (.coordinate (lgB L0 i j p nb na q)) (.mul (.constant (-1)) (I.ψB q))))
      (fun q => .add (.coordinate (lgS2 L0 i j p nb na q)) (.mul (.constant (-1)) (I.ψE q))))

/-- The domain of the system. -/
def lgDom : Set (Space (lgDim L0 i j p nb na)) :=
  {z | (fun c => z (lgFI L0 i j nb na ι c)) ∈ (L0.chart i).system.domain ∧
    (fun c => z (lgFJ L0 i j nb na ι c)) ∈ (L0.chart j).system.domain ∧ z ∈ I.Ext ∧ z ∈ I.Adm}

theorem lgDom_open : IsOpen (lgDom L0 hu i j nb na ι I) := by
  have h1 := (L0.chart i).system.domain_open.preimage
    (selL_continuous (lgFI L0 i j nb na ι))
  have h2 := (L0.chart j).system.domain_open.preimage
    (selL_continuous (lgFJ L0 i j nb na ι))
  exact h1.inter (h2.inter (I.Ext_open.inter I.Adm_open))

/-- The staged graph of the input. -/
abbrev lgG2 : RegularGraph (p + 4) ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)) :=
  lgStage2 L0 hu i j nb na ι I.ExtB I.ExtB_open I.Ext I.Ext_open I.ψB I.ψE I.ψB_reg I.ψ_reg

/-- The auxiliary values at a first-stage graph point. -/
def lgVB (x : Space (p + 4)) : Space nb := fun q =>
  (I.ψB q).eval (lgSysB L0 i j nb na (Fin.append x ((lgStage1 L0 hu i j ι).branch x)))

theorem lgStageB_branch (x : Space (p + 4)) :
    (lgStageB L0 hu i j nb na ι I.ExtB I.ExtB_open I.ψB I.ψB_reg).branch x =
      Fin.append ((lgStage1 L0 hu i j ι).branch x) (lgVB L0 hu i j nb na ι I x) := rfl

theorem lgG2_branch (x : Space (p + 4)) :
    (lgG2 L0 hu i j nb na ι I).branch x =
      Fin.append (Fin.append ((lgStage1 L0 hu i j ι).branch x) (lgVB L0 hu i j nb na ι I x))
        (fun q => (I.ψE q).eval (lgSysC L0 i j nb na (Fin.append x
          (Fin.append ((lgStage1 L0 hu i j ι).branch x) (lgVB L0 hu i j nb na ι I x))))) := rfl

theorem lgVB_eq (xp : Space p) (e : Space 4) :
    lgVB L0 hu i j nb na ι I (Fin.append xp e) = fun q => (I.ψB q).eval (lgPt L0 i j p nb na xp e
      (lgBI L0 i ι (Fin.append xp e)) (lgBJ L0 j ι (Fin.append xp e))
      (lgLgv L0 hu i j ι (Fin.append xp e)) 0 0) := by
  funext q
  simp only [lgVB, lgStage1_branch, lgSysB_append]

theorem lg_base_sub : L.arguments.base ⊆ (lgG2 L0 hu i j nb na ι I).base := by
  intro x hx
  have hb := I.base_charts x hx
  rw [← blk_append_eq x] at hx hb ⊢
  set xp := blk1 p 4 x
  set e := blk2 p 4 x
  obtain ⟨t0, t1, t2, t3⟩ := lgTie_val L0 hu i j (Fin.append xp e)
    (lgBI L0 i ι (Fin.append xp e)) (lgBJ L0 j ι (Fin.append xp e))
  have hA := I.act_ext xp e hx
  refine ⟨⟨⟨⟨hb.1.1, hb.2.1⟩, trivial, ?_⟩, ?_, fun _ => trivial⟩, ?_, fun _ => trivial⟩
  · intro t
    show 0 < lgTie L0 hu i j t (Fin.append (Fin.append xp e)
      (Fin.append (lgBI L0 i ι (Fin.append xp e)) (lgBJ L0 j ι (Fin.append xp e))))
    fin_cases t
    · show 0 < lgTie L0 hu i j 0 _
      rw [t0]
      exact L0.slotA_pos hu.T _ _ hb.1
    · show 0 < lgTie L0 hu i j 1 _
      rw [t1]
      exact L0.slotB_pos hu.T _ _ hb.1
    · show 0 < lgTie L0 hu i j 2 _
      rw [t2]
      exact L0.slotA_pos hu.T _ _ hb.2
    · show 0 < lgTie L0 hu i j 3 _
      rw [t3]
      exact L0.slotB_pos hu.T _ _ hb.2
  · show lgSysB L0 i j nb na (Fin.append (Fin.append xp e)
      ((lgStage1 L0 hu i j ι).branch (Fin.append xp e))) ∈ I.ExtB
    rw [lgStage1_branch, lgSysB_append]
    exact I.ExtB_inv _ _ _ _ _ _ 0 0 0 (I.Ext_sub hA)
  · show lgSysC L0 i j nb na (Fin.append (Fin.append xp e)
      (Fin.append ((lgStage1 L0 hu i j ι).branch (Fin.append xp e))
        (lgVB L0 hu i j nb na ι I (Fin.append xp e)))) ∈ I.Ext
    rw [lgStage1_branch, lgSysC_append, lgVB_eq]
    exact hA

/-- The graph of the system. -/
def lgGraph : RegularGraph (p + 4) ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)) :=
  RegularGraph.restrict (lgG2 L0 hu i j nb na ι I) L.arguments.base L.arguments.base_open
    (lg_base_sub L0 hu i j nb na ι I)

/-- The auxiliary block of a graph point. -/
def lgExtra (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb)
    (w : Space (na + 1)) : Space ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)) :=
  Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) v) w

theorem lgExtra_eta (w : Space ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))) :
    w = lgExtra L0 i j nb na (blk1 _ _ (blk1 _ _ (blk1 _ nb (blk1 _ (na + 1) w))))
      (blk2 _ _ (blk1 _ _ (blk1 _ nb (blk1 _ (na + 1) w)))) (blk2 _ 4 (blk1 _ nb (blk1 _ (na + 1) w)))
      (blk2 _ nb (blk1 _ (na + 1) w)) (blk2 _ (na + 1) w) := by
  unfold lgExtra
  rw [blk_append_eq, blk_append_eq, blk_append_eq, blk_append_eq]

theorem lgG2_equation (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb)
    (w : Space (na + 1)) :
    (lgG2 L0 hu i j nb na ι I).equation
        (Fin.append (Fin.append xp e) (lgExtra L0 i j nb na bi bj lg v w)) =
      Fin.append (Fin.append (Fin.append (Fin.append
        ((L0.chart i).graph.equation (Fin.append (lgChL L0 ι (Fin.append xp e)) bi))
        ((L0.chart j).graph.equation (Fin.append (lgChR L0 ι (Fin.append xp e)) bj)))
        (fun t => Real.exp (shortCoef L0 hu t * lg t) - Fin.append bi bj (shortSlot L0 hu i j t)))
        (fun q => v q - (I.ψB q).eval (lgPt L0 i j p nb na xp e bi bj lg 0 0)))
        (fun q => w q - (I.ψE q).eval (lgPt L0 i j p nb na xp e bi bj lg v 0)) := by
  simp only [lgG2, lgStage2, lgStageB, RegularGraph.stage, lgStage1, lgChartsProd,
    RegularGraph.prod, RegularGraph.pullback, lgExtra, stageOld_append, stageNew_append,
    RegularGraph.prodIn1_append, RegularGraph.prodIn2_append, stagePhi, lgTieB, lgTieC,
    lgSysB_append, lgSysC_append, lgTie, blk2_append]
  erw [RegularGraph.pullIn_append, RegularGraph.pullIn_append]

end Hilbert16.TerminalAnnuli
