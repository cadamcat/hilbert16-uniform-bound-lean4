import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGSys
import Hilbert16.TerminalAnnuli.LMData
import Hilbert16.TerminalAnnuli.LMGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortDom
import Hilbert16.TerminalAnnuli.ShortGraph
/-!
# Assembly of letter systems with three auxiliary stages

The rows of the system: the kernel row, the relabeled chart rows, the
logarithmic tie rows, the rows of the three auxiliary stages and the
argument and output tie rows; its domain and staged graph.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {p : ℕ} (nb nc nd na : ℕ) (ι : Fin L0.paramCount → Fin p)
variable {L : TerminalPresentation (p + 4) na}
variable (I : LMInput L0 hu i j nb nc nd na ι L)

local notation "AX" => (L0.aux i + L0.aux j) + 4

/-- The tied chart slot of a logarithmic tie, as a system coordinate. -/
def lmSlotSys : Fin 4 → Fin (lmDim L0 i j p nb nc nd na) :=
  ![lmCL L0 i j p nb nc nd na (L0.slotA hu.T i), lmCL L0 i j p nb nc nd na (L0.slotB hu.T i),
    lmCR L0 i j p nb nc nd na (L0.slotA hu.T j), lmCR L0 i j p nb nc nd na (L0.slotB hu.T j)]

theorem lmSlotSys_read (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (vb : Space nb)
    (vc : Space nc) (vd : Space nd) (w : Space (na + 1)) (t : Fin 4) :
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w (lmSlotSys L0 hu i j nb nc nd na t) =
      Fin.append bi bj (shortSlot L0 hu i j t) := by
  fin_cases t <;> simp [lmSlotSys, shortSlot]

/-- The rows of the system. -/
def lmEq : Fin (1 + ((((AX + nb) + nc) + nd) + (na + 1))) → TerminalExpression I.Qc :=
  Fin.append (fun _ : Fin 1 => I.T0)
    (Fin.addCases (Fin.addCases (Fin.addCases (Fin.addCases (Fin.addCases (Fin.addCases
      (fun c => liftFree (lmFI L0 i j nb nc nd na ι) ((L0.chart i).equation c))
      (fun c => liftFree (lmFJ L0 i j nb nc nd na ι) ((L0.chart j).equation c)))
      (fun t => .add (.affineExponential 0 (supp1 (lmTieI L0 i j p nb nc nd na t) (shortCoef L0 hu t)))
        (.mul (.constant (-1)) (.coordinate (lmSlotSys L0 hu i j nb nc nd na t)))))
      (fun q => .add (.coordinate (lmB L0 i j p nb nc nd na q)) (.mul (.constant (-1)) (I.ψB q))))
      (fun q => .add (.coordinate (lmC L0 i j p nb nc nd na q)) (.mul (.constant (-1)) (I.ψC q))))
      (fun q => .add (.coordinate (lmD L0 i j p nb nc nd na q)) (.mul (.constant (-1)) (I.ψD q))))
      (fun q => .add (.coordinate (lmS2 L0 i j p nb nc nd na q)) (.mul (.constant (-1)) (I.ψE q))))

/-- The domain of the system. -/
def lmDom : Set (Space (lmDim L0 i j p nb nc nd na)) :=
  {z | (fun c => z (lmFI L0 i j nb nc nd na ι c)) ∈ (L0.chart i).system.domain ∧
    (fun c => z (lmFJ L0 i j nb nc nd na ι c)) ∈ (L0.chart j).system.domain ∧ z ∈ I.Ext ∧
      z ∈ I.Adm}

theorem lmDom_open : IsOpen (lmDom L0 hu i j nb nc nd na ι I) := by
  have h1 := (L0.chart i).system.domain_open.preimage
    (selL_continuous (lmFI L0 i j nb nc nd na ι))
  have h2 := (L0.chart j).system.domain_open.preimage
    (selL_continuous (lmFJ L0 i j nb nc nd na ι))
  exact h1.inter (h2.inter (I.Ext_open.inter I.Adm_open))

/-- The staged graph of the input. -/
abbrev lmG2 : RegularGraph (p + 4) ((((AX + nb) + nc) + nd) + (na + 1)) :=
  lmStage2 L0 hu i j nb nc nd na ι I.ExtB I.ExtB_open I.ExtC I.ExtC_open I.ExtD I.ExtD_open
    I.Ext I.Ext_open I.ψB I.ψC I.ψD I.ψE I.ψB_reg I.ψC_reg I.ψD_reg I.ψ_reg

/-- The stage values at a base point. -/
def lmVB (x : Space (p + 4)) : Space nb := fun q =>
  (I.ψB q).eval (lmSysB L0 i j nb nc nd na (Fin.append x ((lgStage1 L0 hu i j ι).branch x)))

def lmVC (x : Space (p + 4)) : Space nc := fun q =>
  (I.ψC q).eval (lmSysC L0 i j nb nc nd na (Fin.append x
    (Fin.append ((lgStage1 L0 hu i j ι).branch x) (lmVB L0 hu i j nb nc nd na ι I x))))

def lmVD (x : Space (p + 4)) : Space nd := fun q =>
  (I.ψD q).eval (lmSysD L0 i j nb nc nd na (Fin.append x
    (Fin.append (Fin.append ((lgStage1 L0 hu i j ι).branch x) (lmVB L0 hu i j nb nc nd na ι I x))
      (lmVC L0 hu i j nb nc nd na ι I x))))

def lmVE (x : Space (p + 4)) : Space (na + 1) := fun q =>
  (I.ψE q).eval (lmSysE L0 i j nb nc nd na (Fin.append x
    (Fin.append (Fin.append (Fin.append ((lgStage1 L0 hu i j ι).branch x)
      (lmVB L0 hu i j nb nc nd na ι I x)) (lmVC L0 hu i j nb nc nd na ι I x))
      (lmVD L0 hu i j nb nc nd na ι I x))))

theorem lmG2_branch (x : Space (p + 4)) :
    (lmG2 L0 hu i j nb nc nd na ι I).branch x =
      Fin.append (Fin.append (Fin.append (Fin.append ((lgStage1 L0 hu i j ι).branch x)
        (lmVB L0 hu i j nb nc nd na ι I x)) (lmVC L0 hu i j nb nc nd na ι I x))
        (lmVD L0 hu i j nb nc nd na ι I x)) (lmVE L0 hu i j nb nc nd na ι I x) := rfl

section Vals

variable (xp : Space p) (e : Space 4)

local notation "BI" => lgBI L0 i ι (Fin.append xp e)
local notation "BJ" => lgBJ L0 j ι (Fin.append xp e)
local notation "LG" => lgLgv L0 hu i j ι (Fin.append xp e)

theorem lmVB_eq : lmVB L0 hu i j nb nc nd na ι I (Fin.append xp e) =
    fun q => (I.ψB q).eval (lmPt L0 i j p nb nc nd na xp e BI BJ LG 0 0 0 0) := by
  funext q
  simp only [lmVB, lgStage1_branch, lmSysB_append]

theorem lmVC_eq : lmVC L0 hu i j nb nc nd na ι I (Fin.append xp e) =
    fun q => (I.ψC q).eval (lmPt L0 i j p nb nc nd na xp e BI BJ LG
      (lmVB L0 hu i j nb nc nd na ι I (Fin.append xp e)) 0 0 0) := by
  funext q
  simp only [lmVC, lgStage1_branch, lmSysC_append]

theorem lmVD_eq : lmVD L0 hu i j nb nc nd na ι I (Fin.append xp e) =
    fun q => (I.ψD q).eval (lmPt L0 i j p nb nc nd na xp e BI BJ LG
      (lmVB L0 hu i j nb nc nd na ι I (Fin.append xp e))
      (lmVC L0 hu i j nb nc nd na ι I (Fin.append xp e)) 0 0) := by
  funext q
  simp only [lmVD, lgStage1_branch, lmSysD_append]

theorem lmVE_eq : lmVE L0 hu i j nb nc nd na ι I (Fin.append xp e) =
    fun q => (I.ψE q).eval (lmPt L0 i j p nb nc nd na xp e BI BJ LG
      (lmVB L0 hu i j nb nc nd na ι I (Fin.append xp e))
      (lmVC L0 hu i j nb nc nd na ι I (Fin.append xp e))
      (lmVD L0 hu i j nb nc nd na ι I (Fin.append xp e)) 0) := by
  funext q
  simp only [lmVE, lgStage1_branch, lmSysE_append]

end Vals

theorem lm_base_sub : L.arguments.base ⊆ (lmG2 L0 hu i j nb nc nd na ι I).base := by
  intro x hx
  have hb := I.base_charts x hx
  rw [← blk_append_eq x] at hx hb ⊢
  set xp := blk1 p 4 x
  set e := blk2 p 4 x
  obtain ⟨t0, t1, t2, t3⟩ := lgTie_val L0 hu i j (Fin.append xp e)
    (lgBI L0 i ι (Fin.append xp e)) (lgBJ L0 j ι (Fin.append xp e))
  have hA := I.act_ext xp e hx
  have hAD := I.subE hA
  have hAC := I.subD hAD
  have hAB := I.subC hAC
  refine ⟨⟨⟨⟨⟨⟨hb.1.1, hb.2.1⟩, trivial, ?_⟩, ?_, fun _ => trivial⟩, ?_, fun _ => trivial⟩, ?_,
    fun _ => trivial⟩, ?_, fun _ => trivial⟩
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
  · show lmSysB L0 i j nb nc nd na (Fin.append (Fin.append xp e)
      ((lgStage1 L0 hu i j ι).branch (Fin.append xp e))) ∈ I.ExtB
    rw [lgStage1_branch, lmSysB_append]
    exact I.ExtB_inv _ _ _ _ _ _ _ _ _ 0 0 0 0 hAB
  · show lmSysC L0 i j nb nc nd na (Fin.append (Fin.append xp e)
      (Fin.append ((lgStage1 L0 hu i j ι).branch (Fin.append xp e))
        (lmVB L0 hu i j nb nc nd na ι I (Fin.append xp e)))) ∈ I.ExtC
    rw [lgStage1_branch, lmSysC_append, lmVB_eq]
    exact I.ExtC_inv _ _ _ _ _ _ _ _ _ 0 0 0 hAC
  · show lmSysD L0 i j nb nc nd na (Fin.append (Fin.append xp e)
      (Fin.append (Fin.append ((lgStage1 L0 hu i j ι).branch (Fin.append xp e))
        (lmVB L0 hu i j nb nc nd na ι I (Fin.append xp e)))
        (lmVC L0 hu i j nb nc nd na ι I (Fin.append xp e)))) ∈ I.ExtD
    rw [lgStage1_branch, lmSysD_append, lmVB_eq, lmVC_eq, lmVB_eq]
    exact I.ExtD_inv _ _ _ _ _ _ _ _ _ 0 0 hAD
  · show lmSysE L0 i j nb nc nd na (Fin.append (Fin.append xp e)
      (Fin.append (Fin.append (Fin.append ((lgStage1 L0 hu i j ι).branch (Fin.append xp e))
        (lmVB L0 hu i j nb nc nd na ι I (Fin.append xp e)))
        (lmVC L0 hu i j nb nc nd na ι I (Fin.append xp e)))
        (lmVD L0 hu i j nb nc nd na ι I (Fin.append xp e)))) ∈ I.Ext
    rw [lgStage1_branch, lmSysE_append, lmVD_eq, lmVC_eq, lmVB_eq]
    exact hA

/-- The graph of the system. -/
def lmGraph : RegularGraph (p + 4) ((((AX + nb) + nc) + nd) + (na + 1)) :=
  RegularGraph.restrict (lmG2 L0 hu i j nb nc nd na ι I) L.arguments.base L.arguments.base_open
    (lm_base_sub L0 hu i j nb nc nd na ι I)

/-- The auxiliary block of a graph point. -/
def lmExtra (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (vb : Space nb)
    (vc : Space nc) (vd : Space nd) (w : Space (na + 1)) :
    Space ((((AX + nb) + nc) + nd) + (na + 1)) :=
  Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) vb) vc) vd) w

theorem lmExtra_eta (w : Space ((((AX + nb) + nc) + nd) + (na + 1))) :
    ∃ bi bj lg vb vc vd w', w = lmExtra L0 i j nb nc nd na bi bj lg vb vc vd w' := by
  refine ⟨blk1 _ _ (blk1 _ _ (blk1 _ nb (blk1 _ nc (blk1 _ nd (blk1 _ (na + 1) w))))),
    blk2 _ _ (blk1 _ _ (blk1 _ nb (blk1 _ nc (blk1 _ nd (blk1 _ (na + 1) w))))),
    blk2 _ 4 (blk1 _ nb (blk1 _ nc (blk1 _ nd (blk1 _ (na + 1) w)))),
    blk2 _ nb (blk1 _ nc (blk1 _ nd (blk1 _ (na + 1) w))),
    blk2 _ nc (blk1 _ nd (blk1 _ (na + 1) w)), blk2 _ nd (blk1 _ (na + 1) w),
    blk2 _ (na + 1) w, ?_⟩
  unfold lmExtra
  rw [blk_append_eq, blk_append_eq, blk_append_eq, blk_append_eq, blk_append_eq, blk_append_eq]

theorem lmG2_equation (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (vb : Space nb)
    (vc : Space nc) (vd : Space nd) (w : Space (na + 1)) :
    (lmG2 L0 hu i j nb nc nd na ι I).equation
        (Fin.append (Fin.append xp e) (lmExtra L0 i j nb nc nd na bi bj lg vb vc vd w)) =
      Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (Fin.append
        ((L0.chart i).graph.equation (Fin.append (lgChL L0 ι (Fin.append xp e)) bi))
        ((L0.chart j).graph.equation (Fin.append (lgChR L0 ι (Fin.append xp e)) bj)))
        (fun t => Real.exp (shortCoef L0 hu t * lg t) - Fin.append bi bj (shortSlot L0 hu i j t)))
        (fun q => vb q - (I.ψB q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg 0 0 0 0)))
        (fun q => vc q - (I.ψC q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb 0 0 0)))
        (fun q => vd q - (I.ψD q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc 0 0)))
        (fun q => w q - (I.ψE q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd 0)) := by
  simp only [lmG2, lmStage2, lmStageD, lmStageC, lmStageB, RegularGraph.stage, lgStage1,
    lgChartsProd, RegularGraph.prod, RegularGraph.pullback, lmExtra, stageOld_append,
    stageNew_append, RegularGraph.prodIn1_append, RegularGraph.prodIn2_append, stagePhi,
    lmTieB, lmTieC, lmTieD, lmTieE, lmSysB_append, lmSysC_append, lmSysD_append,
    lmSysE_append, lgTie, blk2_append]
  erw [RegularGraph.pullIn_append, RegularGraph.pullIn_append]

end Hilbert16.TerminalAnnuli
