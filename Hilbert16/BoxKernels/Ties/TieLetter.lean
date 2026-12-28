import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.BoxKernels.Ties.TieSys
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LitSystem
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortDom
/-!
# Letter expression data over a general letter base

The finite expression data of a letter system with explicit auxiliary,
argument and output ties over a general letter base, built from its
letter-specific inputs.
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

theorem tgEq_regular (z : Space (tgDim L0 i j p nb na))
    (hz : z ∈ tgDom L0 i j T nb na ι I) (jr : Fin (1 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)))) :
    (tgEq L0 i j T nb na ι I jr).RegularAt z := by
  refine Fin.addCases (fun t => ?_) (fun r => ?_) jr
  · simp only [tgEq, Fin.append_left]
    exact I.T0_reg z hz.2.2.1 hz.2.2.2
  · simp only [tgEq, Fin.append_right]
    refine Fin.addCases (fun r0 => ?_) (fun q => ?_) r
    · refine Fin.addCases (fun r1 => ?_) (fun q => ?_) r0
      · refine Fin.addCases (fun r3 => ?_) (fun t => ?_) r1
        · refine Fin.addCases (fun c => ?_) (fun c => ?_) r3
          · simp only [Fin.addCases_left]
            exact (liftFree_regularAt _ _ z).mpr ((L0.chart i).equation_regular _ hz.1 c)
          · simp only [Fin.addCases_left, Fin.addCases_right]
            exact (liftFree_regularAt _ _ z).mpr ((L0.chart j).equation_regular _ hz.2.1 c)
        · simp only [Fin.addCases_left, Fin.addCases_right]
          exact ⟨tieExpr_regular _ _ _, ⟨trivial, trivial⟩⟩
      · simp only [Fin.addCases_left, Fin.addCases_right]
        exact ⟨trivial, ⟨trivial, I.ψB_reg z (I.Ext_sub hz.2.2.1) q⟩⟩
    · simp only [Fin.addCases_right]
      exact ⟨trivial, ⟨trivial, I.ψ_reg z hz.2.2.1 q⟩⟩

theorem tgEq_identity (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1))
    (hz : tgPt L0 i j p nb na xp e bi bj lg v w ∈ tgDom L0 i j T nb na ι I)
    (jr : Fin (1 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)))) :
    (tgEq L0 i j T nb na ι I jr).eval (tgPt L0 i j p nb na xp e bi bj lg v w) =
      Fin.append (fun _ : Fin 1 => w (Fin.natAdd na 0) - L.kernel.transfer (fun q => w (Fin.castAdd 1 q)))
        ((tgG2 L0 i j T nb na ι I).equation
          (Fin.append (Fin.append xp e) (tgExtra L0 i j nb na bi bj lg v w))) jr := by
  have hci := hz.1
  have hcj := hz.2.1
  rw [tgFI_read] at hci
  rw [tgFJ_read] at hcj
  rw [tgG2_equation]
  refine Fin.addCases (fun t => ?_) (fun r => ?_) jr
  · simp only [tgEq, Fin.append_left]
    exact I.T0_eval xp e bi bj lg v w hz.2.2.1 hz.2.2.2
  · simp only [tgEq, Fin.append_right]
    refine Fin.addCases (fun r0 => ?_) (fun q => ?_) r
    · refine Fin.addCases (fun r1 => ?_) (fun q => ?_) r0
      · refine Fin.addCases (fun r3 => ?_) (fun t => ?_) r1
        · refine Fin.addCases (fun c => ?_) (fun c => ?_) r3
          · simp only [Fin.addCases_left, Fin.append_left]
            rw [liftFree_eval, tgFI_read]
            exact (congrFun (((L0.chart i).equations _ hci).symm.trans
              ((L0.chart i).equation_identity _ hci)) c).symm
          · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
            rw [liftFree_eval, tgFJ_read]
            exact (congrFun (((L0.chart j).equations _ hcj).symm.trans
              ((L0.chart j).equation_identity _ hcj)) c).symm
        · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
            TerminalExpression.eval, tieExpr_eval, tgPt_tie, tgSlotSys_read]
          ring
      · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
          TerminalExpression.eval, tgPt_b]
        rw [I.ψB_inv xp e bi bj lg v w 0 0 q]
        ring
    · simp only [Fin.addCases_right, Fin.append_right, TerminalExpression.eval, tgPt_s2]
      rw [I.ψ_inv xp e bi bj lg v w 0 q]
      ring

/-- The margin index of the system. -/
abbrev tgMI : Type :=
  Fin (L0.chart i).system.marginCount ⊕ Fin (L0.chart j).system.marginCount ⊕ Fin I.mCount ⊕
    Fin I.aCount

/-- The margins of the system. -/
def tgM : tgMI L0 i j T nb na ι I → TerminalExpression I.Qc
  | .inl c => liftFree (tgFI L0 i j nb na ι) ((L0.chart i).margin c)
  | .inr (.inl c) => liftFree (tgFJ L0 i j nb na ι) ((L0.chart j).margin c)
  | .inr (.inr (.inl q)) => I.m q
  | .inr (.inr (.inr q)) => I.am q

theorem tgM_regular (z : Space (tgDim L0 i j p nb na))
    (hz : z ∈ tgDom L0 i j T nb na ι I) (m : tgMI L0 i j T nb na ι I) : (tgM L0 i j T nb na ι I m).RegularAt z := by
  rcases m with c | c | q | q
  · exact (liftFree_regularAt _ _ z).mpr ((L0.chart i).margin_regular _ hz.1 c)
  · exact (liftFree_regularAt _ _ z).mpr ((L0.chart j).margin_regular _ hz.2.1 c)
  · exact I.m_reg z hz.2.2.1 q
  · exact I.am_reg z hz.2.2.2 q

theorem tgM_pos (z : Space (tgDim L0 i j p nb na))
    (hz : z ∈ tgDom L0 i j T nb na ι I) (m : tgMI L0 i j T nb na ι I) : 0 < (tgM L0 i j T nb na ι I m).eval z := by
  rcases m with c | c | q | q
  · show 0 < (liftFree (tgFI L0 i j nb na ι) ((L0.chart i).margin c)).eval z
    rw [liftFree_eval, ← (L0.chart i).margin_identity _ hz.1 c]
    exact (L0.chart i).system.margin_positive _ hz.1 c
  · show 0 < (liftFree (tgFJ L0 i j nb na ι) ((L0.chart j).margin c)).eval z
    rw [liftFree_eval, ← (L0.chart j).margin_identity _ hz.2.1 c]
    exact (L0.chart j).system.margin_positive _ hz.2.1 c
  · exact I.m_pos z hz.2.2.1 q
  · exact I.am_pos z hz.2.2.2 q

theorem tgDom_complete (zs : ℕ → Space (tgDim L0 i j p nb na))
    (b : Space (tgDim L0 i j p nb na))
    (hzs : ∀ n, zs n ∈ tgDom L0 i j T nb na ι I) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ m, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (tgM L0 i j T nb na ι I m).eval (zs n)) :
    b ∈ tgDom L0 i j T nb na ι I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (L0.chart i).system.positive_margin_complete (fun n c => zs n (tgFI L0 i j nb na ι c))
      (fun c => b (tgFI L0 i j nb na ι c)) (fun n => (hzs n).1)
      (((selL_continuous (tgFI L0 i j nb na ι)).tendsto b).comp hlim) fun c => ?_
    obtain ⟨c0, hc0, h⟩ := hm (.inl c)
    refine ⟨c0, hc0, fun n => ?_⟩
    have h' := h n
    simp only [tgM, liftFree_eval] at h'
    rw [(L0.chart i).margin_identity _ (hzs n).1 c]
    exact h'
  · refine (L0.chart j).system.positive_margin_complete (fun n c => zs n (tgFJ L0 i j nb na ι c))
      (fun c => b (tgFJ L0 i j nb na ι c)) (fun n => (hzs n).2.1)
      (((selL_continuous (tgFJ L0 i j nb na ι)).tendsto b).comp hlim) fun c => ?_
    obtain ⟨c0, hc0, h⟩ := hm (.inr (.inl c))
    refine ⟨c0, hc0, fun n => ?_⟩
    have h' := h n
    simp only [tgM, liftFree_eval] at h'
    rw [(L0.chart j).margin_identity _ (hzs n).2.1 c]
    exact h'
  · exact I.complete zs b (fun n => (hzs n).2.2.1) hlim (fun q => hm (.inr (.inr (.inl q))))
  · exact I.am_complete zs b (fun n => (hzs n).2.2.2) hlim (fun q => hm (.inr (.inr (.inr q))))

theorem tgDom_graph (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1))
    (hz : tgPt L0 i j p nb na xp e bi bj lg v w ∈ tgDom L0 i j T nb na ι I) :
    Fin.append (Fin.append xp e) (tgExtra L0 i j nb na bi bj lg v w) ∈
      (tgG2 L0 i j T nb na ι I).ambient := by
  have hci := hz.1
  have hcj := hz.2.1
  rw [tgFI_read] at hci
  rw [tgFJ_read] at hcj
  have hA := (L0.chart i).domain_graph _ hci
  have hB := (L0.chart j).domain_graph _ hcj
  show stageOld _ _ (na + 1) (Fin.append (Fin.append xp e)
    (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) v) w)) ∈
      (tgStageB L0 i j T nb na ι I.ExtB I.ExtB_open I.ψB I.ψB_reg).ambient ∩
        tgSysC L0 i j nb na ⁻¹' I.Ext
  rw [stageOld_append]
  refine ⟨?_, ?_⟩
  · show stageOld _ _ nb (Fin.append (Fin.append xp e) (Fin.append (Fin.append (Fin.append bi bj) lg) v)) ∈
      (tgStage1 L0 i j T ι).ambient ∩ tgSysB L0 i j nb na ⁻¹' I.ExtB
    rw [stageOld_append]
    refine ⟨?_, ?_⟩
    · show stageOld _ _ 4 (Fin.append (Fin.append xp e) (Fin.append (Fin.append bi bj) lg)) ∈
        (tgChartsProd L0 i j ι).ambient ∩ univ
      rw [stageOld_append]
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · show RegularGraph.pullIn (tgChL L0 ι) (RegularGraph.prodIn1 _ _ _
          (Fin.append (Fin.append xp e) (Fin.append bi bj))) ∈ (L0.chart i).graph.ambient
        rw [RegularGraph.prodIn1_append]
        erw [RegularGraph.pullIn_append]
        exact hA
      · show RegularGraph.pullIn (tgChR L0 ι) (RegularGraph.prodIn2 _ _ _
          (Fin.append (Fin.append xp e) (Fin.append bi bj))) ∈ (L0.chart j).graph.ambient
        rw [RegularGraph.prodIn2_append]
        erw [RegularGraph.pullIn_append]
        exact hB
    · show tgSysB L0 i j nb na (Fin.append (Fin.append xp e) (Fin.append (Fin.append bi bj) lg)) ∈ I.ExtB
      rw [tgSysB_append]
      exact I.ExtB_inv xp e bi bj lg v w 0 0 (I.Ext_sub hz.2.2.1)
  · show tgSysC L0 i j nb na (Fin.append (Fin.append xp e)
      (Fin.append (Fin.append (Fin.append bi bj) lg) v)) ∈ I.Ext
    rw [tgSysC_append]
    exact I.Ext_inv xp e bi bj lg v w 0 hz.2.2.1

theorem tgGraph_points (xp : Space p) (e : Space 4)
    (hx : Fin.append xp e ∈ L.arguments.base) :
    Fin.append xp (Fin.append e ((tgG2 L0 i j T nb na ι I).branch (Fin.append xp e))) ∈
      tgDom L0 i j T nb na ι I := by
  have hb := I.base_charts _ hx
  rw [tgG2_branch, tgStage1_branch, tgVB_eq, tgSysC_append]
  show tgPt L0 i j p nb na xp e (tgBI L0 i ι (Fin.append xp e)) (tgBJ L0 j ι (Fin.append xp e))
    (tgLgv L0 i j T ι (Fin.append xp e)) _ _ ∈ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (fun c => tgPt L0 i j p nb na xp e _ _ _ _ _ (tgFI L0 i j nb na ι c)) ∈ _
    rw [tgFI_read]
    exact (L0.chart i).graph_points _ hb.1
  · show (fun c => tgPt L0 i j p nb na xp e _ _ _ _ _ (tgFJ L0 i j nb na ι c)) ∈ _
    rw [tgFJ_read]
    exact (L0.chart j).graph_points _ hb.2.1
  · exact I.Ext_inv xp e _ _ _ _ 0 _ (I.act_ext xp e hx)
  · exact I.act_adm xp e hx

/-- The finite expression data of the letter. -/
def tgData : LetterExprData L where
  auxiliary := (((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)
  graph := tgGraph L0 i j T nb na ι I
  base := rfl
  argumentSlot := ⟨fun q => Fin.natAdd _ (Fin.castAdd 1 q), fun q q' h => by
    simpa [Fin.ext_iff] using h⟩
  outputSlot := Fin.natAdd (((L0.aux i + L0.aux j) + 4) + nb) (Fin.natAdd na 0)
  argument_identity := by
    intro x hx
    rw [← blk_append_eq x] at hx ⊢
    funext q
    show (tgG2 L0 i j T nb na ι I).branch _ (Fin.natAdd _ (Fin.castAdd 1 q)) = _
    rw [tgG2_branch, Fin.append_right, tgStage1_branch, tgVB_eq, tgSysC_append]
    exact I.arg_id _ _ hx q
  output_identity := by
    intro x hx
    rw [← blk_append_eq x] at hx ⊢
    show (tgG2 L0 i j T nb na ι I).branch _ (Fin.natAdd _ (Fin.natAdd na 0)) = _
    rw [tgG2_branch, Fin.append_right, tgStage1_branch, tgVB_eq, tgSysC_append]
    exact I.out_id _ _ hx
  callCount := I.cc
  call := I.Qc
  domain := tgDom L0 i j T nb na ι I
  domain_open := tgDom_open L0 i j T nb na ι I
  equation := tgEq L0 i j T nb na ι I
  equation_regular := fun z hz jr => tgEq_regular L0 i j T nb na ι I z hz jr
  equation_identity := by
    intro parameter endpoint extra hz jr
    obtain ⟨bi, bj, lg, v, w, rfl⟩ : ∃ bi bj lg v w, extra = tgExtra L0 i j nb na bi bj lg v w :=
      ⟨_, _, _, _, _, tgExtra_eta L0 i j nb na extra⟩
    refine (tgEq_identity L0 i j T nb na ι I parameter endpoint bi bj lg v w hz jr).trans ?_
    have e1 : (fun _ : Fin 1 => w (Fin.natAdd na 0) - L.kernel.transfer (fun q => w (Fin.castAdd 1 q))) =
        fun _ => tgExtra L0 i j nb na bi bj lg v w
            (Fin.natAdd (((L0.aux i + L0.aux j) + 4) + nb) (Fin.natAdd na 0)) -
          L.kernel.transfer (fun q => tgExtra L0 i j nb na bi bj lg v w
            (Fin.natAdd (((L0.aux i + L0.aux j) + 4) + nb) (Fin.castAdd 1 q))) := by
      funext t
      simp [tgExtra]
    rw [e1]
    rfl
  marginCount := Fintype.card (tgMI L0 i j T nb na ι I)
  margin := fun m => tgM L0 i j T nb na ι I ((Fintype.equivFin _).symm m)
  margin_regular := fun z hz m => tgM_regular L0 i j T nb na ι I z hz _
  margin_positive := fun z hz m => tgM_pos L0 i j T nb na ι I z hz _
  complete := by
    intro zs b hzs hlim hm
    refine tgDom_complete L0 i j T nb na ι I zs b hzs hlim fun ι => ?_
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    exact ⟨c, hc, fun n => by simpa using h n⟩
  domain_graph := by
    intro parameter endpoint extra hz
    obtain ⟨bi, bj, lg, v, w, rfl⟩ : ∃ bi bj lg v w, extra = tgExtra L0 i j nb na bi bj lg v w :=
      ⟨_, _, _, _, _, tgExtra_eta L0 i j nb na extra⟩
    exact tgDom_graph L0 i j T nb na ι I parameter endpoint bi bj lg v w hz
  kernel_admissible := by
    intro parameter endpoint extra hz
    obtain ⟨bi, bj, lg, v, w, rfl⟩ : ∃ bi bj lg v w, extra = tgExtra L0 i j nb na bi bj lg v w :=
      ⟨_, _, _, _, _, tgExtra_eta L0 i j nb na extra⟩
    have h := I.kernel_adm parameter endpoint bi bj lg v w hz.2.2.2
    convert h using 2
    exact Fin.append_right _ _ _
  graph_points := fun parameter endpoint hx =>
    tgGraph_points L0 i j T nb na ι I parameter endpoint hx

/-- The terminal letter system of the letter. -/
def tgSystem : TerminalLetterSystem L := (tgData L0 i j T nb na ι I).toSystem

#print axioms tgSystem

end Hilbert16.BoxKernels
