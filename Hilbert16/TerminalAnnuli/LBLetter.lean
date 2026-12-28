import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LBData
import Hilbert16.TerminalAnnuli.LBGraph
import Hilbert16.TerminalAnnuli.LBSys
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LitSystem
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortAct
import Hilbert16.TerminalAnnuli.ShortDom
import Hilbert16.TerminalAnnuli.ShortGraph
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Letter expression data from letter-specific inputs

The finite expression data of a letter system with explicit argument and
output ties, built from its letter-specific inputs.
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

theorem lbEq_regular (z : Space (lbDim L0 hu i j nb na (k := k) (r := r)))
    (hz : z ∈ lbDom L0 hu i j nb na I) (jr : Fin (1 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)))) :
    (lbEq L0 hu i j nb na I jr).RegularAt z := by
  refine Fin.addCases (fun t => ?_) (fun r => ?_) jr
  · simp only [lbEq, Fin.append_left]
    exact I.T0_reg z hz.2.2.1 hz.2.2.2
  · simp only [lbEq, Fin.append_right]
    refine Fin.addCases (fun r0 => ?_) (fun q => ?_) r
    · refine Fin.addCases (fun r1 => ?_) (fun q => ?_) r0
      · refine Fin.addCases (fun r3 => ?_) (fun t => ?_) r1
        · refine Fin.addCases (fun c => ?_) (fun c => ?_) r3
          · simp only [Fin.addCases_left]
            exact (liftFree_regularAt _ _ z).mpr ((L0.chart i).equation_regular _ hz.1 c)
          · simp only [Fin.addCases_left, Fin.addCases_right]
            exact (liftFree_regularAt _ _ z).mpr ((L0.chart j).equation_regular _ hz.2.1 c)
        · simp only [Fin.addCases_left, Fin.addCases_right]
          exact ⟨trivial, ⟨trivial, trivial⟩⟩
      · simp only [Fin.addCases_left, Fin.addCases_right]
        exact ⟨trivial, ⟨trivial, I.ψB_reg z hz.2.2.1 q⟩⟩
    · simp only [Fin.addCases_right]
      exact ⟨trivial, ⟨trivial, I.ψ_reg z hz.2.2.1 q⟩⟩

theorem lbEq_identity (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1))
    (hz : lbPt L0 hu i j nb na xp e bi bj lg v w ∈ lbDom L0 hu i j nb na I)
    (jr : Fin (1 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)))) :
    (lbEq L0 hu i j nb na I jr).eval (lbPt L0 hu i j nb na xp e bi bj lg v w) =
      Fin.append (fun _ : Fin 1 => w (Fin.natAdd na 0) - L.kernel.transfer (fun q => w (Fin.castAdd 1 q)))
        ((lbG2 L0 hu i j nb na I).equation
          (Fin.append (Fin.append xp e) (lbExtra L0 i j nb na bi bj lg v w))) jr := by
  have hci := hz.1
  have hcj := hz.2.1
  rw [lbFI_read] at hci
  rw [lbFJ_read] at hcj
  rw [lbG2_equation]
  refine Fin.addCases (fun t => ?_) (fun r => ?_) jr
  · simp only [lbEq, Fin.append_left]
    exact I.T0_eval xp e bi bj lg v w hz.2.2.1 hz.2.2.2
  · simp only [lbEq, Fin.append_right]
    refine Fin.addCases (fun r0 => ?_) (fun q => ?_) r
    · refine Fin.addCases (fun r1 => ?_) (fun q => ?_) r0
      · refine Fin.addCases (fun r3 => ?_) (fun t => ?_) r1
        · refine Fin.addCases (fun c => ?_) (fun c => ?_) r3
          · simp only [Fin.addCases_left, Fin.append_left]
            rw [liftFree_eval, lbFI_read]
            exact (congrFun (((L0.chart i).equations _ hci).symm.trans
              ((L0.chart i).equation_identity _ hci)) c).symm
          · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
            rw [liftFree_eval, lbFJ_read]
            exact (congrFun (((L0.chart j).equations _ hcj).symm.trans
              ((L0.chart j).equation_identity _ hcj)) c).symm
        · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
            TerminalExpression.eval, supp1_sum, lbPt_tie, lbSlotSys_read, zero_add]
          ring
      · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
          TerminalExpression.eval, lbPt_b]
        rw [I.ψB_inv xp e bi bj lg v w 0 0 q]
        ring
    · simp only [Fin.addCases_right, Fin.append_right, TerminalExpression.eval, lbPt_s2]
      rw [I.ψ_inv xp e bi bj lg v w 0 q]
      ring

/-- The margin index of the system. -/
abbrev lbMI : Type :=
  Fin (L0.chart i).system.marginCount ⊕ Fin (L0.chart j).system.marginCount ⊕ Fin I.mCount ⊕
    Fin I.aCount

/-- The margins of the system. -/
def lbM : lbMI L0 hu i j nb na I → TerminalExpression I.Qc
  | .inl c => liftFree (lbFI L0 hu i j nb na) ((L0.chart i).margin c)
  | .inr (.inl c) => liftFree (lbFJ L0 hu i j nb na) ((L0.chart j).margin c)
  | .inr (.inr (.inl q)) => I.m q
  | .inr (.inr (.inr q)) => I.am q

theorem lbM_regular (z : Space (lbDim L0 hu i j nb na (k := k) (r := r)))
    (hz : z ∈ lbDom L0 hu i j nb na I) (m : lbMI L0 hu i j nb na I) : (lbM L0 hu i j nb na I m).RegularAt z := by
  rcases m with c | c | q | q
  · exact (liftFree_regularAt _ _ z).mpr ((L0.chart i).margin_regular _ hz.1 c)
  · exact (liftFree_regularAt _ _ z).mpr ((L0.chart j).margin_regular _ hz.2.1 c)
  · exact I.m_reg z hz.2.2.1 q
  · exact I.am_reg z hz.2.2.2 q

theorem lbM_pos (z : Space (lbDim L0 hu i j nb na (k := k) (r := r)))
    (hz : z ∈ lbDom L0 hu i j nb na I) (m : lbMI L0 hu i j nb na I) : 0 < (lbM L0 hu i j nb na I m).eval z := by
  rcases m with c | c | q | q
  · show 0 < (liftFree (lbFI L0 hu i j nb na) ((L0.chart i).margin c)).eval z
    rw [liftFree_eval, ← (L0.chart i).margin_identity _ hz.1 c]
    exact (L0.chart i).system.margin_positive _ hz.1 c
  · show 0 < (liftFree (lbFJ L0 hu i j nb na) ((L0.chart j).margin c)).eval z
    rw [liftFree_eval, ← (L0.chart j).margin_identity _ hz.2.1 c]
    exact (L0.chart j).system.margin_positive _ hz.2.1 c
  · exact I.m_pos z hz.2.2.1 q
  · exact I.am_pos z hz.2.2.2 q

theorem lbDom_complete (zs : ℕ → Space (lbDim L0 hu i j nb na (k := k) (r := r)))
    (b : Space (lbDim L0 hu i j nb na (k := k) (r := r)))
    (hzs : ∀ n, zs n ∈ lbDom L0 hu i j nb na I) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ m, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (lbM L0 hu i j nb na I m).eval (zs n)) :
    b ∈ lbDom L0 hu i j nb na I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (L0.chart i).system.positive_margin_complete (fun n c => zs n (lbFI L0 hu i j nb na c))
      (fun c => b (lbFI L0 hu i j nb na c)) (fun n => (hzs n).1)
      (((selL_continuous (lbFI L0 hu i j nb na (k := k) (r := r))).tendsto b).comp hlim) fun c => ?_
    obtain ⟨c0, hc0, h⟩ := hm (.inl c)
    refine ⟨c0, hc0, fun n => ?_⟩
    have h' := h n
    simp only [lbM, liftFree_eval] at h'
    rw [(L0.chart i).margin_identity _ (hzs n).1 c]
    exact h'
  · refine (L0.chart j).system.positive_margin_complete (fun n c => zs n (lbFJ L0 hu i j nb na c))
      (fun c => b (lbFJ L0 hu i j nb na c)) (fun n => (hzs n).2.1)
      (((selL_continuous (lbFJ L0 hu i j nb na (k := k) (r := r))).tendsto b).comp hlim) fun c => ?_
    obtain ⟨c0, hc0, h⟩ := hm (.inr (.inl c))
    refine ⟨c0, hc0, fun n => ?_⟩
    have h' := h n
    simp only [lbM, liftFree_eval] at h'
    rw [(L0.chart j).margin_identity _ (hzs n).2.1 c]
    exact h'
  · exact I.complete zs b (fun n => (hzs n).2.2.1) hlim (fun q => hm (.inr (.inr (.inl q))))
  · exact I.am_complete zs b (fun n => (hzs n).2.2.2) hlim (fun q => hm (.inr (.inr (.inr q))))

theorem lbDom_graph (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1))
    (hz : lbPt L0 hu i j nb na xp e bi bj lg v w ∈ lbDom L0 hu i j nb na I) :
    Fin.append (Fin.append xp e) (lbExtra L0 i j nb na bi bj lg v w) ∈
      (lbG2 L0 hu i j nb na I).ambient := by
  have hci := hz.1
  have hcj := hz.2.1
  rw [lbFI_read] at hci
  rw [lbFJ_read] at hcj
  have hA := (L0.chart i).domain_graph _ hci
  have hB := (L0.chart j).domain_graph _ hcj
  show stageOld _ _ (na + 1) (Fin.append (Fin.append xp e)
    (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) v) w)) ∈
      (lbStageB L0 hu i j nb na I.Ext I.Ext_open I.ψB I.ψB_reg).ambient ∩
        lbSysC L0 hu i j nb na ⁻¹' I.Ext
  rw [stageOld_append]
  refine ⟨?_, ?_⟩
  · show stageOld _ _ nb (Fin.append (Fin.append xp e) (Fin.append (Fin.append (Fin.append bi bj) lg) v)) ∈
      (shortStage1 L0 hu i j).ambient ∩ lbSysB L0 hu i j nb na ⁻¹' I.Ext
    rw [stageOld_append]
    refine ⟨?_, ?_⟩
    · show stageOld _ _ 4 (Fin.append (Fin.append xp e) (Fin.append (Fin.append bi bj) lg)) ∈
        (chartsProd L0 hu i j).ambient ∩ univ
      rw [stageOld_append]
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · show RegularGraph.pullIn (piL L0 hu) (RegularGraph.prodIn1 _ _ _
          (Fin.append (Fin.append xp e) (Fin.append bi bj))) ∈ (L0.chart i).graph.ambient
        rw [RegularGraph.prodIn1_append]
        erw [RegularGraph.pullIn_append]
        exact hA
      · show RegularGraph.pullIn (piR L0 hu) (RegularGraph.prodIn2 _ _ _
          (Fin.append (Fin.append xp e) (Fin.append bi bj))) ∈ (L0.chart j).graph.ambient
        rw [RegularGraph.prodIn2_append]
        erw [RegularGraph.pullIn_append]
        exact hB
    · show lbSysB L0 hu i j nb na (Fin.append (Fin.append xp e) (Fin.append (Fin.append bi bj) lg)) ∈ I.Ext
      rw [lbSysB_append]
      exact I.Ext_inv xp e bi bj lg v w 0 0 hz.2.2.1
  · show lbSysC L0 hu i j nb na (Fin.append (Fin.append xp e)
      (Fin.append (Fin.append (Fin.append bi bj) lg) v)) ∈ I.Ext
    rw [lbSysC_append]
    exact I.Ext_inv xp e bi bj lg v w v 0 hz.2.2.1

theorem lbGraph_points (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (hx : Fin.append xp e ∈ L.arguments.base) :
    Fin.append xp (Fin.append e ((lbG2 L0 hu i j nb na I).branch (Fin.append xp e))) ∈
      lbDom L0 hu i j nb na I := by
  have hb := I.base_charts _ hx
  rw [lbG2_branch, shortStage1_branch, lbVB_eq, lbSysC_append]
  show lbPt L0 hu i j nb na xp e (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
    (lgv L0 hu i j (Fin.append xp e)) _ _ ∈ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (fun c => lbPt L0 hu i j nb na xp e _ _ _ _ _ (lbFI L0 hu i j nb na c)) ∈ _
    rw [lbFI_read]
    exact (L0.chart i).graph_points _ hb.1.1
  · show (fun c => lbPt L0 hu i j nb na xp e _ _ _ _ _ (lbFJ L0 hu i j nb na c)) ∈ _
    rw [lbFJ_read]
    exact (L0.chart j).graph_points _ hb.2.1
  · exact I.Ext_inv xp e _ _ _ 0 0 _ _ (I.act_ext xp e hx)
  · exact I.act_adm xp e hx

/-- The finite expression data of the letter. -/
def lbData : LetterExprData L where
  auxiliary := (((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)
  graph := lbGraph L0 hu i j nb na I
  base := rfl
  argumentSlot := ⟨fun q => Fin.natAdd _ (Fin.castAdd 1 q), fun q q' h => by
    simpa [Fin.ext_iff] using h⟩
  outputSlot := Fin.natAdd (((L0.aux i + L0.aux j) + 4) + nb) (Fin.natAdd na 0)
  argument_identity := by
    intro x hx
    rw [← blk_append_eq x] at hx ⊢
    funext q
    show (lbG2 L0 hu i j nb na I).branch _ (Fin.natAdd _ (Fin.castAdd 1 q)) = _
    rw [lbG2_branch, Fin.append_right, shortStage1_branch, lbVB_eq, lbSysC_append]
    exact I.arg_id _ _ hx q
  output_identity := by
    intro x hx
    rw [← blk_append_eq x] at hx ⊢
    show (lbG2 L0 hu i j nb na I).branch _ (Fin.natAdd _ (Fin.natAdd na 0)) = _
    rw [lbG2_branch, Fin.append_right, shortStage1_branch, lbVB_eq, lbSysC_append]
    exact I.out_id _ _ hx
  callCount := I.cc
  call := I.Qc
  domain := lbDom L0 hu i j nb na I
  domain_open := lbDom_open L0 hu i j nb na I
  equation := lbEq L0 hu i j nb na I
  equation_regular := fun z hz jr => lbEq_regular L0 hu i j nb na I z hz jr
  equation_identity := by
    intro parameter endpoint extra hz jr
    obtain ⟨bi, bj, lg, v, w, rfl⟩ : ∃ bi bj lg v w, extra = lbExtra L0 i j nb na bi bj lg v w :=
      ⟨_, _, _, _, _, lbExtra_eta L0 i j nb na extra⟩
    refine (lbEq_identity L0 hu i j nb na I parameter endpoint bi bj lg v w hz jr).trans ?_
    have e1 : (fun _ : Fin 1 => w (Fin.natAdd na 0) - L.kernel.transfer (fun q => w (Fin.castAdd 1 q))) =
        fun _ => lbExtra L0 i j nb na bi bj lg v w
            (Fin.natAdd (((L0.aux i + L0.aux j) + 4) + nb) (Fin.natAdd na 0)) -
          L.kernel.transfer (fun q => lbExtra L0 i j nb na bi bj lg v w
            (Fin.natAdd (((L0.aux i + L0.aux j) + 4) + nb) (Fin.castAdd 1 q))) := by
      funext t
      simp [lbExtra]
    rw [e1]
    rfl
  marginCount := Fintype.card (lbMI L0 hu i j nb na I)
  margin := fun m => lbM L0 hu i j nb na I ((Fintype.equivFin _).symm m)
  margin_regular := fun z hz m => lbM_regular L0 hu i j nb na I z hz _
  margin_positive := fun z hz m => lbM_pos L0 hu i j nb na I z hz _
  complete := by
    intro zs b hzs hlim hm
    refine lbDom_complete L0 hu i j nb na I zs b hzs hlim fun ι => ?_
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    exact ⟨c, hc, fun n => by simpa using h n⟩
  domain_graph := by
    intro parameter endpoint extra hz
    obtain ⟨bi, bj, lg, v, w, rfl⟩ : ∃ bi bj lg v w, extra = lbExtra L0 i j nb na bi bj lg v w :=
      ⟨_, _, _, _, _, lbExtra_eta L0 i j nb na extra⟩
    exact lbDom_graph L0 hu i j nb na I parameter endpoint bi bj lg v w hz
  kernel_admissible := by
    intro parameter endpoint extra hz
    obtain ⟨bi, bj, lg, v, w, rfl⟩ : ∃ bi bj lg v w, extra = lbExtra L0 i j nb na bi bj lg v w :=
      ⟨_, _, _, _, _, lbExtra_eta L0 i j nb na extra⟩
    have h := I.kernel_adm parameter endpoint bi bj lg v w hz.2.2.2
    convert h using 2
    exact Fin.append_right _ _ _
  graph_points := fun parameter endpoint hx =>
    lbGraph_points L0 hu i j nb na I parameter endpoint hx

/-- The terminal letter system of the letter. -/
def lbSystem : TerminalLetterSystem L := (lbData L0 hu i j nb na I).toSystem

#print axioms lbSystem

end Hilbert16.TerminalAnnuli
