import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGData
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LGSys
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LitSystem
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortDom
import Hilbert16.TerminalAnnuli.ShortGraph
/-!
# Letter expression data over a general letter base

The finite expression data of a letter system with explicit auxiliary,
argument and output ties over a general letter base, built from its
letter-specific inputs.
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

theorem lgEq_regular (z : Space (lgDim L0 i j p nb na))
    (hz : z ∈ lgDom L0 hu i j nb na ι I) (jr : Fin (1 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)))) :
    (lgEq L0 hu i j nb na ι I jr).RegularAt z := by
  refine Fin.addCases (fun t => ?_) (fun r => ?_) jr
  · simp only [lgEq, Fin.append_left]
    exact I.T0_reg z hz.2.2.1 hz.2.2.2
  · simp only [lgEq, Fin.append_right]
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
        exact ⟨trivial, ⟨trivial, I.ψB_reg z (I.Ext_sub hz.2.2.1) q⟩⟩
    · simp only [Fin.addCases_right]
      exact ⟨trivial, ⟨trivial, I.ψ_reg z hz.2.2.1 q⟩⟩

theorem lgEq_identity (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1))
    (hz : lgPt L0 i j p nb na xp e bi bj lg v w ∈ lgDom L0 hu i j nb na ι I)
    (jr : Fin (1 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)))) :
    (lgEq L0 hu i j nb na ι I jr).eval (lgPt L0 i j p nb na xp e bi bj lg v w) =
      Fin.append (fun _ : Fin 1 => w (Fin.natAdd na 0) - L.kernel.transfer (fun q => w (Fin.castAdd 1 q)))
        ((lgG2 L0 hu i j nb na ι I).equation
          (Fin.append (Fin.append xp e) (lgExtra L0 i j nb na bi bj lg v w))) jr := by
  have hci := hz.1
  have hcj := hz.2.1
  rw [lgFI_read] at hci
  rw [lgFJ_read] at hcj
  rw [lgG2_equation]
  refine Fin.addCases (fun t => ?_) (fun r => ?_) jr
  · simp only [lgEq, Fin.append_left]
    exact I.T0_eval xp e bi bj lg v w hz.2.2.1 hz.2.2.2
  · simp only [lgEq, Fin.append_right]
    refine Fin.addCases (fun r0 => ?_) (fun q => ?_) r
    · refine Fin.addCases (fun r1 => ?_) (fun q => ?_) r0
      · refine Fin.addCases (fun r3 => ?_) (fun t => ?_) r1
        · refine Fin.addCases (fun c => ?_) (fun c => ?_) r3
          · simp only [Fin.addCases_left, Fin.append_left]
            rw [liftFree_eval, lgFI_read]
            exact (congrFun (((L0.chart i).equations _ hci).symm.trans
              ((L0.chart i).equation_identity _ hci)) c).symm
          · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
            rw [liftFree_eval, lgFJ_read]
            exact (congrFun (((L0.chart j).equations _ hcj).symm.trans
              ((L0.chart j).equation_identity _ hcj)) c).symm
        · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
            TerminalExpression.eval, supp1_sum, lgPt_tie, lgSlotSys_read, zero_add]
          ring
      · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
          TerminalExpression.eval, lgPt_b]
        rw [I.ψB_inv xp e bi bj lg v w 0 0 q]
        ring
    · simp only [Fin.addCases_right, Fin.append_right, TerminalExpression.eval, lgPt_s2]
      rw [I.ψ_inv xp e bi bj lg v w 0 q]
      ring

/-- The margin index of the system. -/
abbrev lgMI : Type :=
  Fin (L0.chart i).system.marginCount ⊕ Fin (L0.chart j).system.marginCount ⊕ Fin I.mCount ⊕
    Fin I.aCount

/-- The margins of the system. -/
def lgM : lgMI L0 hu i j nb na ι I → TerminalExpression I.Qc
  | .inl c => liftFree (lgFI L0 i j nb na ι) ((L0.chart i).margin c)
  | .inr (.inl c) => liftFree (lgFJ L0 i j nb na ι) ((L0.chart j).margin c)
  | .inr (.inr (.inl q)) => I.m q
  | .inr (.inr (.inr q)) => I.am q

theorem lgM_regular (z : Space (lgDim L0 i j p nb na))
    (hz : z ∈ lgDom L0 hu i j nb na ι I) (m : lgMI L0 hu i j nb na ι I) : (lgM L0 hu i j nb na ι I m).RegularAt z := by
  rcases m with c | c | q | q
  · exact (liftFree_regularAt _ _ z).mpr ((L0.chart i).margin_regular _ hz.1 c)
  · exact (liftFree_regularAt _ _ z).mpr ((L0.chart j).margin_regular _ hz.2.1 c)
  · exact I.m_reg z hz.2.2.1 q
  · exact I.am_reg z hz.2.2.2 q

theorem lgM_pos (z : Space (lgDim L0 i j p nb na))
    (hz : z ∈ lgDom L0 hu i j nb na ι I) (m : lgMI L0 hu i j nb na ι I) : 0 < (lgM L0 hu i j nb na ι I m).eval z := by
  rcases m with c | c | q | q
  · show 0 < (liftFree (lgFI L0 i j nb na ι) ((L0.chart i).margin c)).eval z
    rw [liftFree_eval, ← (L0.chart i).margin_identity _ hz.1 c]
    exact (L0.chart i).system.margin_positive _ hz.1 c
  · show 0 < (liftFree (lgFJ L0 i j nb na ι) ((L0.chart j).margin c)).eval z
    rw [liftFree_eval, ← (L0.chart j).margin_identity _ hz.2.1 c]
    exact (L0.chart j).system.margin_positive _ hz.2.1 c
  · exact I.m_pos z hz.2.2.1 q
  · exact I.am_pos z hz.2.2.2 q

theorem lgDom_complete (zs : ℕ → Space (lgDim L0 i j p nb na))
    (b : Space (lgDim L0 i j p nb na))
    (hzs : ∀ n, zs n ∈ lgDom L0 hu i j nb na ι I) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ m, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (lgM L0 hu i j nb na ι I m).eval (zs n)) :
    b ∈ lgDom L0 hu i j nb na ι I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (L0.chart i).system.positive_margin_complete (fun n c => zs n (lgFI L0 i j nb na ι c))
      (fun c => b (lgFI L0 i j nb na ι c)) (fun n => (hzs n).1)
      (((selL_continuous (lgFI L0 i j nb na ι)).tendsto b).comp hlim) fun c => ?_
    obtain ⟨c0, hc0, h⟩ := hm (.inl c)
    refine ⟨c0, hc0, fun n => ?_⟩
    have h' := h n
    simp only [lgM, liftFree_eval] at h'
    rw [(L0.chart i).margin_identity _ (hzs n).1 c]
    exact h'
  · refine (L0.chart j).system.positive_margin_complete (fun n c => zs n (lgFJ L0 i j nb na ι c))
      (fun c => b (lgFJ L0 i j nb na ι c)) (fun n => (hzs n).2.1)
      (((selL_continuous (lgFJ L0 i j nb na ι)).tendsto b).comp hlim) fun c => ?_
    obtain ⟨c0, hc0, h⟩ := hm (.inr (.inl c))
    refine ⟨c0, hc0, fun n => ?_⟩
    have h' := h n
    simp only [lgM, liftFree_eval] at h'
    rw [(L0.chart j).margin_identity _ (hzs n).2.1 c]
    exact h'
  · exact I.complete zs b (fun n => (hzs n).2.2.1) hlim (fun q => hm (.inr (.inr (.inl q))))
  · exact I.am_complete zs b (fun n => (hzs n).2.2.2) hlim (fun q => hm (.inr (.inr (.inr q))))

theorem lgDom_graph (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1))
    (hz : lgPt L0 i j p nb na xp e bi bj lg v w ∈ lgDom L0 hu i j nb na ι I) :
    Fin.append (Fin.append xp e) (lgExtra L0 i j nb na bi bj lg v w) ∈
      (lgG2 L0 hu i j nb na ι I).ambient := by
  have hci := hz.1
  have hcj := hz.2.1
  rw [lgFI_read] at hci
  rw [lgFJ_read] at hcj
  have hA := (L0.chart i).domain_graph _ hci
  have hB := (L0.chart j).domain_graph _ hcj
  show stageOld _ _ (na + 1) (Fin.append (Fin.append xp e)
    (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) v) w)) ∈
      (lgStageB L0 hu i j nb na ι I.ExtB I.ExtB_open I.ψB I.ψB_reg).ambient ∩
        lgSysC L0 i j nb na ⁻¹' I.Ext
  rw [stageOld_append]
  refine ⟨?_, ?_⟩
  · show stageOld _ _ nb (Fin.append (Fin.append xp e) (Fin.append (Fin.append (Fin.append bi bj) lg) v)) ∈
      (lgStage1 L0 hu i j ι).ambient ∩ lgSysB L0 i j nb na ⁻¹' I.ExtB
    rw [stageOld_append]
    refine ⟨?_, ?_⟩
    · show stageOld _ _ 4 (Fin.append (Fin.append xp e) (Fin.append (Fin.append bi bj) lg)) ∈
        (lgChartsProd L0 i j ι).ambient ∩ univ
      rw [stageOld_append]
      refine ⟨⟨?_, ?_⟩, mem_univ _⟩
      · show RegularGraph.pullIn (lgChL L0 ι) (RegularGraph.prodIn1 _ _ _
          (Fin.append (Fin.append xp e) (Fin.append bi bj))) ∈ (L0.chart i).graph.ambient
        rw [RegularGraph.prodIn1_append]
        erw [RegularGraph.pullIn_append]
        exact hA
      · show RegularGraph.pullIn (lgChR L0 ι) (RegularGraph.prodIn2 _ _ _
          (Fin.append (Fin.append xp e) (Fin.append bi bj))) ∈ (L0.chart j).graph.ambient
        rw [RegularGraph.prodIn2_append]
        erw [RegularGraph.pullIn_append]
        exact hB
    · show lgSysB L0 i j nb na (Fin.append (Fin.append xp e) (Fin.append (Fin.append bi bj) lg)) ∈ I.ExtB
      rw [lgSysB_append]
      exact I.ExtB_inv xp e bi bj lg v w 0 0 (I.Ext_sub hz.2.2.1)
  · show lgSysC L0 i j nb na (Fin.append (Fin.append xp e)
      (Fin.append (Fin.append (Fin.append bi bj) lg) v)) ∈ I.Ext
    rw [lgSysC_append]
    exact I.Ext_inv xp e bi bj lg v w 0 hz.2.2.1

theorem lgGraph_points (xp : Space p) (e : Space 4)
    (hx : Fin.append xp e ∈ L.arguments.base) :
    Fin.append xp (Fin.append e ((lgG2 L0 hu i j nb na ι I).branch (Fin.append xp e))) ∈
      lgDom L0 hu i j nb na ι I := by
  have hb := I.base_charts _ hx
  rw [lgG2_branch, lgStage1_branch, lgVB_eq, lgSysC_append]
  show lgPt L0 i j p nb na xp e (lgBI L0 i ι (Fin.append xp e)) (lgBJ L0 j ι (Fin.append xp e))
    (lgLgv L0 hu i j ι (Fin.append xp e)) _ _ ∈ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (fun c => lgPt L0 i j p nb na xp e _ _ _ _ _ (lgFI L0 i j nb na ι c)) ∈ _
    rw [lgFI_read]
    exact (L0.chart i).graph_points _ hb.1.1
  · show (fun c => lgPt L0 i j p nb na xp e _ _ _ _ _ (lgFJ L0 i j nb na ι c)) ∈ _
    rw [lgFJ_read]
    exact (L0.chart j).graph_points _ hb.2.1
  · exact I.Ext_inv xp e _ _ _ _ 0 _ (I.act_ext xp e hx)
  · exact I.act_adm xp e hx

/-- The finite expression data of the letter. -/
def lgData : LetterExprData L where
  auxiliary := (((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)
  graph := lgGraph L0 hu i j nb na ι I
  base := rfl
  argumentSlot := ⟨fun q => Fin.natAdd _ (Fin.castAdd 1 q), fun q q' h => by
    simpa [Fin.ext_iff] using h⟩
  outputSlot := Fin.natAdd (((L0.aux i + L0.aux j) + 4) + nb) (Fin.natAdd na 0)
  argument_identity := by
    intro x hx
    rw [← blk_append_eq x] at hx ⊢
    funext q
    show (lgG2 L0 hu i j nb na ι I).branch _ (Fin.natAdd _ (Fin.castAdd 1 q)) = _
    rw [lgG2_branch, Fin.append_right, lgStage1_branch, lgVB_eq, lgSysC_append]
    exact I.arg_id _ _ hx q
  output_identity := by
    intro x hx
    rw [← blk_append_eq x] at hx ⊢
    show (lgG2 L0 hu i j nb na ι I).branch _ (Fin.natAdd _ (Fin.natAdd na 0)) = _
    rw [lgG2_branch, Fin.append_right, lgStage1_branch, lgVB_eq, lgSysC_append]
    exact I.out_id _ _ hx
  callCount := I.cc
  call := I.Qc
  domain := lgDom L0 hu i j nb na ι I
  domain_open := lgDom_open L0 hu i j nb na ι I
  equation := lgEq L0 hu i j nb na ι I
  equation_regular := fun z hz jr => lgEq_regular L0 hu i j nb na ι I z hz jr
  equation_identity := by
    intro parameter endpoint extra hz jr
    obtain ⟨bi, bj, lg, v, w, rfl⟩ : ∃ bi bj lg v w, extra = lgExtra L0 i j nb na bi bj lg v w :=
      ⟨_, _, _, _, _, lgExtra_eta L0 i j nb na extra⟩
    refine (lgEq_identity L0 hu i j nb na ι I parameter endpoint bi bj lg v w hz jr).trans ?_
    have e1 : (fun _ : Fin 1 => w (Fin.natAdd na 0) - L.kernel.transfer (fun q => w (Fin.castAdd 1 q))) =
        fun _ => lgExtra L0 i j nb na bi bj lg v w
            (Fin.natAdd (((L0.aux i + L0.aux j) + 4) + nb) (Fin.natAdd na 0)) -
          L.kernel.transfer (fun q => lgExtra L0 i j nb na bi bj lg v w
            (Fin.natAdd (((L0.aux i + L0.aux j) + 4) + nb) (Fin.castAdd 1 q))) := by
      funext t
      simp [lgExtra]
    rw [e1]
    rfl
  marginCount := Fintype.card (lgMI L0 hu i j nb na ι I)
  margin := fun m => lgM L0 hu i j nb na ι I ((Fintype.equivFin _).symm m)
  margin_regular := fun z hz m => lgM_regular L0 hu i j nb na ι I z hz _
  margin_positive := fun z hz m => lgM_pos L0 hu i j nb na ι I z hz _
  complete := by
    intro zs b hzs hlim hm
    refine lgDom_complete L0 hu i j nb na ι I zs b hzs hlim fun ι => ?_
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    exact ⟨c, hc, fun n => by simpa using h n⟩
  domain_graph := by
    intro parameter endpoint extra hz
    obtain ⟨bi, bj, lg, v, w, rfl⟩ : ∃ bi bj lg v w, extra = lgExtra L0 i j nb na bi bj lg v w :=
      ⟨_, _, _, _, _, lgExtra_eta L0 i j nb na extra⟩
    exact lgDom_graph L0 hu i j nb na ι I parameter endpoint bi bj lg v w hz
  kernel_admissible := by
    intro parameter endpoint extra hz
    obtain ⟨bi, bj, lg, v, w, rfl⟩ : ∃ bi bj lg v w, extra = lgExtra L0 i j nb na bi bj lg v w :=
      ⟨_, _, _, _, _, lgExtra_eta L0 i j nb na extra⟩
    have h := I.kernel_adm parameter endpoint bi bj lg v w hz.2.2.2
    convert h using 2
    exact Fin.append_right _ _ _
  graph_points := fun parameter endpoint hx =>
    lgGraph_points L0 hu i j nb na ι I parameter endpoint hx

/-- The terminal letter system of the letter. -/
def lgSystem : TerminalLetterSystem L := (lgData L0 hu i j nb na ι I).toSystem

#print axioms lgSystem

end Hilbert16.TerminalAnnuli
