import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGLetter
import Hilbert16.TerminalAnnuli.LMData
import Hilbert16.TerminalAnnuli.LMGraph
import Hilbert16.TerminalAnnuli.LMSys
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
# Letter expression data with three auxiliary stages

The finite expression data of a letter system with three stages of explicit
auxiliary ties, explicit argument and output ties over a general letter
base, built from its letter-specific inputs.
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

theorem lmEq_regular (z : Space (lmDim L0 i j p nb nc nd na))
    (hz : z ∈ lmDom L0 hu i j nb nc nd na ι I) (jr : Fin (1 + ((((AX + nb) + nc) + nd) + (na + 1)))) :
    (lmEq L0 hu i j nb nc nd na ι I jr).RegularAt z := by
  have hE := hz.2.2.1
  have hD := I.subE hE
  have hC := I.subD hD
  have hB := I.subC hC
  refine Fin.addCases (fun t => ?_) (fun r => ?_) jr
  · simp only [lmEq, Fin.append_left]
    exact I.T0_reg z hz.2.2.1 hz.2.2.2
  · simp only [lmEq, Fin.append_right]
    refine Fin.addCases (fun r0 => ?_) (fun q => ?_) r
    · refine Fin.addCases (fun r1 => ?_) (fun q => ?_) r0
      · refine Fin.addCases (fun r2 => ?_) (fun q => ?_) r1
        · refine Fin.addCases (fun r3 => ?_) (fun q => ?_) r2
          · refine Fin.addCases (fun r4 => ?_) (fun t => ?_) r3
            · refine Fin.addCases (fun c => ?_) (fun c => ?_) r4
              · simp only [Fin.addCases_left]
                exact (liftFree_regularAt _ _ z).mpr ((L0.chart i).equation_regular _ hz.1 c)
              · simp only [Fin.addCases_left, Fin.addCases_right]
                exact (liftFree_regularAt _ _ z).mpr ((L0.chart j).equation_regular _ hz.2.1 c)
            · simp only [Fin.addCases_left, Fin.addCases_right]
              exact ⟨trivial, ⟨trivial, trivial⟩⟩
          · simp only [Fin.addCases_left, Fin.addCases_right]
            exact ⟨trivial, ⟨trivial, I.ψB_reg z hB q⟩⟩
        · simp only [Fin.addCases_left, Fin.addCases_right]
          exact ⟨trivial, ⟨trivial, I.ψC_reg z hC q⟩⟩
      · simp only [Fin.addCases_left, Fin.addCases_right]
        exact ⟨trivial, ⟨trivial, I.ψD_reg z hD q⟩⟩
    · simp only [Fin.addCases_right]
      exact ⟨trivial, ⟨trivial, I.ψ_reg z hE q⟩⟩

theorem lmEq_identity (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (vb : Space nb) (vc : Space nc)
    (vd : Space nd) (w : Space (na + 1))
    (hz : lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w ∈ lmDom L0 hu i j nb nc nd na ι I)
    (jr : Fin (1 + ((((AX + nb) + nc) + nd) + (na + 1)))) :
    (lmEq L0 hu i j nb nc nd na ι I jr).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w) =
      Fin.append (fun _ : Fin 1 => w (Fin.natAdd na 0) - L.kernel.transfer (fun q => w (Fin.castAdd 1 q)))
        ((lmG2 L0 hu i j nb nc nd na ι I).equation
          (Fin.append (Fin.append xp e) (lmExtra L0 i j nb nc nd na bi bj lg vb vc vd w))) jr := by
  have hci := hz.1
  have hcj := hz.2.1
  rw [lmFI_read] at hci
  rw [lmFJ_read] at hcj
  rw [lmG2_equation]
  refine Fin.addCases (fun t => ?_) (fun r => ?_) jr
  · simp only [lmEq, Fin.append_left]
    exact I.T0_eval xp e bi bj lg vb vc vd w hz.2.2.1 hz.2.2.2
  · simp only [lmEq, Fin.append_right]
    refine Fin.addCases (fun r0 => ?_) (fun q => ?_) r
    · refine Fin.addCases (fun r1 => ?_) (fun q => ?_) r0
      · refine Fin.addCases (fun r2 => ?_) (fun q => ?_) r1
        · refine Fin.addCases (fun r3 => ?_) (fun q => ?_) r2
          · refine Fin.addCases (fun r4 => ?_) (fun t => ?_) r3
            · refine Fin.addCases (fun c => ?_) (fun c => ?_) r4
              · simp only [Fin.addCases_left, Fin.append_left]
                rw [liftFree_eval, lmFI_read]
                exact (congrFun (((L0.chart i).equations _ hci).symm.trans
                  ((L0.chart i).equation_identity _ hci)) c).symm
              · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
                rw [liftFree_eval, lmFJ_read]
                exact (congrFun (((L0.chart j).equations _ hcj).symm.trans
                  ((L0.chart j).equation_identity _ hcj)) c).symm
            · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
                TerminalExpression.eval, supp1_sum, lmPt_tie, lmSlotSys_read, zero_add]
              ring
          · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
              TerminalExpression.eval, lmPt_b]
            rw [I.ψB_inv xp e bi bj lg vb vc vd w 0 0 0 0 q]
            ring
        · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
            TerminalExpression.eval, lmPt_c]
          rw [I.ψC_inv xp e bi bj lg vb vc vd w 0 0 0 q]
          ring
      · simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right,
          TerminalExpression.eval, lmPt_d]
        rw [I.ψD_inv xp e bi bj lg vb vc vd w 0 0 q]
        ring
    · simp only [Fin.addCases_right, Fin.append_right, TerminalExpression.eval, lmPt_s2]
      rw [I.ψ_inv xp e bi bj lg vb vc vd w 0 q]
      ring

/-- The margin index of the system. -/
abbrev lmMI : Type :=
  Fin (L0.chart i).system.marginCount ⊕ Fin (L0.chart j).system.marginCount ⊕ Fin I.mCount ⊕
    Fin I.aCount

/-- The margins of the system. -/
def lmM : lmMI L0 hu i j nb nc nd na ι I → TerminalExpression I.Qc
  | .inl c => liftFree (lmFI L0 i j nb nc nd na ι) ((L0.chart i).margin c)
  | .inr (.inl c) => liftFree (lmFJ L0 i j nb nc nd na ι) ((L0.chart j).margin c)
  | .inr (.inr (.inl q)) => I.m q
  | .inr (.inr (.inr q)) => I.am q

theorem lmM_regular (z : Space (lmDim L0 i j p nb nc nd na))
    (hz : z ∈ lmDom L0 hu i j nb nc nd na ι I) (m : lmMI L0 hu i j nb nc nd na ι I) :
    (lmM L0 hu i j nb nc nd na ι I m).RegularAt z := by
  rcases m with c | c | q | q
  · exact (liftFree_regularAt _ _ z).mpr ((L0.chart i).margin_regular _ hz.1 c)
  · exact (liftFree_regularAt _ _ z).mpr ((L0.chart j).margin_regular _ hz.2.1 c)
  · exact I.m_reg z hz.2.2.1 q
  · exact I.am_reg z hz.2.2.2 q

theorem lmM_pos (z : Space (lmDim L0 i j p nb nc nd na))
    (hz : z ∈ lmDom L0 hu i j nb nc nd na ι I) (m : lmMI L0 hu i j nb nc nd na ι I) :
    0 < (lmM L0 hu i j nb nc nd na ι I m).eval z := by
  rcases m with c | c | q | q
  · show 0 < (liftFree (lmFI L0 i j nb nc nd na ι) ((L0.chart i).margin c)).eval z
    rw [liftFree_eval, ← (L0.chart i).margin_identity _ hz.1 c]
    exact (L0.chart i).system.margin_positive _ hz.1 c
  · show 0 < (liftFree (lmFJ L0 i j nb nc nd na ι) ((L0.chart j).margin c)).eval z
    rw [liftFree_eval, ← (L0.chart j).margin_identity _ hz.2.1 c]
    exact (L0.chart j).system.margin_positive _ hz.2.1 c
  · exact I.m_pos z hz.2.2.1 q
  · exact I.am_pos z hz.2.2.2 q

theorem lmDom_complete (zs : ℕ → Space (lmDim L0 i j p nb nc nd na))
    (b : Space (lmDim L0 i j p nb nc nd na))
    (hzs : ∀ n, zs n ∈ lmDom L0 hu i j nb nc nd na ι I) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ m, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (lmM L0 hu i j nb nc nd na ι I m).eval (zs n)) :
    b ∈ lmDom L0 hu i j nb nc nd na ι I := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (L0.chart i).system.positive_margin_complete (fun n c => zs n (lmFI L0 i j nb nc nd na ι c))
      (fun c => b (lmFI L0 i j nb nc nd na ι c)) (fun n => (hzs n).1)
      (((selL_continuous (lmFI L0 i j nb nc nd na ι)).tendsto b).comp hlim) fun c => ?_
    obtain ⟨c0, hc0, h⟩ := hm (.inl c)
    refine ⟨c0, hc0, fun n => ?_⟩
    have h' := h n
    simp only [lmM, liftFree_eval] at h'
    rw [(L0.chart i).margin_identity _ (hzs n).1 c]
    exact h'
  · refine (L0.chart j).system.positive_margin_complete (fun n c => zs n (lmFJ L0 i j nb nc nd na ι c))
      (fun c => b (lmFJ L0 i j nb nc nd na ι c)) (fun n => (hzs n).2.1)
      (((selL_continuous (lmFJ L0 i j nb nc nd na ι)).tendsto b).comp hlim) fun c => ?_
    obtain ⟨c0, hc0, h⟩ := hm (.inr (.inl c))
    refine ⟨c0, hc0, fun n => ?_⟩
    have h' := h n
    simp only [lmM, liftFree_eval] at h'
    rw [(L0.chart j).margin_identity _ (hzs n).2.1 c]
    exact h'
  · exact I.complete zs b (fun n => (hzs n).2.2.1) hlim (fun q => hm (.inr (.inr (.inl q))))
  · exact I.am_complete zs b (fun n => (hzs n).2.2.2) hlim (fun q => hm (.inr (.inr (.inr q))))

theorem lmDom_graph (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (vb : Space nb) (vc : Space nc)
    (vd : Space nd) (w : Space (na + 1))
    (hz : lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w ∈ lmDom L0 hu i j nb nc nd na ι I) :
    Fin.append (Fin.append xp e) (lmExtra L0 i j nb nc nd na bi bj lg vb vc vd w) ∈
      (lmG2 L0 hu i j nb nc nd na ι I).ambient := by
  have hci := hz.1
  have hcj := hz.2.1
  rw [lmFI_read] at hci
  rw [lmFJ_read] at hcj
  have hA := (L0.chart i).domain_graph _ hci
  have hB := (L0.chart j).domain_graph _ hcj
  have hE := hz.2.2.1
  have hD := I.subE hE
  have hC := I.subD hD
  have hBB := I.subC hC
  show stageOld _ _ (na + 1) (Fin.append (Fin.append xp e)
    (Fin.append (Fin.append (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) vb) vc) vd) w)) ∈
      (lmStageD L0 hu i j nb nc nd na ι I.ExtB I.ExtB_open I.ExtC I.ExtC_open I.ExtD I.ExtD_open
        I.ψB I.ψC I.ψD I.ψB_reg I.ψC_reg I.ψD_reg).ambient ∩ lmSysE L0 i j nb nc nd na ⁻¹' I.Ext
  rw [stageOld_append]
  refine ⟨?_, ?_⟩
  · show stageOld _ _ nd (Fin.append (Fin.append xp e)
      (Fin.append (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) vb) vc) vd)) ∈
        (lmStageC L0 hu i j nb nc nd na ι I.ExtB I.ExtB_open I.ExtC I.ExtC_open I.ψB I.ψC
          I.ψB_reg I.ψC_reg).ambient ∩ lmSysD L0 i j nb nc nd na ⁻¹' I.ExtD
    rw [stageOld_append]
    refine ⟨?_, ?_⟩
    · show stageOld _ _ nc (Fin.append (Fin.append xp e)
        (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) vb) vc)) ∈
          (lmStageB L0 hu i j nb nc nd na ι I.ExtB I.ExtB_open I.ψB I.ψB_reg).ambient ∩
            lmSysC L0 i j nb nc nd na ⁻¹' I.ExtC
      rw [stageOld_append]
      refine ⟨?_, ?_⟩
      · show stageOld _ _ nb (Fin.append (Fin.append xp e)
          (Fin.append (Fin.append (Fin.append bi bj) lg) vb)) ∈
            (lgStage1 L0 hu i j ι).ambient ∩ lmSysB L0 i j nb nc nd na ⁻¹' I.ExtB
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
        · show lmSysB L0 i j nb nc nd na (Fin.append (Fin.append xp e)
            (Fin.append (Fin.append bi bj) lg)) ∈ I.ExtB
          rw [lmSysB_append]
          exact I.ExtB_inv xp e bi bj lg vb vc vd w 0 0 0 0 hBB
      · show lmSysC L0 i j nb nc nd na (Fin.append (Fin.append xp e)
          (Fin.append (Fin.append (Fin.append bi bj) lg) vb)) ∈ I.ExtC
        rw [lmSysC_append]
        exact I.ExtC_inv xp e bi bj lg vb vc vd w 0 0 0 hC
    · show lmSysD L0 i j nb nc nd na (Fin.append (Fin.append xp e)
        (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) vb) vc)) ∈ I.ExtD
      rw [lmSysD_append]
      exact I.ExtD_inv xp e bi bj lg vb vc vd w 0 0 hD
  · show lmSysE L0 i j nb nc nd na (Fin.append (Fin.append xp e)
      (Fin.append (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) vb) vc) vd)) ∈ I.Ext
    rw [lmSysE_append]
    exact I.Ext_inv xp e bi bj lg vb vc vd w 0 hE

theorem lmGraph_points (xp : Space p) (e : Space 4)
    (hx : Fin.append xp e ∈ L.arguments.base) :
    Fin.append xp (Fin.append e ((lmG2 L0 hu i j nb nc nd na ι I).branch (Fin.append xp e))) ∈
      lmDom L0 hu i j nb nc nd na ι I := by
  have hb := I.base_charts _ hx
  rw [lmG2_branch, lgStage1_branch, lmVE_eq, lmVD_eq, lmVC_eq, lmVB_eq]
  show lmPt L0 i j p nb nc nd na xp e (lgBI L0 i ι (Fin.append xp e)) (lgBJ L0 j ι (Fin.append xp e))
    (lgLgv L0 hu i j ι (Fin.append xp e)) _ _ _ _ ∈ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (fun c => lmPt L0 i j p nb nc nd na xp e _ _ _ _ _ _ _ (lmFI L0 i j nb nc nd na ι c)) ∈ _
    rw [lmFI_read]
    exact (L0.chart i).graph_points _ hb.1.1
  · show (fun c => lmPt L0 i j p nb nc nd na xp e _ _ _ _ _ _ _ (lmFJ L0 i j nb nc nd na ι c)) ∈ _
    rw [lmFJ_read]
    exact (L0.chart j).graph_points _ hb.2.1
  · exact I.Ext_inv xp e _ _ _ _ _ _ 0 _ (I.act_ext xp e hx)
  · exact I.act_adm xp e hx

/-- The finite expression data of the letter. -/
def lmData : LetterExprData L where
  auxiliary := (((AX + nb) + nc) + nd) + (na + 1)
  graph := lmGraph L0 hu i j nb nc nd na ι I
  base := rfl
  argumentSlot := ⟨fun q => Fin.natAdd _ (Fin.castAdd 1 q), fun q q' h => by
    simpa [Fin.ext_iff] using h⟩
  outputSlot := Fin.natAdd (((AX + nb) + nc) + nd) (Fin.natAdd na 0)
  argument_identity := by
    intro x hx
    rw [← blk_append_eq x] at hx ⊢
    funext q
    show (lmG2 L0 hu i j nb nc nd na ι I).branch _ (Fin.natAdd _ (Fin.castAdd 1 q)) = _
    rw [lmG2_branch, Fin.append_right, lmVE_eq, lmVD_eq, lmVC_eq, lmVB_eq]
    exact I.arg_id _ _ hx q
  output_identity := by
    intro x hx
    rw [← blk_append_eq x] at hx ⊢
    show (lmG2 L0 hu i j nb nc nd na ι I).branch _ (Fin.natAdd _ (Fin.natAdd na 0)) = _
    rw [lmG2_branch, Fin.append_right, lmVE_eq, lmVD_eq, lmVC_eq, lmVB_eq]
    exact I.out_id _ _ hx
  callCount := I.cc
  call := I.Qc
  domain := lmDom L0 hu i j nb nc nd na ι I
  domain_open := lmDom_open L0 hu i j nb nc nd na ι I
  equation := lmEq L0 hu i j nb nc nd na ι I
  equation_regular := fun z hz jr => lmEq_regular L0 hu i j nb nc nd na ι I z hz jr
  equation_identity := by
    intro parameter endpoint extra hz jr
    obtain ⟨bi, bj, lg, vb, vc, vd, w, rfl⟩ := lmExtra_eta L0 i j nb nc nd na extra
    refine (lmEq_identity L0 hu i j nb nc nd na ι I parameter endpoint bi bj lg vb vc vd w hz jr).trans ?_
    have e1 : (fun _ : Fin 1 => w (Fin.natAdd na 0) - L.kernel.transfer (fun q => w (Fin.castAdd 1 q))) =
        fun _ => lmExtra L0 i j nb nc nd na bi bj lg vb vc vd w
            (Fin.natAdd (((AX + nb) + nc) + nd) (Fin.natAdd na 0)) -
          L.kernel.transfer (fun q => lmExtra L0 i j nb nc nd na bi bj lg vb vc vd w
            (Fin.natAdd (((AX + nb) + nc) + nd) (Fin.castAdd 1 q))) := by
      funext t
      simp [lmExtra]
    rw [e1]
    rfl
  marginCount := Fintype.card (lmMI L0 hu i j nb nc nd na ι I)
  margin := fun m => lmM L0 hu i j nb nc nd na ι I ((Fintype.equivFin _).symm m)
  margin_regular := fun z hz m => lmM_regular L0 hu i j nb nc nd na ι I z hz _
  margin_positive := fun z hz m => lmM_pos L0 hu i j nb nc nd na ι I z hz _
  complete := by
    intro zs b hzs hlim hm
    refine lmDom_complete L0 hu i j nb nc nd na ι I zs b hzs hlim fun ι => ?_
    obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
    exact ⟨c, hc, fun n => by simpa using h n⟩
  domain_graph := by
    intro parameter endpoint extra hz
    obtain ⟨bi, bj, lg, vb, vc, vd, w, rfl⟩ := lmExtra_eta L0 i j nb nc nd na extra
    exact lmDom_graph L0 hu i j nb nc nd na ι I parameter endpoint bi bj lg vb vc vd w hz
  kernel_admissible := by
    intro parameter endpoint extra hz
    obtain ⟨bi, bj, lg, vb, vc, vd, w, rfl⟩ := lmExtra_eta L0 i j nb nc nd na extra
    have h := I.kernel_adm parameter endpoint bi bj lg vb vc vd w hz.2.2.2
    convert h using 2
    exact Fin.append_right _ _ _
  graph_points := fun parameter endpoint hx =>
    lmGraph_points L0 hu i j nb nc nd na ι I parameter endpoint hx

/-- The terminal letter system of the letter. -/
def lmSystem : TerminalLetterSystem L := (lmData L0 hu i j nb nc nd na ι I).toSystem

#print axioms lmSystem

end Hilbert16.TerminalAnnuli
