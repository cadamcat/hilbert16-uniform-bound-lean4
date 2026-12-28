import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.PromotionPassiveFibers
import Hilbert16.CleanRoom.Tools.RestrictionMatchesAlong
import Hilbert16.CleanRoom.Tools.RetainedBackgroundDerivative
import Hilbert16.EliminationNumerics.MonomialTools
/-! # The passive fibers of the two starting expressions

At a primitive chart the backgrounds are ordinary functions.
The shared real retest room identifies their retained germs,
so the retained rows are independent of every added coordinate
on each admitted real room near the ordinary base. This comparison
uses no admission of an arbitrary point to the earlier free room.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D) {sub : ℕ → ℕ}

/-- The selected primitive projections agree as linear functions
once they agree on the actual common open real room. -/
theorem input_eq_of_empty_same (old : E.path = []) (new : D.path = []) (same : p.SameStage sub) :
    D.input = E.input ∘ p.project := by
  obtain ⟨_,_,⟨LE,eqE⟩,_⟩ := E.empty_frame old
  obtain ⟨_,_,⟨LD,eqD⟩,_⟩ := D.empty_frame new
  obtain ⟨r,hr,room⟩ := same.2.2.2.1
  obtain ⟨a,⟨ε,hε,shared⟩,ha⟩ := (room.and (D.anchors.ordinary_converges.eventually (ball_mem_nhds _ hr))).exists
  have eqP : p.project (𝕜 := ℝ) = ⇑p.selector := p.project_eq
  have ord : Continuous D.field.ordinaryInput := (coordinateSelector (Fin.castAdd D.k)).continuous
  have fr : Continuous D.field.freeInput := (coordinateSelector (Fin.natAdd D.n)).continuous
  have nearOrd := (ord.tendsto (D.anchors.point a)).eventually (isOpen_ball.mem_nhds ha)
  have nearFree := (fr.tendsto (D.anchors.point a)).eventually (ball_mem_nhds _ hε)
  have localEq : (⇑LD : Space (D.n+D.k) → Space (n+k)) =ᶠ[𝓝 (D.anchors.point a)] ⇑(LE.comp p.selector) := by
    filter_upwards [nearOrd,nearFree] with x ho hf
    have read := (shared x (mem_ball.mp ho) (mem_ball.mp hf)).2.2.1
    rw [eqD,eqE,eqP] at read
    exact read
  have linearEq : LD = LE.comp p.selector :=
    (LD.hasFDerivAt.congr_of_eventuallyEq localEq.symm).unique (LE.comp p.selector).hasFDerivAt
  rw [eqD,eqE,eqP,linearEq]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The same-stage receipt at two primitive charts implies local
fiber constancy on the newly tested real chart itself. -/
theorem primitive_local_fibers (old : E.path = []) (new : D.path = []) (same : p.SameStage sub) :
    p.LocalFibers := by
  obtain ⟨_,⟨CE,_,_,_,_,_,readE⟩,_⟩ := E.empty_frame old
  obtain ⟨count,⟨CD,_,_,_,_,_,readD⟩,_⟩ := D.empty_frame new
  have input := p.input_eq_of_empty_same old new same
  obtain ⟨r,hr,room⟩ := same.2.2.2.1
  obtain ⟨a,ε,hε,shared⟩ := room.exists
  let U := D.field.core.realDomain ∩ (D.field.ordinaryInput ⁻¹' ball D.b r)
  have ord : Continuous D.field.ordinaryInput := (coordinateSelector (Fin.castAdd D.k)).continuous
  have op : IsOpen U := D.field.core.realDomain_open.inter (isOpen_ball.preimage ord)
  have fiber : p.FibersOn U := by
    constructor
    · intro i x hx y hy pair
      have slot : p.slot i = 0 := Fin.ext (by have := (p.slot i).isLt; omega)
      rw [slot]
      have eq : D.input x = D.input y := by
        rw [input,Function.comp_apply,Function.comp_apply,p.project_eq]
        exact congrArg E.input pair
      exact (D.history.evaluation x hx.1).2.trans ((congrArg P.value eq).trans (D.history.evaluation y hy.1).2.symm)
    · intro i x hx y hy pair
      let x' := Fin.append (D.field.ordinaryInput x) (D.field.freeInput (D.anchors.point a))
      let y' := Fin.append (D.field.ordinaryInput y) (D.field.freeInput (D.anchors.point a))
      have xOrd : D.field.ordinaryInput x' = D.field.ordinaryInput x := by funext j; simp [x',RealPacketField.ordinaryInput]
      have yOrd : D.field.ordinaryInput y' = D.field.ordinaryInput y := by funext j; simp [y',RealPacketField.ordinaryInput]
      have xFree : D.field.freeInput x' = D.field.freeInput (D.anchors.point a) := by funext j; simp [x',RealPacketField.freeInput]
      have yFree : D.field.freeInput y' = D.field.freeInput (D.anchors.point a) := by funext j; simp [y',RealPacketField.freeInput]
      obtain ⟨xd,xe,_,xs,xv⟩ := shared x' (xOrd.symm ▸ hx.2) (by rw [xFree,dist_self]; exact hε)
      obtain ⟨yd,ye,_,ys,yv⟩ := shared y' (yOrd.symm ▸ hy.2) (by rw [yFree,dist_self]; exact hε)
      have pr : p.project x = p.project y := by rwa [p.project_eq]
      have paired : p.project x' = p.project y' := by
        funext j
        refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · simpa only [Retention.project,Fin.append_left,x',y',RealPacketField.ordinaryInput] using
            congrFun pr (Fin.castAdd E.k l)
        · simp [Retention.project,x',y',RealPacketField.freeInput]
      have bg (l : Fin E.m) (dep : l ∉ range E.F.freeNode) :
          D.field.core.realBackgroundFunction x (p.node l) = D.field.core.realBackgroundFunction y (p.node l) := by
        have bx := p.background_eq_of_matches xd xe ⟨xs,xv⟩ l dep
        have by' := p.background_eq_of_matches yd ye ⟨ys,yv⟩ l dep
        have readx : D.field.core.realBackgroundFunction x (p.node l) = D.field.core.realBackgroundFunction x' (p.node l) := by
          rw [(readD x hx.1).2,(readD x' xd).2]
          exact congrArg (fun u => CD.background u (p.node l)) xOrd.symm
        have ready : D.field.core.realBackgroundFunction y (p.node l) = D.field.core.realBackgroundFunction y' (p.node l) := by
          rw [(readD y hy.1).2,(readD y' yd).2]
          exact congrArg (fun u => CD.background u (p.node l)) yOrd.symm
        rw [readx,ready,bx,by',paired]
      have scaleEq : ∀ l : Fin E.m, i ≤ l → D.field.core.realScaleFunction x (p.node l) = D.field.core.realScaleFunction y (p.node l) := by
        apply Hilbert16.EliminationNumerics.downward_induction i (fun l => D.field.core.realScaleFunction x (p.node l) = D.field.core.realScaleFunction y (p.node l))
        intro l _ ih
        by_cases f : l ∈ range E.F.freeNode
        · obtain ⟨j,rfl⟩ := f
          rw [p.freeNode,Target.independent D.field.core x hx.1,Target.independent D.field.core y hy.1]
          simpa only [Retention.project,Fin.append_right] using congrFun pr (Fin.natAdd E.n j)
        have sum : (∑ j, D.F.coefficient (p.node l) j * D.field.core.realScaleFunction x j) =
            ∑ j, D.F.coefficient (p.node l) j * D.field.core.realScaleFunction y j := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases kept : j ∈ range p.node
          · obtain ⟨t,rfl⟩ := kept
            rcases le_or_gt t l with h | h
            · rw [D.F.triangular _ _ (p.node.monotone h),zero_mul,zero_mul]
            · rw [ih t h]
          · rw [p.unused l f j kept,zero_mul,zero_mul]
        have left := Target.dependent D.field.core x hx.1 (p.node l) (p.dependent l f)
        have right := Target.dependent D.field.core y hy.1 (p.node l) (p.dependent l f)
        rw [sum,bg l f] at left
        apply Real.log_injOn_pos
        · rw [D.field.core.realScale_identity x hx.1]; exact Real.exp_pos _
        · rw [D.field.core.realScale_identity y hy.1]; exact Real.exp_pos _
        · exact left.trans right.symm
      change D.field.scale x (p.node i) = D.field.scale y (p.node i)
      rw [RealPacketField.scale_eq_real _ _ hx.1,RealPacketField.scale_eq_real _ _ hy.1]
      exact scaleEq i le_rfl
  intro W
  filter_upwards [W.ordinary_converges.eventually (ball_mem_nhds _ hr)] with a ha
  exact ⟨U,op,⟨W.admissible a,ha⟩,inter_subset_left,fiber⟩

#print axioms input_eq_of_empty_same
#print axioms primitive_local_fibers

end Hilbert16.CleanRoom.Retention
