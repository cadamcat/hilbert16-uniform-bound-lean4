import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ResidualLog
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.DirectAddedDerivative
import Hilbert16.CleanRoom.Tools.DirectChainNumeric
import Hilbert16.CleanRoom.Tools.DirectChainRealSensitivity
import Hilbert16.CleanRoom.Tools.DirectWidthPartial
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.SingleRecordLayout
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Width sensitivity of the direct one-residual chain on a closed stage

A closed stage reads the old scales through the linear projection to the
retained independent coordinates near its late anchors, so every retained scale
derivative vanishes in an added direction. The derivative test of the direct
one-residual chain then holds on every closed stage which realizes the plan.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:103–175`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W D : Endpoint source} {p : Retention W D}

/-- On a closed stage the retained scales are locally constant in any added
independent direction at all sufficiently late anchors. -/
theorem FrontStage.retained_scale_partial {s : ℕ → ℕ} (here : p.FrontStage s)
    (ξ : Fin (D.n+D.k)) (fresh : ξ ∉ range p.position) :
    ∀ᶠ a in atTop, ∀ i, Target.scalePartial D.field.core (D.anchors.point a)
      (Pi.single ξ 1) (p.node i) = 0 := by
  have matched : p.MatchesAlongFree := here.2.2.1
  let L := coordinateSelector (𝕜 := ℝ) p.position
  have proj : p.project (𝕜 := ℝ) = ⇑L := p.project_eq
  have single : L (Pi.single ξ 1) = 0 := by
    funext j
    have ne : p.position j ≠ ξ := fun e => fresh ⟨j,e⟩
    simp [L, coordinateSelector_apply, Pi.single_eq_of_ne ne]
  filter_upwards [matched D.anchors,here.1.2.1] with a compare anchor i
  have free : p.FreeAdmitted (D.anchors.point a) := by
    unfold FreeAdmitted
    rw [anchor]
    exact ((W.field.core.real_domain_product _).mp (W.anchors.admissible _)).2
  have eq : (fun y => D.field.core.realScaleFunction y (p.node i)) =ᶠ[𝓝 (D.anchors.point a)]
      (fun y => W.field.core.realScaleFunction y i) ∘ L := by
    filter_upwards [compare free] with y hy
    have val := hy.2.2.2.1 i
    rw [RealPacketField.scale_eq_real _ _ hy.1, RealPacketField.scale_eq_real _ _ hy.2.1,proj] at val
    exact val
  have inside := (compare free).self_of_nhds.2.1
  rw [proj] at inside
  have diff := (differentiableAt_pi.mp (W.field.core.realScale_analytic _ inside).differentiableAt) i
  rw [Target.scalePartial,eq.fderiv_eq,fderiv_comp _ diff L.differentiableAt,
    L.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,single,map_zero]

#print axioms FrontStage.retained_scale_partial

end Hilbert16.CleanRoom.Retention

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W : Endpoint source} {R : FloorPlan W}

/-- The one-residual derivative test on every closed stage which realizes the
plan: the logarithmic derivative of the positive width has eventual absolute
value at least one half in its sole added input. -/
def ClosedChainSensitivity (R : FloorPlan W) : Prop :=
  ∀ {U : Type} {Y : Fin (W.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
    (p : Retention W H.endpoint) (s : ℕ → ℕ),
    p.FrontStage s →
    p.node = R.extension.oldNode → p.free = R.free → p.ordinary = R.extension.retainedOrdinary →
    R.addedRows (Y 0).core → R.width.Regular H.endpoint →
    ∀ ξ ∉ range p.position, ∀ᶠ a in atTop,
      R.width.current H.endpoint (B.point a) / 2 ≤
        |fderiv ℝ (R.width.current H.endpoint) (B.point a) (Pi.single ξ 1)|

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected normalized numerical graph gives the needed derivative at
the anchors of a closed stage which realizes the plan. -/
theorem ChainShape.closed_sensitivity (h : R.ChainShape) (one : R.OneResidual) : R.ClosedChainSensitivity := by
  intro U Y B H p s here node free ordinary rows reg ξ outside
  let v : Space (R.extension.ordinaryCount+R.extension.freeCount) := Pi.single ξ 1
  let S := range R.extension.oldNode
  let D := fun a => Target.scalePartial (Y 0).core (B.point a) v
  let G := fun a => Target.backgroundPartial (Y 0).core (B.point a) v
  have card : W.n + p.addedCount + W.k = R.extension.ordinaryCount + R.extension.freeCount := p.addedCount_card
  have oneAdded : p.addedCount = 1 := by unfold OneResidual at one; omega
  have unique (j : Fin (R.extension.ordinaryCount+R.extension.freeCount)) (fresh : j ∉ range p.position) : j = ξ := by
    obtain ⟨i,ei⟩ := (p.mem_extra j).mpr fresh
    obtain ⟨u,eu⟩ := (p.mem_extra ξ).mpr outside
    have same : i = u := Fin.ext (by have := i.isLt; have := u.isLt; omega)
    exact ei.symm.trans (same ▸ eu)
  have ordinaryResidual (j : Fin R.extension.ordinaryCount) (eq : h.ordinary = some j) :
      Fin.castAdd R.extension.freeCount j = ξ := by
    apply unique
    have freshOrd : j ∉ range p.ordinary := by
      rw [ordinary]
      exact h.ordinaryFresh j eq
    exact (Retention.position_ordinary_not_range (p := p) j).mpr freshOrd
  have freeResidual (j : Fin R.extension.freeCount) (fresh : R.extension.signature.freeNode j ∉ S) :
      Fin.natAdd R.extension.ordinaryCount j = ξ := by
    apply unique
    have freshFree : j ∉ range p.free := by
      rw [free]
      rintro ⟨i,rfl⟩
      exact fresh ⟨W.F.freeNode i,R.preserves i⟩
    exact (Retention.position_free_not_range (p := p) j).mpr freshFree
  have old : ∀ᶠ a in atTop, ∀ i ∈ S, D a i = 0 := by
    filter_upwards [Retention.FrontStage.retained_scale_partial here ξ outside] with a ha i hi
    obtain ⟨j,rfl⟩ := hi
    rw [← node]
    exact ha j
  have scales : ∀ᶠ a in atTop, ∀ i, 1 ≤ (Y 0).core.realScaleFunction (B.point a) i := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(tendsto_atTop.1 (B.flag.diverges i)) 1] with a ha
    rw [(Y 0).core.realScale_identity _ (B.admissible a),← B.flag_scale]
    exact ha
  have zero : ∀ᶠ a in atTop, ∀ i, i ∉ S → i ∉ range R.extension.signature.freeNode →
      (∃ j, j ∉ S ∧ i < j) → G a i = 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases fresh : i ∉ S
    · by_cases dep : i ∉ range R.extension.signature.freeNode
      · by_cases later : ∃ j, j ∉ S ∧ i < j
        · have values := (h.row i fresh dep).2 (Or.inr later)
          have model : ∀ (u : Space R.extension.ordinaryCount) (z : Space R.extension.scaleCount),
              R.extension.flag.backgroundValue i (Fin.append u z) = 0 +
                (0 : Space R.extension.ordinaryCount →L[ℝ] ℝ) u := by
            intro u z; simpa using values u z
          filter_upwards [rows.affine_partial_at_anchors B fresh dep 0 0 model] with a ha _ _ _
          exact ha v
        · exact Eventually.of_forall fun _ _ _ e => (later e).elim
      · exact Eventually.of_forall fun _ _ e _ => (dep e).elim
    · exact Eventually.of_forall fun _ e _ _ => (fresh e).elim
  have terminal : ∀ᶠ a in atTop, ∀ i, i ∉ S → i ∉ range R.extension.signature.freeNode →
      (∀ j, j ∉ S → j ≤ i) → 1 ≤ |G a i| := by
    refine eventually_all.mpr fun i => ?_
    by_cases fresh : i ∉ S
    · by_cases dep : i ∉ range R.extension.signature.freeNode
      · by_cases maximal : ∀ j, j ∉ S → j ≤ i
        · have noLast : h.last = none := by
            cases eq : h.last with
            | none => rfl
            | some j =>
              have a := (h.graph.1 j).mpr eq
              have b := h.graph.2.1 j eq i fresh
              exact (dep ⟨j,le_antisymm (maximal _ a) b⟩).elim
          have someOrd := h.terminal.mp noLast
          obtain ⟨j,ord⟩ : ∃ j, h.ordinary = some j := by
            cases eq : h.ordinary with
            | none => exact (someOrd eq).elim
            | some j => exact ⟨j,rfl⟩
          obtain ⟨c,values⟩ := (h.row i fresh dep).1 j ord maximal
          let proj : Space R.extension.ordinaryCount →L[ℝ] ℝ := ContinuousLinearMap.proj j
          filter_upwards [rows.affine_partial_at_anchors B fresh dep c proj values] with a ha _ _ _
          rw [show G a i = proj (packetOrdinaryInput v) from ha v]
          change 1 ≤ |v (Fin.castAdd R.extension.freeCount j)|
          rw [ordinaryResidual j ord]
          simp [v]
        · exact Eventually.of_forall fun _ _ _ e => (maximal e).elim
      · exact Eventually.of_forall fun _ _ e _ => (dep e).elim
    · exact Eventually.of_forall fun _ e _ _ => (fresh e).elim
  have freshScale : ∀ᶠ a in atTop, ∀ i, i ∉ S → 1 ≤ |D a i| := by
    filter_upwards [scales,old,zero,terminal] with a hscale hold hzero hterminal
    apply h.graph.fresh_partial_lower hscale hold _ _ hterminal hzero
    · intro j fresh
      change 1 ≤ |Target.scalePartial (Y 0).core (B.point a) v (R.extension.signature.freeNode j)|
      rw [Target.independent_partial _ (B.admissible a),freeResidual j fresh]
      simp [v]
    · intro i dep
      exact Target.dependent_partial _ (B.admissible a) v i dep
  rcases h.scalar with ⟨all,j,c,ord,rem⟩ | ⟨head,fresh,unit,order,rem⟩
  · filter_upwards [old] with a hold
    have zeroSum : (∑ i, R.exponent i * D a i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hold i (all i),mul_zero]
    have gradient := R.width_partial H rem (B.admissible a) v
    rw [show (∑ i, R.exponent i * Target.scalePartial (Y 0).core (B.point a) v i) = 0 from zeroSum,
      add_zero,Finset.sum_eq_single j] at gradient
    · rw [Pi.single_eq_same,one_mul,ordinaryResidual j ord] at gradient
      simp only [v,Pi.single_eq_same,abs_one,mul_one] at gradient
      rw [gradient.2]
      linarith [gradient.1]
    · intro l _ ne; rw [Pi.single_eq_of_ne ne,zero_mul]
    · simp
  · filter_upwards [old,freshScale] with a hold hnew
    have sum : (∑ i, R.exponent i * D a i) = R.exponent head * D a head := by
      apply Finset.sum_eq_single head
      · intro i _ ne
        by_cases kept : i ∈ S
        · rw [hold i kept,mul_zero]
        · rw [(order i kept).2 ne,zero_mul]
      · simp
    have gradient := R.width_partial H rem (B.admissible a) v
    rw [show (∑ i, R.exponent i * Target.scalePartial (Y 0).core (B.point a) v i) = _ from sum] at gradient
    simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,abs_mul,unit,one_mul] at gradient
    rw [gradient.2]
    exact (by linarith [gradient.1] : R.width.current H.endpoint (B.point a)/2 ≤ R.width.current H.endpoint (B.point a)).trans
      (le_mul_of_one_le_right gradient.1.le (hnew head fresh))

#print axioms ChainShape.closed_sensitivity

end Hilbert16.CleanRoom.FloorPlan
