import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.DirectAddedDerivative
import Hilbert16.CleanRoom.Tools.DirectChainNumeric
import Hilbert16.CleanRoom.Tools.DirectChainSensitivity
import Hilbert16.CleanRoom.Tools.DirectRetainedDerivative
import Hilbert16.CleanRoom.Tools.DirectWidthPartial
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.ResidualGraphTrace
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.SingleRecordLayout
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Actual width sensitivity of the direct one-residual chain

The sole new independent input is the final free or ordinary
residual. All retained scale derivatives vanish in that direction.
The normalized inserted rows have zero derivative until the final
affine ordinary row, which has derivative one. Consecutive unit
edges propagate the derivative to the sole fresh exponent.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:103–175`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W : Endpoint source} {R : FloorPlan W}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected normalized numerical graph gives the needed
actual derivative at its matched, retained reference inputs. -/
theorem ChainShape.actual_sensitivity (h : R.ChainShape) (one : R.OneResidual) : R.ChainSensitivity := by
  intro U Y B H p s chron primitive node free ordinary rows reg ξ outside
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
    filter_upwards [chron.retained_scale_partial primitive ξ outside] with a ha i hi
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

#print axioms ChainShape.actual_sensitivity

end Hilbert16.CleanRoom.FloorPlan
