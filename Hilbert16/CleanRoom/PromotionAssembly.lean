import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PromotionLayout
import Hilbert16.CleanRoom.PromotionPermutation
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.Segment
/-! # The common independent inputs after promotion

Move the last active input back to its original position among
the exogenous inputs. This permutation commutes with the assembled
projection and at the selected times returns the center anchor.
Source: `05-elimination.tex:84–98,233–245,334–381`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C (e + 1) r} (R : LiftRequest X I L)
  {V : Segment X I E} {M : Layout V e (r + 1)}
  {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ} (ξ : Fin (e + 1))

def promotionPosition : Fin (Y.n + (e + 1)) → Fin (X.n + e) :=
  Fin.append (fun j => Fin.castAdd e (Fin.cast R.center.1.symm j.castSucc))
    (Fin.insertNth (α := fun _ => Fin (X.n + e)) ξ
      (Fin.castAdd e (Fin.cast R.center.1.symm (Fin.last Y.n))) (Fin.natAdd X.n))

def promotionInput : Space (X.n + e) →L[ℝ] Space (Y.n + (e + 1)) :=
  coordinateSelector (𝕜 := ℝ) (R.promotionPosition ξ)

theorem promotionInput_norm (v : Space (X.n + e)) : ‖v‖ ≤ ‖R.promotionInput ξ v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  suffices ∃ l, R.promotionPosition ξ l = j by
    obtain ⟨l, rfl⟩ := this
    exact norm_le_pi_norm (R.promotionInput ξ v) l
  induction j using Fin.addCases with
  | left j =>
    obtain ⟨l, rfl⟩ := (finCongr R.center.1.symm).surjective j
    induction l using Fin.lastCases with
    | last =>
      exact ⟨Fin.natAdd Y.n ξ, by simp only [promotionPosition, Fin.append_right, Fin.insertNth_apply_same, finCongr_apply]⟩
    | cast l =>
      exact ⟨Fin.castAdd (e + 1) l, by simp only [promotionPosition, Fin.append_left, finCongr_apply]⟩
  | right j =>
    exact ⟨Fin.natAdd Y.n (ξ.succAbove j), by
      rw [promotionPosition, Fin.append_right, Fin.insertNth_apply_succAbove]⟩

theorem promotion_position_read (zero : R.mode.fresh = 0) (keep : p.retains)
    (perm : M.perm = promotionOrder zero p ξ) (j : Fin (Y.n + (e + 1))) :
    M.perm (Fin.castAdd X.k (R.promotionPosition ξ j)) =
      p.position (L.perm (Fin.castAdd Y.k j)) := by
  rw [perm]
  induction j using Fin.addCases with
  | left j =>
    rw [promotionPosition, Fin.append_left]
    exact promotionOrder_lower p zero ξ keep j
  | right j =>
    rw [promotionPosition, Fin.append_right]
    rcases Fin.eq_self_or_eq_succAbove ξ j with rfl | ⟨l, rfl⟩
    · rw [Fin.insertNth_apply_same]
      exact promotionOrder_parameter p zero _ keep
    · rw [Fin.insertNth_apply_succAbove]
      exact promotionOrder_extra p zero ξ keep l

theorem promotionInput_anchor (zero : R.mode.fresh = 0) (keep : p.retains)
    (perm : M.perm = promotionOrder zero p ξ) {i t : ℕ}
    (aligned : p.project (E.anchors.point i) = D.anchors.point t) :
    R.promotionInput ξ (M.anchor i) = L.anchor t := by
  funext j
  rw [promotionInput, coordinateSelector_apply, Layout.anchor, R.promotion_position_read ξ zero keep perm,
    ← p.project_position (E.anchors.point i), aligned]
  rfl

theorem promotion_assemble (zero : R.mode.fresh = 0) (keep : p.retains)
    (perm : M.perm = promotionOrder zero p ξ)
    (clock : V.clock = R.clock)
    (idx : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i))
    (i : ℕ) (x : Space (X.n + e)) :
    p.project (M.assemble i x) = L.assemble (time i) (R.promotionInput ξ x) := by
  funext j
  obtain ⟨j, rfl⟩ := L.perm.surjective j
  rw [p.project_position]
  induction j using Fin.addCases with
  | left j =>
    rw [← R.promotion_position_read ξ zero keep perm]
    simp only [Layout.assemble, Equiv.symm_apply_apply, Fin.append_left, promotionInput,
      coordinateSelector_apply]
  | right j =>
    rw [← promotionOrder_free p zero ξ keep j, ← perm]
    simp only [Layout.assemble, Equiv.symm_apply_apply, Fin.append_right]
    have index : V.index i = X.indexAt Y R.center.2.2.2.1 (C.index (time i)) := by
      rw [Segment.index, clock, idx]
      exact R.aligned _
    rw [index]
    exact Endpoint.restrict_anchors R.center.2.2.2.1 R.center.2.2.2.2 (C.index (time i))
      (Fin.natAdd X.n (Fin.cast R.center.2.1.symm j)) (Fin.natAdd Y.n j)
      (.inr (by
        have dim := R.center.1
        simp only [Fin.val_natAdd, Fin.val_cast]
        omega))

#print axioms promotionInput_norm
#print axioms promotion_position_read
#print axioms promotionInput_anchor
#print axioms promotion_assemble

end Hilbert16.CleanRoom.LiftRequest
