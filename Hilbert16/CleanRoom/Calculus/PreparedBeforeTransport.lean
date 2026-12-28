import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.ReindexedTests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ControlledPacketStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.RequestRooms.AngularRooms
/-! # Transport of a prepared interval under restrictions
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι κ : Type}
  {A : ControlledPacketTests F b R ι} {reserve : ℝ}

def PreparedBeforeData.reindex {nonnegative : 0 ≤ reserve} (P : PreparedBeforeData A reserve nonnegative)
    (index : κ → ι) : PreparedBeforeData (A.reindex index) reserve nonnegative where
    reference := P.reference.reindex index
    angular := by
      obtain ⟨p, weight, rooms⟩ := P.angular
      exact ⟨p, weight, fun a => rooms (index a)⟩
    sidePower := fun a => P.sidePower (index a)
    workingAnchor := fun a => P.workingAnchor (index a)
    freeLog := fun a => P.freeLog (index a)
    anchor := fun a => P.anchor (index a)
    marks := fun a => P.marks (index a)
    backgrounds := fun a => P.backgrounds (index a)
    usable := fun a => P.usable (index a)
    retainedJoin := fun a => P.retainedJoin (index a)
    explicit := fun a => P.explicit (index a)
    floor := fun a => P.floor (index a)

theorem PreparedBefore.reindex (prepared : PreparedBefore A reserve) (index : κ → ι) :
    PreparedBefore (A.reindex index) reserve := by
  obtain ⟨nonnegative, ⟨P⟩⟩ := prepared
  exact ⟨nonnegative, ⟨P.reindex index⟩⟩

/-- Move the prepared reference to the cut of a later reading family on
the same paths. Preserve the earlier angles and error modulus. -/
theorem PreparedBeforeData.onLaterSubset {nonnegative : 0 ≤ reserve}
    (P : PreparedBeforeData A reserve nonnegative) {B : ControlledPacketTests F b R ι}
    (path : ∀ i, (B.test i).path = (A.test i).path)
    (later : ∀ i, (A.test i).workingAnchor ≤ (B.test i).workingAnchor)
    (power : ∀ i, (B.test i).geometry.sidePower = (A.test i).geometry.sidePower)
    (subset : ∀ i sign j, usablePacketBand (B.test i) sign j ⊆ usablePacketBand (A.test i) sign j)
    (retained : ∀ i j, j ∈ R.retainedJoins →
      (B.test i).SameJoinFrom (A.test i) j ((B.test i).workingAnchor - R.backstep)) :
    ∃ Q : PreparedBeforeData B reserve nonnegative,
      (∀ i, (Q.reference.test i).geometry.epsilon = (P.reference.test i).geometry.epsilon) ∧
      (∀ i, (Q.reference.test i).geometry.error = (P.reference.test i).geometry.error) := by
  let anchor (i : ι) := (B.test i).workingAnchor
  let Q := R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)
  let cut (i : ι) := anchor i - Q.backstep
  have room (i : ι) : (P.reference.test i).geometry.commonStart ≤ cut i := by
    rw [P.cut]
    change (A.test i).workingAnchor - R.backstep - reserve ≤ anchor i - (R.backstep + reserve)
    linarith [later i]
  have anchorLate (i : ι) : (P.reference.test i).workingAnchor ≤ anchor i := by
    rw [P.workingAnchor i]
    exact later i
  obtain ⟨earlier⟩ := controlledPacket_startRestriction_exists P.reference cut anchor room anchorLate (fun _ => rfl)
  have angular : earlier.family.InAngularRooms := by
    obtain ⟨p, weight, rooms⟩ := P.angular
    refine ⟨p, weight, fun i => ?_⟩
    let h := earlier.tests i
    obtain ⟨joins, side, upper, buffer, lower⟩ := rooms i
    have oldStart (sign : Bool) (j : Fin m) : ((P.reference.test i).geometry.room sign j).start ≤
        ((earlier.family.test i).geometry.room sign j).start := by
      rw [(P.reference.test i).geometry.common_start, (earlier.family.test i).geometry.common_start, h.start]
      exact room i
    refine ⟨fun j => (congrFun h.epsilon j).trans (joins j), h.sideWeight.trans side, ?_, ?_, ?_⟩
    · intro sign j u past
      have rate := congrArg (fun path : FreePath F => path.rate j u) h.path
      have reference := congrArg (fun path : FreePath F => path.referenceLog j u) h.path
      rw [(h.rooms sign j).2.2.2.1, (h.rooms sign j).2.2.1, (h.rooms sign j).2.2.2.2.2,
        h.constant, rate, reference, h.bufferPower]
      exact upper sign j u ((oldStart sign j).trans_lt past)
    · rw [h.sidePower, h.bufferPower]
      exact buffer
    · intro sign j first u past
      rw [congrArg (fun path : FreePath F => path.rate j u) h.path, (h.rooms sign j).1]
      exact lower sign j first u ((oldStart sign j).trans_lt past)
  refine ⟨{
    reference := earlier.family
    angular := angular
    sidePower := fun i => (earlier.tests i).sidePower.trans ((P.sidePower i).trans (power i).symm)
    workingAnchor := fun i => (earlier.tests i).anchor
    freeLog := fun i => by rw [(earlier.tests i).path, path i]; exact P.freeLog i
    anchor := fun i => by rw [(earlier.tests i).path, path i]; exact P.anchor i
    marks := fun i => by rw [(earlier.tests i).path, path i]; exact P.marks i
    backgrounds := ?_
    usable := ?_
    retainedJoin := ?_
    explicit := ?_
    floor := ?_ }, fun i => (earlier.tests i).epsilon, fun i => (earlier.tests i).error⟩
  · intro i t past
    rw [(earlier.tests i).path, path i]
    exact P.backgrounds i ((sub_le_sub_right (later i) _).trans_lt past)
  · intro i sign j z usable
    have kept := P.usable i sign j (subset i sign j usable)
    refine ⟨?_, ?_⟩
    · rw [(earlier.tests i).domains sign j]
      refine ⟨kept.1, ?_⟩
      have cut := (B.test i).cut_lt_re_of_mem_room usable.1
      change anchor i - (R.backstep + reserve) < z.re
      linarith
    · have h := kept.2
      change signedHeight sign z ≤ ((earlier.family.test i).geometry.room sign j).side z.re
      rw [(earlier.tests i).rooms sign j |>.2.2.1]
      exact h
  · intro i j kept
    obtain ⟨angle, contour⟩ := P.retainedJoin i j kept
    obtain ⟨angleB, contourB⟩ := retained i j kept
    let h := earlier.tests i
    refine ⟨(congrFun h.epsilon j).trans (angle.trans angleB.symm), ?_⟩
    intro sign t past
    obtain ⟨good, collar⟩ := contour sign t ((sub_le_sub_right (later i) _).trans past)
    obtain ⟨goodB, collarB⟩ := contourB sign t past
    exact ⟨(congrFun (h.rooms sign j).2.1 t).trans (good.trans goodB.symm),
      (congrFun (h.rooms sign j).2.2.2.2.1 t).trans (collar.trans collarB.symm)⟩
  · intro i
    rw [(earlier.tests i).path]
    exact (P.explicit i).mono (by linarith [later i])
  · intro i t ht
    rw [(earlier.tests i).path]
    rw [(earlier.tests i).start] at ht
    exact P.floor i t ((room i).trans_lt ht)

/-- Restrict the earlier reference at the same displacement as the reading
family. No common bound on the amount of the start advance is needed. -/
theorem PreparedBefore.onStartRestriction (prepared : PreparedBefore A reserve)
    {anchor : ι → ℝ} (later : ∀ i, (A.test i).workingAnchor ≤ anchor i)
    (advance : ControlledPacketStartRestriction A (fun i => anchor i - R.backstep) anchor) :
    PreparedBefore advance.family reserve := by
  obtain ⟨nonnegative, ⟨P⟩⟩ := prepared
  have subset (i : ι) (sign : Bool) (j : Fin m) :
      usablePacketBand (advance.family.test i) sign j ⊆ usablePacketBand (A.test i) sign j := by
    intro z usable
    have hd := usable.1
    rw [(advance.tests i).domains sign j] at hd
    have hs := usable.2
    rw [(advance.tests i).rooms sign j |>.2.2.1] at hs
    exact ⟨hd.1, hs⟩
  have retained (i : ι) (j : Fin m) (_ : j ∈ R.retainedJoins) :
      (advance.family.test i).SameJoinFrom (A.test i) j ((advance.family.test i).workingAnchor - R.backstep) := by
    let h := advance.tests i
    exact ⟨congrFun h.epsilon j, fun sign t _ =>
      ⟨congrFun (h.rooms sign j).2.1 t, congrFun (h.rooms sign j).2.2.2.2.1 t⟩⟩
  obtain ⟨Q, _, _⟩ := P.onLaterSubset (fun i => (advance.tests i).path)
    (fun i => (later i).trans (advance.tests i).anchor.symm.le) (fun i => (advance.tests i).sidePower) subset retained
  exact ⟨nonnegative, ⟨Q⟩⟩

#print axioms PreparedBefore.reindex
#print axioms PreparedBeforeData.reindex
#print axioms PreparedBeforeData.onLaterSubset
#print axioms PreparedBefore.onStartRestriction

end Hilbert16.CleanRoom
