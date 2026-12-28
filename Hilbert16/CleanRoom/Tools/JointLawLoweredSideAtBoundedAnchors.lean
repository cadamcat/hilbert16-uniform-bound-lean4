import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Tools.JointLawActualOrdinaryTaylor
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideSelectedRooms
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.RequestRooms.AngularRooms
/-! # Lower-power side rooms at bounded later working anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {plan : ∀ Q, PlannedPacketRequest C Q} {V : PacketAvailability C plan} {rate : ℝ}

set_option maxHeartbeats 1500000 in
/-- One uniform delay pays the raised sides of the actual native tests.
Thereafter each selected row can move past its own earlier output
start, while keeping the paid comparison expressions and the exact
native lifts. Its new working anchor has one common upper delay.
Source: 02-flags.tex:581–630,659–697;
03-separation.tex:91–112,142–147,191–205,1335–1392;
04-calculus.tex:34–77,95–158. -/
theorem selectedFamily_onLoweredSideRooms_at_bounded_anchors
    (old : ControlledPacketTests F b R ℕ) (native : SelectedHistoryFamily V rate W)
    (delay : ℝ) (bounded : ∀ i, (native.family.test i).workingAnchor ≤ (old.test i).workingAnchor + delay)
    {w c K : ℝ} (raises : ∀ i, (native.family.test i).geometry.sideWeight ≤ w)
    (constant : 2 * native.family.commonBound ≤ c) (wide : 512 ≤ c) (clearance : 96 * Real.exp 1 ≤ c)
    (low : 2 ≤ K) (decrease : ∀ i, K ≤ (native.family.test i).geometry.sidePower) (minimumBuffer : ℕ) :
    ∃ (power : ℕ) (B : ControlledPacketTests F b W ℕ) (flags : ∀ i, PacketFlagEvaluation C (B.test i)) (laterDelay : ℝ),
      minimumBuffer ≤ power ∧ B.InAngularRooms ∧
      (∀ i, (B.test i).geometry.sideWeight = w ∧ (B.test i).geometry.sidePower = K) ∧ RoomComparisonReadback native.family B ∧
      (∀ i sign j u, (B.test i).geometry.commonStart < u →
        ((B.test i).geometry.room sign j).sideWidth u = 1 / (c * (B.test i).path.rate j u *
          (1 + (B.test i).path.referenceLog j u) ^ power) ∧
        ((B.test i).geometry.room sign j).collarWidth u = (B.test i).geometry.epsilon j / (c * ((B.test i).path.rate j u) ^ 2)) ∧
      ∀ i, SamePacketPath (native.family.test i) (B.test i) ∧
        (native.family.test i).workingAnchor ≤ (B.test i).workingAnchor ∧
        (old.test i).geometry.commonStart ≤ (B.test i).geometry.commonStart ∧
        (B.test i).workingAnchor ≤ (old.test i).workingAnchor + laterDelay ∧
        (flags i).lift = (native.evaluation i).lift ∧
        (B.test i).geometry.epsilon = (native.family.test i).geometry.epsilon ∧
        ∀ sign j u, (B.test i).geometry.commonStart < u →
          ((B.test i).geometry.room sign j).good u = ((native.family.test i).geometry.room sign j).good u := by
  have ordinary := rateGapOrdinaryGrowth_of_first_vertical native.family
    (firstVerticalComparison_of_derivativeTaylor native.family)
  obtain ⟨power, step, A, E, enough, positive, angular, parameters, read, widths, kept, _⟩ :=
    selectedFamily_onLoweredSideRooms_after_common_delay native ordinary raises constant wide clearance low decrease minimumBuffer
  let a (i : ℕ) := max (A.test i).workingAnchor ((old.test i).geometry.commonStart + W.backstep)
  have taylor : Nonempty (OrdinaryTaylorControl A 0) :=
    ordinaryTaylorAt_of_derivativeTaylor A (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨cut, flags, rooms, _, restricted, same⟩ :=
    contextTests_reanchor_at_order A angular E taylor a (fun i => le_max_left _ _)
  have startLater (i : ℕ) : (A.test i).geometry.commonStart ≤ (cut.family.test i).geometry.commonStart := by
    rw [(A.test i).geometry_backstep, (cut.family.test i).geometry_backstep]
    exact sub_le_sub_right ((le_max_left _ _).trans_eq (cut.tests i).anchor.symm) _
  refine ⟨power, cut.family, flags, max (delay + step) (W.backstep - R.backstep), enough,
    rooms, fun i => ⟨(cut.tests i).sideWeight.trans (parameters i).1, (cut.tests i).sidePower.trans (parameters i).2⟩,
    read.trans restricted, ?_, fun i => ?_⟩
  · intro i sign j u past
    rw [congrFun ((cut.tests i).rooms sign j).2.2.2.2.2 u, congrFun ((cut.tests i).rooms sign j).2.2.2.2.1 u,
      (cut.tests i).epsilon, congrArg (fun p : FreePath F => p.rate j u) (cut.tests i).path,
      congrArg (fun p : FreePath F => p.referenceLog j u) (cut.tests i).path]
    exact widths i sign j u ((startLater i).trans_lt past)
  · have anchor : (A.test i).workingAnchor ≤ (cut.family.test i).workingAnchor :=
      (le_max_left _ _).trans_eq (cut.tests i).anchor.symm
    refine ⟨concatenatePath (kept i).1 (same i).2, ?_, ?_, ?_, (same i).1.trans (kept i).2.2.2.1,
      (cut.tests i).epsilon.trans (kept i).2.2.2.2.1, ?_⟩
    · apply le_trans _ anchor
      rw [(kept i).2.1]
      exact le_add_of_nonneg_right ((zero_le_one : (0 : ℝ) ≤ 1).trans positive)
    · rw [(cut.tests i).start]
      exact le_sub_iff_add_le.mpr (le_max_right _ _)
    · rw [(cut.tests i).anchor]
      apply max_le
      · rw [(kept i).2.1]
        have lower := (bounded i)
        linarith only [lower, le_max_left (delay + step) (W.backstep - R.backstep)]
      · rw [(old.test i).geometry_backstep]
        linarith only [le_max_right (delay + step) (W.backstep - R.backstep)]
    · intro sign j u past
      exact (congrFun ((cut.tests i).rooms sign j).2.1 u).trans ((kept i).2.2.2.2.2 sign j u ((startLater i).trans_lt past))

#print axioms selectedFamily_onLoweredSideRooms_at_bounded_anchors

end Hilbert16.CleanRoom.JointGrowth
