import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.BranchTubes
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildResponse
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.Retest.FormalArray
/-! # The finite gap probes for analytic operands

The word order determines one positive rate for each packet and a
working class with a bounded reserve. The later transition budgets
are absent from the probe. Their only cost is at their own angles.
Source: `03-separation.tex:91–147,1335–1354`, `04-calculus.tex:46–77,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

structure ChildCut.Fits (Q : ChildCut m k b) (model : PacketRequest m n k b) : Prop where
  ordinary : Q.working.ordinary = model.ordinary
  jet : Q.working.jetOrder ≤ max model.jetOrder model.taylorOrder
  taylor : Q.working.taylorOrder ≤ max model.jetOrder model.taylorOrder

def ChildJetSelectionAt (D : PacketData C) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (N : ℕ) (rate : ℝ)
    (model : PacketRequest m n k b) (cap : Fin m → ℝ) : Prop :=
  ∃ (lead reserve : ℝ),
    0 ≤ lead ∧ 0 ≤ reserve ∧ (∀ j, 0 < cap j) ∧
    ∀ (back : ℝ) {angles : Fin m → ℝ} (_pos : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
      ∃ (Q : ChildCut m k b) (R : PacketRequest m n k b), Q.Fits model ∧
        Q.reserve ≤ reserve ∧ (∀ j, Q.working.maximumJoinEpsilon j = angles j) ∧
        back < Q.working.backstep ∧
        Hilbert16.OrdinaryPacketPackages.wordsUpTo N ⊆ R.derivatives ∧ ChildJetReply D mark Q R rate lead

def ChildJetSelection (D : PacketData C) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (N : ℕ) (rate : ℝ) : Prop :=
  ∃ model cap, ChildJetSelectionAt D mark N rate model cap

def CommonChildSelections (D : PacketData C) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (rate : ℝ) : Prop :=
  ∃ (U : Set (ComplexSpace n)) (cap : Fin m → ℝ), IsOpen U ∧ Blueprint.complexify b ∈ U ∧
    ∀ N, ∃ model : PacketRequest m n k b, U ⊆ model.ordinary.larger ∧ ChildJetSelectionAt D mark N rate model cap

theorem childJetSelection (forward : ForwardContinuation D S) (full : FullForwardData D)
    (prepared : PreparedRetainedReplyInputsInReservedClasses D S)
    (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C)
    (negative : NegativeRateBelowLastAfter D S mark) (N : ℕ) :
    ∃ rate, 0 < rate ∧ ChildJetSelection D mark N rate := by
  have one (j : Fin m) : (0 : ℝ) < (fun _ : Fin m => (1 : ℝ)) j := one_pos
  let initial := windowWordRequest m k b N 0 0 Finset.univ one
  have germ : OrdinaryRequirementsAtGerm initial := fun _ h => (List.not_mem_nil h).elim
  have gaps : GapTransitionsAtBands initial := fun sign j =>
    wordRequest_gaps (m := m) (k := k) (c := b) (N := N) (β := 0)
      (held := Finset.univ) one sign j (Finset.mem_univ j)
  obtain ⟨J, E, room, lead, opened, centre, lead0, atWords⟩ :=
    negative positive pruned initial germ initial.derivatives
  obtain ⟨J', enough, prepare⟩ := prepared initial germ gaps initial.derivatives J E room opened centre
  let words := windowWordRequest m k b N J' 0 Finset.univ one
  have kept : KeepsLabels initial words :=
    ⟨rfl, rfl, rfl, fun _ hw => hw, rfl, rfl, Nat.zero_le _, Nat.zero_le _, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨rate, angle, side, rate0, angle0, decay⟩ := atWords words kept (fun _ hw => hw) enough enough
  obtain ⟨key, bound, _, _, chooseAt⟩ := prepare words kept (fun _ hw => hw) le_rfl le_rfl
  obtain ⟨cap, pos, select⟩ := chooseAt side
  refine ⟨rate, rate0, key.1, fun j => min angle (cap j), lead, max key.2 0, lead0,
    le_max_right _ _, fun j => lt_min angle0 (pos j), ?_⟩
  intro back angles positiveAngles below
  let R := windowWordRequest m k b N J' back Finset.univ positiveAngles
  have same : words.SameBeforeCeiling R :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨demand, Q, keyFit, paid, held⟩ :=
    select R same (fun j _ => (below j).trans (min_le_right _ _)) (sourceCleanupCut C R) angle 1 1
      angle0 one_pos one_pos (sourceCleanupCut_terms C R)
  have late : back < R.backstep := (lt_add_one _).trans_le (le_max_right _ _)
  exact ⟨ChildCut.ofDatum D Q, R, ⟨keyFit.1.ordinary,
    keyFit.1.jetOrder.trans_le (le_max_left _ _), keyFit.1.taylorOrder.trans_le (le_max_right _ _)⟩,
    keyFit.2, fun j => held j (Finset.mem_univ _),
    late.trans_le paid.2.2.1.2.2.2.2.2.2.2.2.2.2.1, Finset.Subset.rfl,
    childJetReply_of_inputs forward full decay same (fun j _ => (below j).trans (min_le_left _ _))
      (gaps.before kept same) paid⟩

#print axioms childJetSelection

end Hilbert16.CleanRoom
