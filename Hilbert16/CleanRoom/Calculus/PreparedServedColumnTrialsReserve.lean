import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.EnteringPairedTargets
import Hilbert16.CleanRoom.Calculus.EnteringWindowStarts
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceWindowTrials
import Hilbert16.CleanRoom.Calculus.PreparedServedColumnTrials
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowReadingCut
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.RequestRooms.AngularRooms
/-! # The reserved old reply through both column inputs

The longer reference contains the earlier window of the trial.
The served test hits the chosen complex input and the real input
at the old safe column. The old service starts before that column.
Source: `03-separation.tex:91–124,149–172`;
`04-calculus.tex:46–77,101–127,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open scoped ContDiff

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {W : PacketRequest m n k b}
  {ι κ : Type} {A : ControlledPacketTests F b₁ R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power side lead : ℝ} {near near' box : Set (ComplexSpace n)}
  {order jets J : ℕ} {M E : ℝ} {N : Set (Space n)}
  {T : TargetData C (order + 3) J M E N A κ} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
  {D : PreparedReferenceData A reserve nonnegative}

/-- Read every ready target on one old served family with the longer
window and the exact ordinary value at the other real column. -/
theorem ReferenceTrials.PreparedWindowTrialData.exists_reserved_column_trials {span step oldReserve : ℝ}
    (old0 : 0 ≤ oldReserve)
    (fitBack : W.Refines (W.withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)))
    (trials : ReferenceTrials.PreparedWindowTrialData T D box (fun a => (T.point a).re - (span + oldReserve + step)))
    {depth : RayDepth C} (service : WindowServesRoomsAt C mark order power near depth jets
      (W.withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)) side lead)
    (weight : side ≤ R.minimumSideWeight) (joins : ∀ j, 4 * R.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder) (backstep : R.backstep + span ≤ W.backstep)
    (angular : D.reference.InAngularRooms) (shape : LeftSlack.BlockShape F) {inner : ℝ} (less : inner < power)
    (powers : ∀ i, (D.reference.test i).geometry.sidePower ≤ inner)
    (paths : ∀ i, (D.reference.test i).path = (A.test i).path)
    (compact : IsCompact box) (opened : IsOpen near') (inside : box ⊆ near')
    (ordinary : ∀ x ∈ near', (fun j => (x j).re) ∈ C.ordinaryDomain)
    (fit : near' ⊆ near) (oldRoom : near' ⊆ W.ordinary.larger)
    (narrow : trials.strips.width ≤ 1) (u : κ → ℝ)
    (height : ∀ i, |(T.point i).im| ≤ 1) (close : ∀ i, |u i - (T.point i).re| ≤ 1)
    (modulus : VanishingModulus) (short : ∀ i, |u i - (T.point i).re| ≤ modulus.value (T.point i).re)
    {B : ℝ} (B0 : 0 ≤ B)
    (smooth : ∀ i j t, t ∈ uIcc (T.point i).re (u i) → ContDiffAt ℝ (order + 4 : ℕ) (fun s => T.curve i s j) t)
    (bounds : ∀ i j t, t ∈ uIcc (T.point i).re (u i) →
      ‖realJet (order + 4) (fun s => (T.curve i s j : ℂ)) t‖ ≤ B)
    (span0 : 0 < span) (step0 : 0 ≤ step) (stepLead : lead ≤ step) (early : span + oldReserve + step + 3 ≤ reserve) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∃ (ν : Type) (pick : ν → κ) (Y : WindowFrameTrials C near' order (D.reference.reindex (T.member ∘ pick)))
        (S : WindowFrameServing C mark power W Y)
        (long : WindowFrameServing C mark power
          (W.withBackstep (W.backstep + oldReserve) (le_add_of_nonneg_right old0)) Y),
        FloorAfterStarts long.actual ∧ S.actual = long.actual.weaken fitBack rfl ∧
        (∀ a, (S.actual.test a).geometry.commonStart = (T.point (pick a)).re - span) ∧
        (∀ a, Y.sign a = T.sign (pick a) ∧ Y.band a = T.band (pick a) ∧ Y.point a = T.point (pick a)) ∧
        (∀ a, Y.input a = Fin.append (T.target (pick a))
          (fun l => Complex.exp ((A.test (T.member (pick a))).path.freeLog (T.point (pick a)) l))) ∧
        (∀ a, Y.tests.reference a (u (pick a)) = T.curve (pick a) (u (pick a))) ∧
        ∀ a, gate.Ready (A.test (T.member a)).path (T.point a).re → a ∈ Set.range pick := by
  have spanLarge : 0 < span + oldReserve := by linarith
  obtain ⟨clock, prepare⟩ := trials.exists_paired_frame spanLarge step0 compact opened inside ordinary narrow u height close modulus short B0 smooth bounds
  obtain ⟨H₀, common₀, readyClock⟩ := exists_commonFar_clock A clock
  let ξ := {a : κ // H₀.Ready (A.test (T.member a)).path (T.point a).re}
  have before (a : κ) : (A.test (T.member a)).workingAnchor - R.backstep < (T.point a).re :=
    (A.test (T.member a)).cut_lt_re_of_mem_room (T.usable a).1
  obtain ⟨Y, starts, signs, bands, points, input, real, slow, domain⟩ :=
    prepare (Subtype.val : ξ → κ) (fun a => readyClock (T.member a.val) _ (before a.val) a.property)
  let R' := R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)
  let A' := (D.reference.reindex T.member).reindex (Subtype.val : ξ → κ)
  have explicit (a : ξ) : ExplicitPath (A'.test a).path ((A'.test a).workingAnchor - R'.backstep) := by
    change ExplicitRulesTo (D.reference.test (T.member a.val)).path
      ((D.reference.test (T.member a.val)).workingAnchor - R'.backstep)
    rw [← (D.reference.test (T.member a.val)).geometry_backstep, D.cut]
    exact D.explicit (T.member a.val)
  have angular' : A'.InAngularRooms := angular.elim fun p h => ⟨p, h.1, fun a => h.2 (T.member a.val)⟩
  have anchor (a : ξ) : (A'.test a).path.anchor - (W.backstep + oldReserve) ≤ Y.start a := by
    change (D.reference.test (T.member a.val)).path.anchor - (W.backstep + oldReserve) ≤ Y.start a
    rw [paths, starts]
    linarith [(A.test (T.member a.val)).working_anchor_after_tuning, before a.val]
  obtain ⟨H₁, common₁, ν, chosen, long, floor, start, _, cover⟩ :=
    WindowServesRoomsAt.entering_frames_atAnchor_explicit (A := A') service weight joins jet taylor angular' explicit shape
      (inner := inner) less (fun (a : ξ) => powers (T.member a.val)) Y (Y.box_near.trans fit) (Y.box_near.trans oldRoom)
      anchor (span := span + oldReserve) spanLarge.le step0 stepLead (fun a => by rw [starts, points]) slow domain
  let pick : ν → κ := Subtype.val ∘ chosen
  let gate : RateThreshold m := ⟨H₀.comparisons ++ H₁.comparisons⟩
  have clockShort (a : ν) : (long.actual.test a).workingAnchor - W.backstep = (T.point (pick a)).re - span := by
    have same := (long.actual.test a).geometry_backstep
    rw [start, starts] at same
    change (T.point (pick a)).re - (span + oldReserve) =
      (long.actual.test a).workingAnchor - (W.backstep + oldReserve) at same
    linarith
  let S := long.atReadingCut (reserve0 := old0) fitBack
    (fun a => by rw [clockShort]; change _ < (Y.point (chosen a)).re; rw [points]; change (T.point (pick a)).re - span < (T.point (pick a)).re; linarith)
  refine ⟨gate, common₀.append common₁, ν, pick, Y.reindex chosen, S, long, floor, rfl,
    clockShort, fun a => ?_, fun a => input (chosen a), fun a => real (chosen a), ?_⟩
  · exact ⟨congrFun signs (chosen a), congrFun bands (chosen a), congrFun points (chosen a)⟩
  · intro a ready
    obtain ⟨h₀, h₁⟩ := (RateThreshold.ready_append H₀ H₁).mp ready
    let x : ξ := ⟨a, h₀⟩
    have past : (D.reference.test (T.member a)).geometry.commonStart + (span + oldReserve + step) + 3 < (T.point a).re := by
      rw [D.cut]
      linarith [before a]
    have read := cover x (by rw [points]; exact past) (by
      rw [points]
      change H₁.Ready (D.reference.test (T.member a)).path (T.point a).re
      rwa [paths])
    obtain ⟨v, hv⟩ := read
    exact ⟨v, congrArg Subtype.val hv⟩

#print axioms ReferenceTrials.PreparedWindowTrialData.exists_reserved_column_trials

end Hilbert16.CleanRoom
