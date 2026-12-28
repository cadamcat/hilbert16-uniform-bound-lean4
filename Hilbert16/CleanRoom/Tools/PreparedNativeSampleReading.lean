import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedNativeSampleGeometry
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.SharedRoomTests
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreeRules
import Hilbert16.CleanRoom.Tools.JointLawSampleGeometryOnOriginalPath
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.CleanRoom.Tools.PreparedNativeSampleInput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Native sampling on an admitted literal reading -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : RoomComplexPathSupply C D}
  {q W : PacketRequest m n k b} {ι : Type} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
  {B : ControlledPacketTests F b (replyReferenceRequest W reserve nonnegative) ι}

local notation "A" => B.weaken (refines_replyReference W nonnegative) rfl

variable {seed : ∀ i : ι, PacketFlagEvaluation C
  ((B.weaken (refines_replyReference W nonnegative) rfl).test i)}

/-- The selected native sample family fixes the later start. The earlier
reference keeps its ordinary geometry and the same determinations. From
the working anchors its bands lie in the native sample bands.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,95–109,695–713`. -/
theorem ReservedNativeSampleCutReply.geometryOnEarlierReference (X : ReservedNativeSampleCutReply V q A seed)
    (shorter : (D.plan q).working.backstep ≤ W.backstep) (i : ι) :
    ∃ G : AngularGeometry (B.test i).path,
      G.commonStart = (X.family.test i).geometry.commonStart - reserve ∧
      G.determination = (B.test i).geometry.determination ∧ G.sideWeight = (B.test i).geometry.sideWeight ∧
      G.sidePower = (B.test i).geometry.sidePower ∧ G.epsilon = (B.test i).geometry.epsilon ∧
      G.constant ≤ max B.commonBound ((1 + (W.backstep - (D.plan q).working.backstep) / min 1 (Real.log 2)) * X.family.commonBound) ∧
      G.error = (B.test i).geometry.error ∧ G.jetOrder = (B.test i).geometry.jetOrder ∧
      G.polylogPower = (B.test i).geometry.polylogPower ∧ G.bufferPower = max (max (B.test i).geometry.bufferPower (X.family.test i).geometry.bufferPower) 6 ∧
      (∀ sign j, (G.room sign j).good = ((B.test i).geometry.room sign j).good ∧
        (G.room sign j).side = ((B.test i).geometry.room sign j).side ∧
        (G.room sign j).domain ⊆ ((B.test i).geometry.room sign j).domain) ∧
      (∀ sign j z, (X.family.test i).geometry.commonStart + W.backstep ≤ z.re → z ∈ (G.room sign j).domain →
        z ∈ ((X.family.test i).geometry.room sign j).domain) ∧
      (∀ sign j u, G.commonStart < u →
        (G.room sign j).upper u ≤ (G.room sign j).side u + 2 * (G.room sign j).sideWidth u ∧
        (G.room sign j).sideWidth u ≤ 2 / (G.constant * (B.test i).path.rate j u *
          (1 + (B.test i).path.referenceLog j u) ^ G.bufferPower)) ∧
      (∀ sign (j : Fin m), j.val = 0 → ∀ u, G.commonStart < u → -(1 / (B.test i).path.rate j u) ≤ (G.room sign j).lower u) ∧
      G.sideDefining = (B.test i).geometry.sideDefining := by
  let delay := W.backstep - (D.plan q).working.backstep
  let factor := 1 + delay / min 1 (Real.log 2)
  have factor_pos : 0 ≤ factor := by
    have d : 0 < min 1 (Real.log 2) := lt_min one_pos (Real.log_pos (by norm_num))
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr shorter) d.le)
  obtain ⟨after, earlier, pays, uncapped⟩ := X.temporary i
  obtain ⟨restored, _, mass, start, _, _, angles, _, _, _, buffer, bands⟩ :=
    (X.family.test i).geometry.exists_onOriginalSamplePath (X.free i).symm (X.referenceLog i).symm
      (((A).test i).geometry.path_start.trans (X.start i))
      (fun sign j => (X.inside i sign j).trans (((A).test i).geometry.path_domain sign j))
      after earlier delay pays uncapped
  have restoredContours sign j u (_ : ((B.test i).geometry.room sign j).start < u) (past : (restored.room sign j).start < u) :
      ((B.test i).geometry.room sign j).good u = (restored.room sign j).good u ∧
      ((B.test i).geometry.room sign j).side u = (restored.room sign j).side u := by
    have onNative : (X.family.test i).geometry.commonStart < u :=
      start.symm.trans_lt ((restored.common_start sign j).symm.trans_lt past)
    obtain ⟨good, side⟩ := X.contours i sign j u onNative
    let data := bands sign j
    exact ⟨good.symm.trans (congrFun data.2.2.2.2.1 u).symm,
      side.symm.trans (congrFun data.2.2.2.2.2.1 u).symm⟩
  have newAngles (j : Fin m) : (B.test i).geometry.epsilon j = restored.epsilon j :=
    (congrFun (angles.trans (X.angles i)) j).symm
  have later : (B.test i).geometry.commonStart ≤ (X.family.test i).geometry.commonStart - reserve := by
    have before := X.start i
    rw [((A).test i).geometry_backstep] at before
    rw [(B.test i).geometry_backstep]
    change (B.test i).workingAnchor - W.backstep ≤ _ at before
    change (B.test i).workingAnchor - (W.backstep + reserve) ≤ _
    linarith
  have starts : (B.test i).geometry.commonStart ≤ restored.commonStart := by
    rw [start]
    linarith
  obtain ⟨G, cut, det, weight, power, angle, K, error, jet, logPower, bp, rooms, sampled, width, root, defining⟩ :=
    exists_chartGeometry_at_sample_range (B.test i).geometry restored restoredContours newAngles starts
      ((X.family.test i).geometry.commonStart - reserve) W.backstep later W.backstep_positive
  refine ⟨G, cut, det, weight, power, angle, ?_, error, jet, logPower, by rw [bp, buffer], rooms, ?_, width, root, defining⟩
  · rw [K, mass]
    exact max_le_max (B.geometry_bound i) (mul_le_mul_of_nonneg_left (X.family.geometry_bound i) factor_pos)
  · intro sign j z afterCut inside
    apply (bands sign j).1
    exact sampled sign j z ((congrArg (fun x => x + W.backstep) start).symm ▸ afterCut) inside

#print axioms ReservedNativeSampleCutReply.geometryOnEarlierReference

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open private geometry_value alignedInputEvaluation_jet from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
open private restrictedDeterminationValue from Hilbert16.CleanRoom.Tools.JointLawContextStartRecut

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {D : PacketData C} {V : RoomComplexPathSupply C D}
  {q W : PacketRequest m n k b} {ι : Type} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
  {B : ControlledPacketTests F b (replyReferenceRequest W reserve nonnegative) ι}

local notation "fit" => refines_replyReference W nonnegative
local notation "A" => B.weaken fit rfl

variable {seed : ∀ i : ι, PacketFlagEvaluation C
  ((B.weaken (refines_replyReference W nonnegative) rfl).test i)}

private theorem sameDetermination_of_geometry_heq {P Q : FreePath F}
    {G : AngularGeometry P} {H : AngularGeometry Q} (path : P = Q) (geometry : HEq G H) :
    HEq G.determination H.determination := by
  subst Q
  exact heq_of_eq (congrArg AngularGeometry.determination (eq_of_heq geometry))

/-- The selected native sample output determines a literal reading of a
narrower carried reference. Its flags are read on the literal cut, and
its bands fit the native evaluation at every sampled ordinate.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,95–109,695–713`. -/
theorem ReservedNativeSampleCutReply.earlierReadingAtSamples (X : ReservedNativeSampleCutReply V q A seed)
    (shorter : (D.plan q).working.backstep ≤ W.backstep) {chart : FamilyCarrier Out}
    (angular : B.InAngularRooms) (held : chart.Carries B)
    (seedOut : ∀ i : ι, PacketFlagEvaluation Out ((B.weaken (refines_replyReference W nonnegative) rfl).test i)) :
    ∃ B' : ControlledPacketTests F b (replyReferenceRequest W reserve nonnegative) ι,
      B'.InAngularRooms ∧ chart.Carries B' ∧
      let read := B'.weaken fit rfl
      ∃ (flags : ∀ i, PacketFlagEvaluation Out (read.test i)),
        FlagSourceStartAdvance seedOut flags X.guard ∧
        (∀ i, (read.test i).ordinary = ((A).test i).ordinary) ∧
        (∀ i, ((A).test i).workingAnchor ≤ (read.test i).workingAnchor) ∧
        (∀ i, (read.test i).geometry.commonStart = (X.family.test i).geometry.commonStart) ∧
        read.threshold = (A).threshold ∧
        (∀ i sign j z, (read.test i).workingAnchor ≤ z.re → z ∈ ((read.test i).geometry.room sign j).domain →
          z ∈ ((X.family.test i).geometry.room sign j).domain) := by
  choose G cut det weight power angle mass error jet poly buffer regions sampled width root defining using X.geometryOnEarlierReference shorter
  have later (i : ι) : (B.test i).geometry.commonStart ≤ (G i).commonStart := by
    have after := X.start i
    rw [((A).test i).geometry_backstep] at after
    rw [(B.test i).geometry_backstep, cut i]
    change (B.test i).workingAnchor - W.backstep ≤ _ at after
    change (B.test i).workingAnchor - (W.backstep + reserve) ≤ _
    linarith
  let K := (1 + (W.backstep - (D.plan q).working.backstep) / min 1 (Real.log 2)) * X.family.commonBound
  let N := max (max B.bufferBound X.family.bufferBound) 6
  have buffers (i : ι) : (G i).bufferPower ≤ N := by
    rw [buffer i]
    exact max_le_max (max_le_max (B.buffer_bound i) (X.family.buffer_bound i)) le_rfl
  obtain ⟨B', tests, threshold, _, Taylor⟩ := ControlledPacketTests.onSubgeometry B G later
    (fun i sign j => (regions i sign j).2.2) det weight angle jet error poly K mass N buffers
  have value (i : ι) {U : Type} (f : ∀ {P : FreePath F}, AngularGeometry P → U) :
      f (B'.test i).geometry = f (G i) := geometry_value (tests i).1 (tests i).2.2.1 f
  have starts (i : ι) : (B'.test i).geometry.commonStart = (X.family.test i).geometry.commonStart - reserve :=
    (value i (fun g => g.commonStart)).trans (cut i)
  have anchors (i : ι) : (B'.test i).workingAnchor = (X.family.test i).geometry.commonStart + W.backstep := by
    rw [(tests i).2.2.2, cut i]
    change _ - reserve + (W.backstep + reserve) = _
    ring
  have advanced (i : ι) : (B.test i).workingAnchor ≤ (B'.test i).workingAnchor := by
    have start := X.start i
    rw [((A).test i).geometry_backstep] at start
    rw [anchors i]
    change (B.test i).workingAnchor - W.backstep ≤ _ at start
    linarith
  have carried : chart.Carries B' := {
    tuned := fun i => by
      rw [(tests i).1]
      exact (held.tuned i).mono (sub_le_sub_right (advanced i) _)
    side_power := fun i => ((value i (fun g => g.sidePower)).trans (power i)).trans_le (held.side_power i)
    references := fun i t past => by
      rw [(tests i).1, (tests i).2.1]
      exact held.references i t ((sub_le_sub_right (advanced i) _).trans_lt past)
    taylor := Taylor _ held.taylor.some }
  have angular' : B'.InAngularRooms := by
    obtain ⟨parameters, paid, inside⟩ := angular
    refine ⟨parameters, paid, fun i => ?_⟩
    refine ⟨fun j => (congrFun ((value i (fun g => g.epsilon)).trans (angle i)) j).trans ((inside i).1 j),
      ((value i (fun g => g.sideWeight)).trans (weight i)).trans (inside i).2.1, ?_, ?_, ?_⟩
    · intro sign j u past
      rw [value i (fun g => (g.room sign j).start), (G i).common_start] at past
      rw [value i (fun g => (g.room sign j).upper u), value i (fun g => (g.room sign j).side u),
        value i (fun g => (g.room sign j).sideWidth u), value i (fun g => g.constant),
        value i (fun g => g.bufferPower), (tests i).1]
      exact width i sign j u past
    · rw [value i (fun g => g.sidePower), value i (fun g => g.bufferPower), power i, buffer i]
      have six : (6 : ℝ) ≤ ((max (max (B.test i).geometry.bufferPower (X.family.test i).geometry.bufferPower) 6 : ℕ) : ℝ) :=
        by exact_mod_cast (le_max_right (max (B.test i).geometry.bufferPower (X.family.test i).geometry.bufferPower) 6)
      linarith [(B.test i).geometry.sidePower_upper]
    · intro sign j first u past
      rw [value i (fun g => (g.room sign j).start), (G i).common_start] at past
      rw [value i (fun g => (g.room sign j).lower u), (tests i).1]
      exact root i sign j first u past
  let read := B'.weaken fit rfl
  have ordinary (i : ι) : (read.test i).ordinary = ((A).test i).ordinary :=
    congrArg (fun T => T.weaken (fit).2.2.2.2.2.2.2.2.1) (tests i).2.1
  have sameRead (i : ι) : ((A).test i).SameInputs (read.test i) := by
    have path : (read.test i).path = ((A).test i).path := (tests i).1
    unfold PacketTest.SameInputs
    rw [path, ordinary i]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have geom (i : ι) : (read.test i).geometry.commonStart = (X.family.test i).geometry.commonStart := by
    change (B'.test i).workingAnchor - W.backstep = _
    rw [anchors i]
    ring
  have subset (i : ι) (sign : Bool) (j : Fin m) :
      ((read.test i).geometry.room sign j).domain ⊆ (((A).test i).geometry.room sign j).domain := by
    intro z inside
    have early := (B'.test i).weaken_domain_subset fit inside
    rw [value i (fun g => (g.room sign j).domain)] at early
    have before := (B'.test i).cut_lt_of_mem_weaken_domain fit inside
    exact (B.test i).mem_weaken_domain fit ((regions i sign j).2.2 early) ((sub_le_sub_right (advanced i) _).trans_lt before)
  have determinations (i : ι) : HEq (read.test i).geometry.determination ((A).test i).geometry.determination := by
    change HEq (B'.test i).geometry.determination (B.test i).geometry.determination
    exact (sameDetermination_of_geometry_heq (tests i).1 (tests i).2.2.1).trans (heq_of_eq (det i))
  have bg (i : ι) (sign : Bool) (j l : Fin m) (z : ℂ) :
      ((read.test i).geometry.determination sign j).background z l = (((A).test i).geometry.determination sign j).background z l :=
    restrictedDeterminationValue (tests i).1 (determinations i) (fun E => (E sign j).background z l)
  have log (i : ι) (sign : Bool) (j l : Fin m) (z : ℂ) :
      ((read.test i).geometry.determination sign j).logarithm l z = (((A).test i).geometry.determination sign j).logarithm l z :=
    restrictedDeterminationValue (tests i).1 (determinations i) (fun E => (E sign j).logarithm l z)
  let input (i : ι) : ((A).test i).input = (read.test i).input := funext (sameRead i).input_eq
  let flags (i : ι) := Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (seedOut i) (input i)
    (fun sign j _ inside => subset i sign j inside) (fun sign j l z => (bg i sign j l z).symm)
    (fun sign j l z => (log i sign j l z).symm)
  have sameThreshold : read.threshold = (A).threshold := threshold
  have advance : FlagSourceStartAdvance seedOut flags X.guard := by
    refine {
      sameInputs := sameRead
      inside := subset
      sideWeight := fun i => (value i (fun g => g.sideWeight)).trans (weight i)
      sidePower := fun i => (value i (fun g => g.sidePower)).trans (power i)
      epsilon := fun i j => congrFun ((value i (fun g => g.epsilon)).trans (angle i)) j
      contours := ?_
      defining := fun i sign j z _ => congrFun (congrFun (congrFun ((value i (fun g => g.sideDefining)).trans (defining i)) sign) j) z
      logarithm := fun i sign j z _ => log i sign j j z
      retainedComparisons := fun e used => ⟨e, sameThreshold.symm ▸ used, rfl⟩
      sourceComparisons := fun e used => ⟨e, sameThreshold ▸ used, rfl⟩
      familyReady := ?_
      numerical := X.numerical
      past := ?_
      cutoffDomain := fun _ _ => Set.Subset.rfl
      cutoffJet := fun i c word => congrFun (alignedInputEvaluation_jet (input i) ((seedOut i).cutoff c) Set.Subset.rfl) word
      lifts := fun _ _ _ => rfl }
    · intro i sign j u _ _
      exact ⟨congrFun ((value i (fun g => (g.room sign j).good)).trans (regions i sign j).1) u,
        congrFun ((value i (fun g => (g.room sign j).side)).trans (regions i sign j).2.1) u⟩
    · intro i u ready
      change B'.threshold.Ready (B'.test i).path u at ready
      change B.threshold.Ready (B.test i).path u
      rwa [threshold, (tests i).1] at ready
    · intro i u before ready
      have ray := (X.ray i u before ready true).1
      rw [(X.family.test i).geometry.common_start, Complex.ofReal_re, ← geom i, (read.test i).geometry_backstep] at ray
      exact ray
  refine ⟨B', angular', carried, flags, advance, ordinary, advanced, geom, sameThreshold, ?_⟩
  intro i sign j z after inside
  have early := (B'.test i).weaken_domain_subset fit inside
  rw [value i (fun g => (g.room sign j).domain)] at early
  change (B'.test i).workingAnchor ≤ z.re at after
  rw [anchors i] at after
  exact sampled i sign j z after early

#print axioms ReservedNativeSampleCutReply.earlierReadingAtSamples

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : RoomComplexPathSupply C D}
  {q W : PacketRequest m n k b} {ι : Type} {A B : ControlledPacketTests F b W ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- Read the native evaluation on the narrowed literal family, which
retains the independent inputs and the same ordinary references. -/
def ReservedNativeSampleCutReply.sampleAtAnchor_onEarlierReading (X : ReservedNativeSampleCutReply V q A seed)
    (shorter : (D.plan q).working.backstep ≤ W.backstep)
    {flags : ∀ i, PacketFlagEvaluation C (B.test i)}
    (advance : SourceFamilyStartAdvance A B X.guard)
    (marks : ∀ i sign j, (flags i).lift sign j = (seed i).lift sign j)
    (ordinary : ∀ i, (B.test i).ordinary = (A.test i).ordinary)
    (starts : ∀ i, (B.test i).geometry.commonStart = (X.family.test i).geometry.commonStart)
    (threshold : B.threshold = A.threshold)
    (inside : ∀ i sign j z, (B.test i).workingAnchor ≤ z.re →
      z ∈ ((B.test i).geometry.room sign j).domain → z ∈ ((X.family.test i).geometry.room sign j).domain) :
    NativeSampleAtAnchor V q B flags where
  native := X.family
  evaluation := X.evaluation
  accepted := X.accepted
  room := X.room
  taylor := X.taylor
  covers := X.covers
  rates := X.rates
  comparisons e used := by
    obtain ⟨entry, present, same⟩ := X.comparisons e used
    exact ⟨entry, threshold.symm ▸ present, same⟩
  free i := (X.free i).trans (advance.sameInputs i).1
  referenceLog i := (X.referenceLog i).trans (advance.sameInputs i).2.1
  ordinary i := (X.ordinary i).trans (advance.sameInputs i).2.2.2.2.2
  reference i := (X.reference i).trans (congrArg OrdinaryTest.real_reference (ordinary i)).symm
  anchor i := by
    have cut := starts i
    rw [(B.test i).geometry_backstep, (X.family.test i).geometry_backstep] at cut
    linarith
  inside := inside
  marks i sign j := (marks i sign j).trans (X.marks i sign j).symm

#print axioms ReservedNativeSampleCutReply.sampleAtAnchor_onEarlierReading

end Hilbert16.CleanRoom.JointGrowth
