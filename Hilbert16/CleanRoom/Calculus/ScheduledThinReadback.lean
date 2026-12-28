import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReservedWindowReadingRecut
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.ScheduledThinFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ThinnerRooms
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawSourceStartAdvanceData
import Hilbert16.CleanRoom.Tools.JointLawStartAdvanceAt
import Hilbert16.CleanRoom.Tools.JointLawThinnerRooms
/-! # The determinations of a later reading of a thinned reference

The thinning changes neither the path nor the old contours. Restrict
the earlier reference to its selected anchor, then take the literal
working cut. The old flag, including the cutoff jets, restricts to
the new reading on every one of its rooms.
Source: `03-separation.tex:91–147,191–205,276–277`,
`04-calculus.tex:34–77,95–127,223–241,663–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open private alignedInputEvaluation_jet from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
open private restrictedDeterminationValue from Hilbert16.CleanRoom.Tools.JointLawContextStartRecut

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {X : ControlledPacketTests F b W ι}
  {δ : ι → ℝ → ℝ} {a : ι → ℝ} {H : RateThreshold m}

set_option maxHeartbeats 3200000 in
theorem ThinAdmission.readback (T : ThinAdmission X δ) (fit : R.Refines W) (order : R.taylorOrder = W.taylorOrder)
    (same : ∀ i, A.test i = (X.test i).weaken fit) (names : X.threshold = A.threshold)
    (B : ControlledPacketStartRestriction T.family (fun i => a i - W.backstep) a)
    (later : ∀ i, (T.family.test i).workingAnchor ≤ a i)
    (numerical : CommonFar A H)
    (past : ∀ i u, (A.test i).workingAnchor - R.backstep < u → H.Ready (A.test i).path u → a i - R.backstep < u)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i)) :
    let Y := B.family.weaken fit order
    ∃ flags : ∀ i, PacketFlagEvaluation C (Y.test i), FlagSourceStartAdvance seed flags H ∧
      (∀ i, (Y.test i).ordinary = (A.test i).ordinary) ∧ (∀ i, (Y.test i).path = (A.test i).path) := by
  intro Y
  let Z := T.family.weaken fit order
  have cut (i : ι) : PacketTestStartRestriction (Z.test i) (Y.test i) (a i - R.backstep) (a i) :=
    (B.tests i).on_weaker_request fit (later i)
  have path (i : ι) : (Y.test i).path = (A.test i).path := by
    rw [(cut i).path, same i]
    change (T.family.test i).path = (X.test i).path
    rw [T.tests i]
    rfl
  have ordinary (i : ι) : (Y.test i).ordinary = (A.test i).ordinary := by
    rw [(cut i).ordinary, same i]
    change ((T.family.test i).weaken fit).ordinary = _
    rw [T.tests i]
    rfl
  have determine (i : ι) : HEq (Y.test i).geometry.determination (A.test i).geometry.determination := by
    apply (cut i).determination.trans
    rw [same i]
    change HEq (T.family.test i).geometry.determination (X.test i).geometry.determination
    rw [T.tests i]
    exact heq_of_eq (T.narrow i).determination
  have domains (i : ι) (s : Bool) (j : Fin m) :
      ((Y.test i).geometry.room s j).domain ⊆ ((A.test i).geometry.room s j).domain := by
    rw [(cut i).domains, same i]
    apply inter_subset_left.trans
    change (((T.family.test i).weaken fit).geometry.room s j).domain ⊆ _
    rw [T.tests i, PacketTest.weaken_domain, PacketTest.weaken_domain]
    exact inter_subset_inter ((T.narrow i).domains s j) subset_rfl
  have inputs (i : ι) : (A.test i).input = (Y.test i).input := by
    unfold PacketTest.input
    rw [ordinary i, path i]
  let flags (i : ι) : PacketFlagEvaluation C (Y.test i) :=
    Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (seed i) (inputs i) (domains i)
      (fun sign j l z => restrictedDeterminationValue (path i).symm (determine i).symm
        (fun E => (E sign j).background z l))
      (fun sign j l z => restrictedDeterminationValue (path i).symm (determine i).symm
        (fun E => (E sign j).logarithm l z))
  have threshold : Y.threshold = A.threshold := B.threshold.trans (T.threshold.trans names)
  refine ⟨flags, {
    sameInputs := fun i => by
      unfold PacketTest.SameInputs
      rw [ordinary i, path i]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    inside := domains
    sideWeight := ?_
    sidePower := ?_
    epsilon := ?_
    contours := ?_
    defining := ?_
    logarithm := fun i sign j z _ => restrictedDeterminationValue (path i) (determine i)
      (fun E => (E sign j).logarithm j z)
    retainedComparisons := by rw [threshold]; exact fun e he => ⟨e, he, rfl⟩
    sourceComparisons := by rw [threshold]; exact fun e he => ⟨e, he, rfl⟩
    familyReady := fun i u ready => by rwa [threshold, path i] at ready
    numerical := numerical
    past := fun i u late ready => by rw [(cut i).anchor]; exact past i u late ready
    cutoffDomain := fun i c => Subset.rfl
    cutoffJet := fun i c word => congrFun (alignedInputEvaluation_jet (inputs i) ((seed i).cutoff c) Set.Subset.rfl) word
    lifts := fun _ _ _ => rfl }, ordinary, path⟩
  · intro i
    rw [(cut i).sideWeight, same i]
    change (T.family.test i).geometry.sideWeight = _
    rw [T.tests i]
    exact (T.narrow i).sideWeight
  · intro i
    rw [(cut i).sidePower, same i]
    change (T.family.test i).geometry.sidePower = _
    rw [T.tests i]
    exact (T.narrow i).sidePower
  · intro i j
    rw [(cut i).epsilon, same i]
    change (T.family.test i).geometry.epsilon j = _
    rw [T.tests i]
    exact congrFun (T.narrow i).epsilon j
  · intro i s j u _ _
    rw [((cut i).rooms s j).2.1, ((cut i).rooms s j).2.2.1, same i]
    change ((T.family.test i).geometry.room s j).good u = _ ∧ ((T.family.test i).geometry.room s j).side u = _
    rw [T.tests i]
    exact ⟨congrFun ((T.narrow i).good s j) u, congrFun ((T.narrow i).side s j) u⟩
  · intro i s j z _
    rw [(cut i).sideDefining, same i]
    change (T.family.test i).geometry.sideDefining s j z = _
    rw [T.tests i]
    exact congrFun (congrFun (congrFun (T.narrow i).sideDefining s) j) z

#print axioms ThinAdmission.readback

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
