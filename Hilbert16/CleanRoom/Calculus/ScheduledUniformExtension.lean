import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionInitial
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionLater
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReply
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledGatherBackground
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledInternalEntries
import Hilbert16.CleanRoom.Calculus.ScheduledInternalItems
import Hilbert16.CleanRoom.Calculus.ScheduledLaterShape
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
/-! # The short-window precision on a list extended by a finite rule

The old answer is chosen on the union of demands of the active
readers. Its bound applies to each of the actual admitted families.
The rule then spends a fixed part of this bound on the new member.
Source: `03-separation.tex:91–112,142–172,191–205`,
`04-calculus.tex:34–77,223–241,291–313,356–432,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListRule

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
  (rule : ListRule V Y G Z g) (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v))

def TransfersFloors : Prop :=
  ∀ (r : ℝ) (pos : 0 < r), ∃ (s : ℝ) (positive : 0 < s), ∀ (a : ScheduledLongAnswer S w) (part : Set (Fin w)),
    S.FullFloor a.inner (rule.reads place part) r pos →
      (rule.extendScheduledData S place).FullFloor a part s positive

set_option maxHeartbeats 4500000 in
theorem uniformFloors_extend (injective : Function.Injective place)
    (transfer : rule.TransfersFloors S place) (preserves : rule.KeepsHeld)
    (measured : S.UniformFloors) :
    (rule.extendScheduledData S place).UniformFloors where
  initial R := by
    obtain ⟨need, lift⟩ := rule.scheduledInitialWhen S place False R
    obtain ⟨cls, r, pos, paid⟩ := measured.initial need
    obtain ⟨out, _, _, serve⟩ := lift cls _ paid
    obtain ⟨s, positive, extend⟩ := transfer r pos
    refine ⟨out, s, positive, ?_⟩
    intro Q same under
    obtain ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped, reserve, floor⟩ := serve Q same under
    exact ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped, reserve,
      fun h => extend a univ ((floor h False.elim).mono (subset_univ _))⟩
  later A P some on R₀ T := by
    obtain ⟨e₁, he₁⟩ := some
    let asks₀ : ListRequest m n k v b := ⟨R₀.controls, fun x => gatherDemands ((S.working A.inner).items x)
      (fun e => rule.asked x (place e) (R₀.member e)) (rule.readersOf place P x)⟩
    obtain ⟨bound, r, pos, serve⟩ := measured.later A.inner (rule.reads place P)
      ⟨_, mem_reads (rule := rule) he₁ rfl rule.top⟩ on.1 asks₀ (T + w * T)
    obtain ⟨s, positive, extend⟩ := transfer r pos
    refine ⟨bound, s, positive, ?_⟩
    intro R joinsR same jetR taylorR extension held entries
    have memberSame (e : Fin w) (he : e ∈ P) : (R₀.member e).SameListItems (R.member e) := by
      change (R₀.controls.withItems (R₀.items e)).SameListItems (R.controls.withItems (R.items e))
      rw [same e he]
      exact PacketRequest.withItems_sameListItems joinsR
    have memberWords (e : Fin w) (he : e ∈ P) : (R.member e).derivatives = (R₀.member e).derivatives :=
      (congrArg PacketRequest.derivatives (same e he) : (R.items e).derivatives = (R₀.items e).derivatives)
    have askedSame (x : Fin v) : gatherDemands ((S.working A.inner).items x)
        (fun e => rule.asked x (place e) (R.member e)) (rule.readersOf place P x) = asks₀.items x := by
      refine gatherDemands_congr _ _ fun e he X => rule.asked_join_congr x (place e) (memberSame e ?_)
        (memberWords e ?_) X <;>
      · simp only [readersOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at he
        exact he.1
    have orders : max R.controls.jetOrder R.controls.taylorOrder + w * max R.controls.jetOrder R.controls.taylorOrder ≤
        T + w * T := Nat.add_le_add (max_le jetR taylorR) (Nat.mul_le_mul_left _ (max_le jetR taylorR))
    obtain ⟨a', I', on', own, paid, joins, room, read, bounded⟩ :=
      rule.extendedScheduledLater S place injective A.inner A.items P R ⟨e₁, he₁⟩ on.1
        (fun e he => (on.2 e he).1) (fun e he => (on.2 e he).2.1) (fun e he => (on.2 e he).2.2)
        extension False False.elim
        (fun a' => S.FullFloor a' (rule.reads place P) r pos ∧
          ((S.working a').controls.jetOrder ≤ bound ∧ (S.working a').controls.taylorOrder ≤ bound) ∧ S.reserve a' ≤ bound)
        fun asks items _ joinsAsks jetAsks taylorAsks later => by
          obtain ⟨next, ⟨onNext, payment, joins, room⟩, receipt⟩ := serve asks (joinsAsks.trans joinsR)
            (fun x _ => (items x).trans (askedSame x)) (jetAsks.trans orders) (taylorAsks.trans orders) later
            (fun x _ => rule.gatheredInputs preserves S place A P R on extension held entries asks items x)
            (fun x _ => rule.gatheredEntries preserves S place A P R on extension held entries asks items x)
          exact ⟨next, onNext, payment, joins, fun fit _ => room fit, receipt⟩
    exact ⟨⟨a', I'⟩, ⟨⟨on', own⟩, paid, joins, fun fit => room fit False.elim⟩, extend _ P read, bounded⟩

#print axioms uniformFloors_extend

end Hilbert16.CleanRoom.JointGrowth.ListRule
