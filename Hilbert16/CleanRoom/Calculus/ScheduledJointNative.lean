import Hilbert16.CleanRoom.Calculus.ScheduledGuardedAdvance
import Hilbert16.CleanRoom.Calculus.ScheduledFittedClasses
import Hilbert16.CleanRoom.Calculus.ScheduledJointPlans
/-! # The common native plan of a scheduled list

The scalar reads its actual reserved answer on the earlier context
admission. All occurrences then use the same total backstep and
ordinary room, even when their cuts differ.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–241,505–537,795–817`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C} {growth : PacketRequest m n k b → ℝ}
  {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {ctx : PacketData C}

/-- Pay an additional nonnegative native reserve on the same reply,
retaining the cutoff estimates and the selected cuts. -/
def ScheduledScalarData.withExtra (P : ScheduledScalarData carrier Out growth) :
    ScheduledScalarData carrier Out growth where
  Answer := P.Answer × {x : ℝ // 0 ≤ x}
  working a := P.working a.1
  cuts a := P.cuts a.1
  ordinary a := P.ordinary a.1
  background a := P.background a.1
  reserve a := P.reserve a.1 + a.2.1
  reserve_nonnegative a := add_nonneg (P.reserve_nonnegative a.1) a.2.2
  reply := by
    intro a ι B rooms carried
    let fit := replyReferenceRequest_mono (P.working a.1) (P.reserve_nonnegative a.1)
      (le_add_of_nonneg_right a.2.2)
    have answer := P.reply a.1 ι (B.weaken fit rfl)
      (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) rooms)
      (CarriedFamily.weaken carried fit (fun _ => rfl))
    dsimp only at answer ⊢
    rw [family_weaken_trans B (refines_replyReference (P.working a.1) (P.reserve_nonnegative a.1)) fit rfl rfl] at answer
    exact answer

namespace PreparedListAnswerData

variable (S : PreparedListAnswerData V L G)
  (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
  (inside : ∀ e, (L e).core.realDomain ⊆ C.realDomain)
  (carrierEq : ctx.carrier = V.carrier) (carried : CarriedHistories ctx ctx.availability)
  (select : ∀ R, ScheduledContextAnswer S ctx R)

abbrev memberScalar (e : Fin v) :=
  ((S.scheduledScalar shape e).withCarrier (V.toMember (L e) (inside e)).carrier rfl rfl rfl).withExtra

def selectedMemberPlan (e : Fin v) :
    ScheduledNativePlan ctx (S.memberScalar shape inside e) univ where
  shape := shape e
  first R :=
    (⟨((select R).answer, (S.working (select R).answer).controls.ordinary),
      S.on_subset _ _ _ (subset_univ _) (select R).on, subset_rfl, subset_rfl⟩,
      ⟨ctx.familyReserve R, ctx.familyReserve_nonnegative R⟩)
  paid R := by
    change PaysFiniteRequest R ((S.working (select R).answer).member e)
    rw [(select R).common e]
    exact (plannedRequest_pays (ctx.plan R)).trans (select R).native
  joins R := (congrArg PacketRequest.retainedJoins ((select R).common e)).trans (select R).joins
  within _ := subset_univ _
  same := sameFrame_of_atom (L e)
  carried := carried
  room := congrArg FamilyCarrier.room carrierEq
  background := congrArg FamilyCarrier.background carrierEq
  power := congrArg FamilyCarrier.sidePower carrierEq
  rebox := by
    rintro ⟨⟨⟨a, O⟩, on, small, large⟩, extra⟩ U x y
    exact ⟨(⟨⟨a, U⟩, on, x.trans small, y.trans large⟩, extra), rfl, rfl⟩

end PreparedListAnswerData
end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
