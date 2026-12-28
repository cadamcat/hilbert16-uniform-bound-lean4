import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedBoundedMarkedAdmission
import Hilbert16.CleanRoom.Calculus.PreparedInitialReserveClass
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
/-! # Common answers over a fixed class of native working requests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Ctx : PacketData C}

/-- Choose one common working class for a native class before its angles, side weights and backsteps.
The requested angle at each retained join is kept by the selected answer.
Source: `03-separation.tex:91–112,132–147,191–205`; `04-calculus.tex:34–77,223–241`. -/
theorem commonPreparedAnswers_overNativeClass (S : PreparedListAnswers V L G) (R₀ : PacketRequest m n k b) :
    ∃ (ceiling : Fin m → ℝ) (room : Set (ComplexSpace n)) (bound : ℕ) (working : PacketRequest m n k b),
      (∀ j, 0 < ceiling j) ∧ IsOpen room ∧ Blueprint.complexify b ∈ room ∧
      ∀ R : PacketRequest m n k b, R₀.SameBeforeCeiling (Ctx.plan R).working →
        (∀ j ∈ (Ctx.plan R).working.retainedJoins, (Ctx.plan R).working.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ a : CommonPreparedAnswer S R,
          LaterRequestExtension (Ctx.plan R).working a.working ∧
          working.SameBeforeCeiling a.working ∧ room ⊆ a.working.ordinary.larger ∧
          a.working.jetOrder ≤ bound ∧ a.working.taylorOrder ≤ bound ∧
          ∀ j ∈ R.retainedJoins, a.working.maximumJoinEpsilon j = (Ctx.plan R).working.maximumJoinEpsilon j := by
  obtain ⟨ceiling, positive, initial⟩ := S.initial R₀
  obtain ⟨room, opened, centre, bound, working, choose⟩ := initial R₀ (PacketRequest.SameItems.refl R₀)
  refine ⟨ceiling, room, bound, working, positive, opened, centre, fun R same below => ?_⟩
  obtain ⟨a, W, on, common, extension, joins, covered, jet, taylor, sameClass⟩ := choose (Ctx.plan R).working same below
  have requestJoins := Ctx.availability.initial_joins R
  have paid : PaysFiniteRequest R (Ctx.plan R).working := plannedRequest_pays (Ctx.plan R)
  refine ⟨⟨a, W, on, common, paid.trans (pays_of_later extension), joins.trans requestJoins⟩,
    extension, sameClass, covered, jet, taylor, fun j held => ?_⟩
  have native : j ∈ (Ctx.plan R).working.retainedJoins := requestJoins.symm ▸ held
  exact le_antisymm (extension.1.2.2.2.2.2.1 j) (extension.2.1 j native)

/-- The selected common class keeps the reserve bound before its
numerical angles, side weights and backsteps.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77,223–241`. -/
theorem commonPreparedAnswers_overNativeClass_withReserve (S : PreparedListAnswers V L G)
    (initial : S.InitialClassesWithReserveBound) (R₀ : PacketRequest m n k b) :
    ∃ (ceiling : Fin m → ℝ) (room : Set (ComplexSpace n)) (bound : ℕ) (working : PacketRequest m n k b)
      (reserve : ℝ),
      (∀ j, 0 < ceiling j) ∧ IsOpen room ∧ Blueprint.complexify b ∈ room ∧
      ∀ R : PacketRequest m n k b, R₀.SameBeforeCeiling (Ctx.plan R).working →
        (∀ j ∈ (Ctx.plan R).working.retainedJoins, (Ctx.plan R).working.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ a : CommonPreparedAnswer S R,
          LaterRequestExtension (Ctx.plan R).working a.working ∧
          working.SameBeforeCeiling a.working ∧ room ⊆ a.working.ordinary.larger ∧
          a.working.jetOrder ≤ bound ∧ a.working.taylorOrder ≤ bound ∧ S.reserve a.answer ≤ reserve ∧
          ∀ j ∈ R.retainedJoins, a.working.maximumJoinEpsilon j = (Ctx.plan R).working.maximumJoinEpsilon j := by
  obtain ⟨ceiling, positive, chooseClass⟩ := initial R₀
  obtain ⟨room, bound, working, reserve, opened, centre, choose⟩ := chooseClass R₀ (PacketRequest.SameItems.refl R₀)
  refine ⟨ceiling, room, bound, working, reserve, positive, opened, centre, fun R same below => ?_⟩
  obtain ⟨a, W, on, common, extension, joins, covered, jet, taylor, sameClass, coveredReserve⟩ := choose (Ctx.plan R).working same below
  have requestJoins := Ctx.availability.initial_joins R
  have paid : PaysFiniteRequest R (Ctx.plan R).working := plannedRequest_pays (Ctx.plan R)
  refine ⟨⟨a, W, on, common, paid.trans (pays_of_later extension), joins.trans requestJoins⟩,
    extension, sameClass, covered, jet, taylor, coveredReserve, fun j held => ?_⟩
  have native : j ∈ (Ctx.plan R).working.retainedJoins := requestJoins.symm ▸ held
  exact le_antisymm (extension.1.2.2.2.2.2.1 j) (extension.2.1 j native)

#print axioms commonPreparedAnswers_overNativeClass_withReserve
#print axioms commonPreparedAnswers_overNativeClass

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
