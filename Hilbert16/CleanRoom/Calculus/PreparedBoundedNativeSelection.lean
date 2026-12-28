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
import Hilbert16.CleanRoom.Calculus.PreparedBoundedNativeClass
import Hilbert16.CleanRoom.Calculus.PreparedInitialReserveClass
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
/-! # A common native answer selected uniformly in its request class -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {members : Fin v → FrameAtom C}
  {growth : Fin v → PacketRequest m n k b → ℝ} {context : PacketData C}

/-- Select the actual answer for each context plan, with bounds chosen from
its working class. An angle already below the class ceiling is retained
at each selected join. Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:34–77,223–241`. -/
theorem exists_commonPreparedAnswers_withReserveClasses (S : PreparedListAnswers V members growth)
    (initial : S.InitialClassesWithReserveBound) :
    ∃ select : ∀ R, CommonPreparedAnswer S R,
      (∀ R, (context.plan R).working.Refines ((select R).working.withItems (context.plan R).working)) ∧
      ∀ R : PacketRequest m n k b,
        ∃ (cap : Fin m → ℝ) (room : Set (ComplexSpace n)) (orders : ℕ)
          (model : PacketRequest m n k b) (reserve : ℝ),
          (∀ j, 0 < cap j) ∧ IsOpen room ∧ Blueprint.complexify b ∈ room ∧
          ∀ R', (context.plan R).working.SameBeforeCeiling (context.plan R').working →
            let a := select R'
            room ⊆ a.working.ordinary.larger ∧
            a.working.jetOrder ≤ orders ∧ a.working.taylorOrder ≤ orders ∧
            model.SameBeforeCeiling a.working ∧ S.reserve a.answer ≤ reserve ∧
            ∀ j ∈ R'.retainedJoins, (context.plan R').working.maximumJoinEpsilon j ≤ cap j →
              a.working.maximumJoinEpsilon j = (context.plan R').working.maximumJoinEpsilon j := by
  classical
  choose cap positive atWords using initial
  choose room orders model reserve opened germ serve using fun Q =>
    atWords Q Q (PacketRequest.SameItems.refl Q)
  let W (R : PacketRequest m n k b) := (context.plan R).working
  let key (R : PacketRequest m n k b) := (W R).unitControls
  let narrowed (R : PacketRequest m n k b) := (W R).lowerAngles (cap (key R)) (positive (key R))
  have same (R : PacketRequest m n k b) : (key R).SameBeforeCeiling (narrowed R) := by
    refine (show (key R).SameBeforeCeiling (W R) from
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩).trans ?_
    exact (W R).sameBeforeCeiling_lowerAngles _ _
  have chooseAt (R : PacketRequest m n k b) :
      ∃ a : CommonPreparedAnswer S R,
        (W R).Refines (a.working.withItems (W R)) ∧
        room (key R) ⊆ a.working.ordinary.larger ∧
        a.working.jetOrder ≤ orders (key R) ∧ a.working.taylorOrder ≤ orders (key R) ∧
        (model (key R)).SameBeforeCeiling a.working ∧ S.reserve a.answer ≤ reserve (key R) ∧
        ∀ j ∈ R.retainedJoins, (W R).maximumJoinEpsilon j ≤ cap (key R) j →
          a.working.maximumJoinEpsilon j = (W R).maximumJoinEpsilon j := by
    obtain ⟨a, working, on, common, extension, joins, covered, jet, taylor, sameClass, bounded⟩ :=
      serve (key R) (narrowed R) (same R) (fun j _ => (W R).lowerAngles_below _ _ j)
    have joined : (narrowed R).retainedJoins = R.retainedJoins := context.availability.initial_joins R
    have paidNative : PaysFiniteRequest (W R) working :=
      ((W R).pays_lowerAngles _ _).trans (pays_of_later extension)
    have paid : PaysFiniteRequest R working := (plannedRequest_pays (context.plan R)).trans paidNative
    refine ⟨⟨a, working, on, common, paid, joins.trans joined⟩, ?_, covered, jet, taylor, sameClass, bounded, ?_⟩
    · obtain ⟨_, retained, _, _, side, angle, _, _, jet, taylor, backstep, small, large, _⟩ := paidNative.refines
      exact ⟨Subset.rfl, retained, Subset.rfl, fun _ h => h, side, angle, fun _ h => h, Subset.rfl,
        jet, taylor, backstep, small, large, fun _ h => h⟩
    · intro j held capped
      have retained : j ∈ (narrowed R).retainedJoins := joined.symm ▸ held
      have kept := le_antisymm (extension.1.2.2.2.2.2.1 j) (extension.2.1 j retained)
      exact kept.trans (min_eq_left capped)
  choose select paid roomFits jets taylor classes bounds exactAngle using chooseAt
  refine ⟨select, paid, fun R => ⟨cap (key R), room (key R), orders (key R), model (key R), reserve (key R),
    positive (key R), opened (key R), germ (key R), ?_⟩⟩
  intro R' agrees
  have keyEq : key R' = key R := agrees.unitControls_eq
  rw [← keyEq]
  exact ⟨roomFits R', jets R', taylor R', classes R', bounds R', exactAngle R'⟩

#print axioms exists_commonPreparedAnswers_withReserveClasses

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
