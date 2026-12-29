import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.CleanRoom.Tools.JointLawAnsweredDatum
import Hilbert16.CleanRoom.Tools.JointLawRetainedContinuation
import Hilbert16.CleanRoom.Tools.JointLawEvaluationAtSample
import Hilbert16.CleanRoom.Tools.JointLawRealAxisTests
/-! # Complex path lifts of a scalar with answered requests

The context lifts the chosen samples at the marks of their free paths. The answer of the output request holds on the
lifted family itself. Its atoms have at the samples the germs which they have on the original family, and its histories
continue those of the lifted context.
Source: `03-separation.tex:78–112,142–172,187–205,1211–1287`; `04-calculus.tex:34–77,90–158,223–241,663–713,751–817`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- An answer holds on every angular family of its request, on the family itself.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127`. -/
theorem ScalarAnswers.onFamily {chart : FamilyCarrier C} (P : ScalarAnswers chart Out growth) {W : PacketRequest m n k b}
    (answered : ∃ a, P.working a = W) {ι : Type} (A : ControlledPacketTests F b W ι) (angular : A.InAngularRooms)
    (carried : chart.Carries A) (seed : ∀ i, PacketFlagEvaluation Out (A.test i)) :
    ∃ (E : ∀ i, PacketEvaluation Out (A.test i)) (_ : DifferentiatedPacketBounds A E),
      (∀ i, (E i).lift = (seed i).lift) ∧ ∀ Q, Q.Refines W → PacketLabelGrowth A E Q (growth Q) := by
  obtain ⟨a, rfl⟩ := answered
  obtain ⟨O, same, _, grows, _⟩ := P.reply a ι A angular carried seed
  have moved {B : ControlledPacketTests F b (P.working a) ι} (eq : B = A) (E : ∀ i, PacketEvaluation Out (B.test i))
      (bounds : DifferentiatedPacketBounds B E) (lifts : ∀ i sign j, (E i).lift sign j = (seed i).lift sign j)
      (grows' : ∀ Q, Q.Refines (P.working a) → PacketLabelGrowth B E Q (growth Q)) :
      ∃ (E : ∀ i, PacketEvaluation Out (A.test i)) (_ : DifferentiatedPacketBounds A E),
        (∀ i, (E i).lift = (seed i).lift) ∧ ∀ Q, Q.Refines (P.working a) → PacketLabelGrowth A E Q (growth Q) := by
    cases eq
    exact ⟨E, bounds, fun i => funext fun sign => funext (lifts i sign), grows'⟩
  exact moved same O.evaluation O.bounds O.lifts grows

/-- One member of an answered family. -/
abbrev memberState {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation Out (A.test i)) (bounds : DifferentiatedPacketBounds A E) (i : ι) :
    PacketPathState Out :=
  ⟨W, A.reindex fun _ => i, fun _ => E i, bounds.reindex fun _ => i⟩

/-- A member of an answered family is a state of a history, once the context has a history on its path.
Source: `03-separation.tex:91–112,142–147,1211–1287`; `04-calculus.tex:34–77,95–158`. -/
theorem answeredMember {Ctx : PacketData C} {V : PacketPathSupply C Ctx} {P : ScalarAnswers Ctx.carrier Out growth} {W : PacketRequest m n k b}
    (answered : ∃ a, P.working a = W) {ι : Type} {A : ControlledPacketTests F b W ι}
    {E : ∀ i, PacketEvaluation Out (A.test i)} (bounds : DifferentiatedPacketBounds A E)
    (grows : ∀ Q, Q.Refines W → PacketLabelGrowth A E Q (growth Q)) (i : ι) (native : V.History)
    (fit : ControlFit W (V.state native).request)
    (joins : (V.state native).request.retainedJoins = W.retainedJoins)
    (origin : PolynomialStateOnContext (memberState A E bounds i) ((V.state native).family.test ())
      ((V.state native).evaluation ()).lift) :
    ∃ h : AnsweredHistory V P, h.state = memberState A E bounds i := by
  obtain ⟨a, rfl⟩ := answered
  exact ⟨⟨a, _, _, _, native, fit, joins, origin, fun Q small =>
    framePolyLabelGrowth_reindex A E (fun _ => i) Q _ (grows Q small)⟩, rfl⟩

namespace AnsweredSetup

variable {Ctx : PacketData C} {P : ScalarAnswers Ctx.carrier Out growth} (S : AnsweredSetup Ctx P)

theorem plan_answered (R : PacketRequest m n k b) : ∃ a, P.working a = (S.plan R).working := by
  obtain ⟨O, small, large, eq⟩ := S.plan_working R
  obtain ⟨a, atRoom⟩ := S.rooms (S.first R) O small large
  exact ⟨a, atRoom.trans eq.symm⟩

/-- The states which the new scalar has on the histories of a lifted context. -/
def onHistories (_ : AnsweredSetup Ctx P) (V : PacketPathSupply C Ctx) (state : PacketPathState Out) : Prop :=
  ∃ h : AnsweredHistory V P, h.state = state

theorem onHistories_continue (V : PacketPathSupply C Ctx) (carried : CarriedHistories Ctx V) :
    PacketAvailability.ContinuesStates (S.onHistories V) := by
  rintro _ ⟨h, rfl⟩ R later _
  obtain ⟨reached, base, collars, window⟩ := h.continues S.same carried R later
  exact ⟨reached.state, ⟨reached, rfl⟩, base,
    fun sign j held adjacent z present _ => collars sign j held adjacent present, window⟩

/-- The histories of the new scalar together with those on a lifted context. -/
def liftedSupply (V : PacketPathSupply C Ctx) (carried : CarriedHistories Ctx V) : PacketAvailability Out S.plan :=
  S.supply.withContinuedStates (S.onHistories V) (S.onHistories_continue V carried)

theorem liftedSupply_growth (V : PacketPathSupply C Ctx) (carried : CarriedHistories Ctx V) :
    AvailabilityLabelGrowth (S.liftedSupply V carried) growth := by
  refine PacketAvailability.withContinuedStates_growth S.supply (S.onHistories_continue V carried)
    S.states.availability_growth ?_
  rintro _ ⟨h, rfl⟩ L fits
  exact h.measured L fits

variable (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases) (order : ℕ)
  (coherence : PacketCoherence Out order S.plan)

/-- The angular rooms of the new scalar, for the families which the chart of the context carries.
Source: `02-flags.tex:659–697`; `04-calculus.tex:46–77,663–673,780–786`. -/
def sampleRooms : SupplyRooms Out (S.datum regime prepare order coherence) where
  holds R ι tests := (∃ p : AngularParameters m,
    (S.plan R).working.minimumSideWeight ≤ p.side ∧ ∀ i, (tests i).InAngularRoomsAt p) ∧
      ∃ A : ControlledPacketTests F b (S.plan R).working ι, A.test = tests ∧ S.chart.Carries A
  family_of _ _ _ h := ⟨h.1, h.2.choose_spec.2.of_tests h.2.choose_spec.1⟩
  selected_angular _ _ A admission _ := ⟨admission.1, A, rfl, admission.2.1⟩

end AnsweredSetup

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}
  {chart : FamilyCarrier C} (P : PreparedScalarAnswers chart Out growth)

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
