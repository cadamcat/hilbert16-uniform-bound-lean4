import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionReply
import Hilbert16.CleanRoom.Calculus.ScheduledNativeRegistration
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourceLayer
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedListRule
/-! # The source of a member computed from an earlier list

The operand and the new occurrence use the same controls, ordinary
room and reserve. The full numerical contour vector can therefore
be read on the recorded operand without any new selection of angles.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,291–313,356–402,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open ReserveDraft

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {ctx : PacketData C}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}
  {near : Set (ComplexSpace n)} {cap : Fin m → ℝ} {positive : ∀ j, 0 < cap j}

abbrev ReserveDraft.PreparedListAnswerData.cappedMember (S : PreparedListAnswerData V Y G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (inside : (Y e).core.realDomain ⊆ C.realDomain) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :=
  ((S.scheduledScalar shape e).withCarrier (V.toMember (Y e) inside).carrier rfl rfl rfl).withAngularCap
    (shape e) cap positive

/-- Registration on the ordinary room of the answer and at the
actual powers and contour caps of this finite class. -/
def ReserveDraft.PreparedListAnswerData.SourcesAt (S : PreparedListAnswerData V Y G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (inside : (Y e).core.realDomain ⊆ C.realDomain) (ctx : PacketData C)
    (near : Set (ComplexSpace n)) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) : Prop :=
  let P := S.cappedMember shape e inside cap positive
  ∀ a : P.Answer, (P.working a).ordinary.larger ⊆ near →
    ∀ Q : ScheduledWindowCohort P near a ctx.uniform_forward_anchors.rateConstant, Q.HasSource ctx

namespace ListRule

variable (rule : ListRule V Y G Z g) (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v))

set_option maxHeartbeats 3200000 in
theorem extendedSourcesAt (e : Fin w) (x : Fin v)
    (used : x ∈ rule.reads place {e}) (old : (Y x).core.realDomain ⊆ C.realDomain)
    (inside : (extendedList Y Z (place e)).core.realDomain ⊆ C.realDomain)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
    (shapes : ∀ e R Q, R.SameGrowthShape Q → extendedGrowth G g (place e) R = extendedGrowth G g (place e) Q)
    (sources : S.SourcesAt shape x old ctx near cap positive) :
    (rule.extendScheduledData S place).SourcesAt shapes e inside ctx near cap positive := by
  let P := (rule.extendScheduledData S place).cappedMember shapes e inside cap positive
  let B := S.cappedMember shape x old cap positive
  intro a within Q
  let A := a.val.1
  have on := S.on_subset A.inner _ {x} (singleton_subset_iff.mpr used) a.property.1.1
  let b₀ : B.Answer := ⟨(A.inner, a.val.2), on, a.property.2⟩
  let new := extendedList Y Z (place e)
  have frame : SameFrame new.core (Y x).core :=
    ⟨(Y x).background_frame.trans new.background_frame.symm, (Y x).logarithm_frame.trans new.logarithm_frame.symm,
      (Y x).realLift_frame.trans new.realLift_frame.symm, (Y x).freeDomain_frame.trans new.freeDomain_frame.symm⟩
  have fitted : ScheduledWindowCohort.FitsSource P a B b₀ :=
    ⟨⟨le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl⟩, subset_rfl, le_rfl, fun _ _ => le_rfl, rfl⟩
  exact Q.hasSource_of_earlier frame rfl rfl le_rfl subset_rfl fitted (sources b₀ within)

#print axioms extendedSourcesAt

end ListRule
end Hilbert16.CleanRoom.JointGrowth
