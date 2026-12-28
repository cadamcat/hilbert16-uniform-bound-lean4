import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledLabelWindow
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
/-! # The source of a joinless strip on a longer list

Pass to an operand at the actual working controls, including
the extra native reserve. Its initial strip reads the same paths
and angles on the same ordinary box.
Source: `03-separation.tex:91–112,142–172,1335–1354`,
`04-calculus.tex:34–77,223–241,291–313,356–432,735–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates ReserveDraft

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {ctx : PacketData C}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 3200000 in
theorem ListRule.extendedJoinlessSources (rule : ListRule V Y G Z g)
    (S : PreparedListAnswerData V Y G) (place : Fin w → Option (Fin v))
    (old : ∀ i, (Y i).core.realDomain ⊆ C.realDomain)
    (inside : ∀ i, (extendedList Y Z (place i)).core.realDomain ⊆ C.realDomain)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
    (shapes : ∀ e R Q, R.SameGrowthShape Q → extendedGrowth G g (place e) R = extendedGrowth G g (place e) Q)
    (sources : ∀ i, (S.memberScalar shape old i).JoinlessSources ctx) (e : Fin w) :
    ((rule.extendScheduledData S place).memberScalar shapes inside e).JoinlessSources ctx := by
  let x := rule.member (place e) rule.top
  have used : x ∈ rule.reads place {e} := ⟨e, mem_singleton e, rule.top, rfl⟩
  let P := (rule.extendScheduledData S place).memberScalar shapes inside e
  let B := S.memberScalar shape old x
  intro bound
  obtain ⟨source, make⟩ := sources x bound
  refine ⟨source, fun area sub a joins within jet taylor angles Q => ?_⟩
  let A := a.1.val.1
  have on := S.on_subset A.inner _ {x} (singleton_subset_iff.mpr used) a.1.property.1.1
  let b₀ : B.Answer := (⟨(A.inner, a.1.val.2), on, a.1.property.2⟩, a.2)
  let new := extendedList Y Z (place e)
  have frame : SameFrame new.core (Y x).core :=
    ⟨(Y x).background_frame.trans new.background_frame.symm, (Y x).logarithm_frame.trans new.logarithm_frame.symm,
      (Y x).realLift_frame.trans new.realLift_frame.symm, (Y x).freeDomain_frame.trans new.freeDomain_frame.symm⟩
  have fitted : ScheduledWindowCohort.FitsSource P a B b₀ :=
    ⟨⟨le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl⟩, subset_rfl, le_rfl, fun _ _ => le_rfl, rfl⟩
  exact Q.hasSource_of_earlier frame rfl rfl le_rfl subset_rfl fitted
    (make area sub b₀ joins within jet taylor angles)

#print axioms ListRule.extendedJoinlessSources

end Hilbert16.CleanRoom.JointGrowth
