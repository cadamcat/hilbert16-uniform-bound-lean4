import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
/-! The quantitative precision of the chosen finite reply.
Source: `03-separation.tex:91–112,1357–1374`; `04-calculus.tex:46–77,95–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {ι : Type}

def ScalarReplyWithPrecision {W : PacketRequest m n k b} (A : ControlledPacketTests F b W ι)
    (cuts : WorkingCuts Out W) (seed : ∀ i, PacketFlagEvaluation Out (A.test i))
    (growth : PacketRequest m n k b → ℝ) (source join : ℝ) : Prop :=
  ∃ O : FlagPacketResponse A seed,
    (source ≤ O.bounds.sourcePrecision ∧ join ≤ O.bounds.joinPrecision) ∧ O.family = A ∧
    PlannedCuts (cuts.plan (R := W) ⟨W.refines_refl, fun _ h => h, le_rfl, le_rfl⟩) O ∧
    (∀ Q, Q.Refines W → PacketLabelGrowth O.family O.evaluation Q (growth Q)) ∧
    ∃ far, CommonFar A far ∧ ResponseAtTargets O far ∧ ResponseSourceLosses O


theorem ScalarReplyWithPrecision.reply {W : PacketRequest m n k b}
    {A : ControlledPacketTests F b W ι} {cuts : WorkingCuts Out W}
    {seed : ∀ i, PacketFlagEvaluation Out (A.test i)} {growth : PacketRequest m n k b → ℝ}
    {source join : ℝ} (precise : ScalarReplyWithPrecision A cuts seed growth source join) :
    ScalarReply A cuts seed growth := by
  obtain ⟨O, _, reply⟩ := precise
  exact ⟨O, reply⟩

end Hilbert16.CleanRoom.JointGrowth
