import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawFittedFamilyReadiness
import Hilbert16.CleanRoom.Tools.JointLawReplyHorizontalPhase
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
/-! # Numerical comparisons of a fitted reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q W : PacketRequest m n k b}
  {old : ControlledPacketTests F b R ℕ} {native : ControlledPacketTests F b W ℕ}
  {A : ControlledPacketTests F b Q ℕ} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- Restrict the original comparisons to the tested rooms of one reply.
The threshold list and its clock name pass through the native and
fitted families, and the analytic phase estimates restrict on each
actual open room. Source: 02-flags.tex:352–364,581–630;
03-separation.tex:91–112,142–147,1335–1374; 04-calculus.tex:34–77. -/
theorem fittedReply_readback (readback : RoomComparisonReadback native A)
    (same : ∀ q, SamePacketPath (native.test q) (A.test q))
    (anchor : ∀ q, (native.test q).workingAnchor ≤ (A.test q).workingAnchor)
    (backstep : Q.backstep ≤ W.backstep) (forward : native.UniformClockFreeThresholds)
    (phase : UniformHorizontalPhase native) (expressions : ExpressionsKept old native)
    (clock : ∃ t ∈ native.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (O : FlagPacketResponse A seed) :
    A.UniformClockFreeThresholds ∧ UniformHorizontalPhase O.family ∧ ExpressionsKept old O.family ∧
      (∃ t ∈ O.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) := by
  have onNative : ExpressionsKept A native := by
    intro e he
    exact ⟨e, readback.threshold ▸ he, rfl⟩
  have toReply : ∀ e ∈ native.threshold.comparisons, ∃ t ∈ O.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    exact O.retained_threshold_expressions e (readback.threshold.symm ▸ he)
  refine ⟨uniformClockFreeThresholds_of_fitted_family forward backstep onNative same anchor, ?_, ?_, ?_⟩
  · exact Hilbert16.CleanRoom.FlagPacketResponse.uniformHorizontalPhase O
      (Hilbert16.CleanRoom.uniformHorizontalPhase_of_restriction phase readback.domains
        (fun q => (same q).2.1.symm) readback.logarithm)
  · intro e he
    obtain ⟨t, ht, et⟩ := expressions e he
    obtain ⟨r, hr, tr⟩ := toReply t ht
    exact ⟨r, hr, et.trans tr⟩
  · obtain ⟨t, ht, htClock⟩ := clock
    obtain ⟨r, hr, tr⟩ := toReply t ht
    exact ⟨r, hr, tr.symm.trans htClock⟩

#print axioms fittedReply_readback

end Hilbert16.CleanRoom.JointGrowth
