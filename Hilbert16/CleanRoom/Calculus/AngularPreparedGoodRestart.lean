import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GoodContourPhaseTransfer
import Hilbert16.CleanRoom.Calculus.PreparedWindowLaterAtPower
import Hilbert16.CleanRoom.Calculus.PreparedWindowSuccessorReply
import Hilbert16.CleanRoom.Calculus.SelectedReplyPrecision
import Hilbert16.CleanRoom.Calculus.UniformGoodContourPhase
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReplyStartTransfer
import Hilbert16.RequestRooms.AngularRooms
/-! # Selected successor replies at the same side power -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.InversePackets.DatumEstimates
open scoped Topology
open private logarithm_of_same_determination from Hilbert16.CleanRoom.Tools.JointLawReplyStartTransfer

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {R : PacketRequest m n k b}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

/-- Advance the cut on the same bounded strip, adding the chosen
comparisons to the later test. -/
theorem WindowTrackedPath.exists_restarted_on_goodContours {A : ControlledPacketTests F b R ℕ} {O : StripTests n b ℕ} {box : Set (ComplexSpace n)}
    (T : WindowTrackedPath V near A O box) (angular : A.InAngularRooms) (taylor : Nonempty (OrdinaryTaylorControl A R.taylorOrder))
    (E : ∀ i, PacketFlagEvaluation C (A.test i)) (anchor : ℕ → ℝ) (later : ∀ i, (A.test i).workingAnchor ≤ anchor i)
    (H : RateThreshold m) (diverge : ∀ i e, e ∈ H.comparisons → Tendsto (e.1.eval (A.test i).path) atTop atTop) :
    ∃ (B : ControlledPacketTests F b R ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      WindowTrackedPath V near B O box ∧ B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B R.taylorOrder) ∧
        B.threshold = ⟨H.comparisons ++ A.threshold.comparisons⟩ ∧ (UniformGoodContourPhase A → UniformGoodContourPhase B) ∧
        ∀ i, (seed i).lift = (E i).lift ∧
          PacketTestStartRestriction (A.test i) (B.test i) (anchor i - R.backstep) (anchor i) := by
  obtain ⟨B, seed, tracked, rooms, control, threshold, _, cuts⟩ :=
    T.exists_restarted angular taylor E anchor later H diverge
  refine ⟨B, seed, tracked, rooms, control, threshold, ?_, cuts⟩
  intro phase
  apply uniformGoodContourPhase_of_restriction phase
  · intro i sign j z here
    rw [(cuts i).2.domains sign j] at here
    exact here.1
  · intro i sign j u _
    exact congrFun ((cuts i).2.rooms sign j).2.1 u
  · intro i
    rw [(cuts i).2.path]
  · intro i sign j z _
    exact logarithm_of_same_determination (cuts i).2.path (cuts i).2.determination sign j z

#print axioms WindowTrackedPath.exists_restarted_on_goodContours

end Hilbert16.CleanRoom.JointGrowth
