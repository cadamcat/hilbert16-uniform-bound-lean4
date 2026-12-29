import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingDonorValues
import Hilbert16.CleanRoom.Calculus.RecedingWindowTrials
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedSuccessor
import Hilbert16.CleanRoom.Tools.JointLawWindowRealGeometry
import Hilbert16.CleanRoom.Calculus.ReservedWindowWorkingSeed
import Hilbert16.CleanRoom.Calculus.AngularFittedRealPool
import Hilbert16.CleanRoom.Calculus.BoundedHistoryReadiness
import Hilbert16.CleanRoom.Calculus.ClippedFreeCalibration
import Hilbert16.CleanRoom.Tools.JointLawWindowReferenceService
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Calculus.AngularPreparedControls
import Hilbert16.CleanRoom.Calculus.ReservedWindowRealReply
import Hilbert16.CleanRoom.Tools.JointLawLiftFamilyReindex
/-! # Exact numerical precision of a selected prepared list member

The singleton reader keeps the selected answer, its reserve, and the
fitted ordinary room. The two rates of the list reply survive that
restriction. Source: 03-separation.tex:91–112,142–172;
04-calculus.tex:42–77,223–241,280–304.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- The rates are read at a selected answer and a prescribed set of
common angles before supplying its admitted family. -/
def PreparedListAnswers.PreciseAt (S : PreparedListAnswers V L G) (a : S.Answer)
    (ε : Fin m → ℝ) (source join : Fin v → ℝ) : Prop :=
  ∀ {w : ℕ} (index : Fin (w + 1) → Fin v) (on : S.On a (range index)) (ι : Type)
    (B : ControlledPacketTests F b (S.admission a) ι),
    B.InAngularRooms → V.carrier.Carries B → (∀ i, (B.test i).geometry.epsilon = ε) →
  let A := B.weaken (refines_replyReference (S.working a).controls (S.reserve_nonnegative a)) rfl
  ∀ seed : ∀ e i, PacketFlagEvaluation (L (index e)).core ((A.withItems ((S.working a).items (index e))).test i),
    (∀ e e' i, (seed e i).lift = (seed e' i).lift) → ∀ δ : ℝ, 0 < δ →
    ListReplyWithPrecision ((S.working a).select index) A (fun e => L (index e))
      (fun e => S.cuts a (index e) (S.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
      (fun e => G (index e)) (fun _ => (S.good a).sets δ) (fun e => source (index e)) (fun e => join (index e))

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
