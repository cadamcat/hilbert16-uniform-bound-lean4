import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedCarriedNativeHistories
import Hilbert16.CleanRoom.Calculus.PreparedCarriedNativeTargets
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnalyticPreparedRebase
import Hilbert16.CleanRoom.Tools.JointLawAnsweredHistories
import Hilbert16.CleanRoom.Tools.JointLawControlDemand
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
/-! # Certified rebases of prepared carried native histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)

local notation "supply" => S.nativeBoundedStates.availability
local notation "rate" => Ctx.uniform_forward_anchors.rateConstant

/-- The selected later replies are stored on the same bounded availability as the initial families. -/
abbrev NativeBoundedPreparedRebases : Prop :=
  PreparedCofinalAnalyticRebaseReplies (Out := Out) (Ctx := Ctx) (V := supply) growth S.nativeBoundedBase

/-- Register each later cofinal reply using its measured native side power and its refined ordinary room.
Source: `03-separation.tex:91–112,142–172,1211–1287`; `04-calculus.tex:34–77,223–241`. -/
theorem nativeBoundedPreparedRebases (rebases : CertifiedFamilyRebaseDomains Ctx.uniform_forward_anchors) :
    S.NativeBoundedPreparedRebases := by
  refine S.preparedRebases_withHistoryRegistration (availability := supply)
    (fun h => h.1) (fun _ => rfl) ?_ rebases
  intro old a h request fit joins power subset
  obtain ⟨saved, state, linked⟩ := PreparedAnsweredSetup.stored a h request fit joins
  have bounds : saved.NativeBounds := by
    refine ⟨?_, fun t here => ?_⟩
    · rw [state, linked]
      exact power
    · rw [state, request] at here
      exact old.2.2 t (subset here)
  exact ⟨⟨saved, bounds⟩, state, linked⟩

/-- A common later start stays in the same bounded class and keeps the selected source certificate. -/
theorem NativeBoundedPreparedRebases.withDomains (prepare : S.NativeBoundedPreparedRebases) :
    RebaseWithRoomInclusions supply rate growth S.nativeBoundedCertified True := by
  refine PreparedCofinalAnalyticRebaseReplies.rebaseWithDomains_withSidePower growth
    (base := S.nativeBoundedBase) (fun h => h.1.toNative) (fun _ => rfl) (fun _ => rfl) ?_ prepare
  intro old h native request side
  obtain ⟨saved, state, linked⟩ := PreparedAnsweredSetup.stored old.1.answer h request
    (by rw [native]; exact old.1.fit) (by rw [native]; exact old.1.joins)
  have bounds : saved.NativeBounds := by
    unfold PreparedAnsweredHistory.NativeBounds
    rw [state, linked, native]
    refine ⟨side.trans_le old.2.1, fun t here => ?_⟩
    rw [request] at here
    exact old.2.2 t here
  exact ⟨⟨saved, bounds⟩, state, linked⟩

theorem NativeBoundedPreparedRebases.clause (prepare : S.NativeBoundedPreparedRebases) :
    CertifiedRebaseClause supply rate growth S.nativeBoundedCertified :=
  RebaseWithRoomInclusions.clause (prepare.withDomains S)

#print axioms nativeBoundedPreparedRebases
#print axioms NativeBoundedPreparedRebases.withDomains
#print axioms NativeBoundedPreparedRebases.clause

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup
