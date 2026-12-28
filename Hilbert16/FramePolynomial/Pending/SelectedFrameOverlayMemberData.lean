import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Plan
/-!
# Member functions on a selected frame overlay

Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Rewrite hfamily: ControlledPacketTests.weaken and PacketTest.weaken copy
the path, working anchor, input and ordinary value. For the lift use hlifts
at true, and identify P.firstBand with C.firstBand using Fin.ext and the two
firstBand_zero fields. No equality of bounds or whole evaluations is needed. -/
/-- The actual member functions and first-band lifts are retained on a
selected frame overlay, even when the packet core changes.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127. -/
theorem frameSelectedFrameOverlay_memberData
    {C P : PacketCore Tag F n b}
    {plan : ∀ K, PlannedPacketRequest C K} {plan' : ∀ K, PlannedPacketRequest P K}
    {V : PacketAvailability C plan} {V' : PacketAvailability P plan'}
    {c c' : ℝ} {R O : PacketRequest m n k b} (hRO : R.Refines O)
    (S : SelectedHistoryFamily V c O)
    (S' : SelectedHistoryFamily V' c' (R.frameOverlay O))
    (hfamily : S'.family =
      S.family.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
    (hlifts : ∀ q, (S'.evaluation q).lift = (S.evaluation q).lift) :
    ∀ q, (S'.family.test q).path = (S.family.test q).path ∧
      (S'.family.test q).workingAnchor = (S.family.test q).workingAnchor ∧
      (S'.family.test q).input = (S.family.test q).input ∧
      (S'.family.test q).ordinary.value = (S.family.test q).ordinary.value ∧
      (S'.evaluation q).lift true P.firstBand = (S.evaluation q).lift true C.firstBand := by
  intro q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hfamily]
    rfl
  · rw [hfamily]
    rfl
  · rw [hfamily]
    rfl
  · rw [hfamily]
    rfl
  · calc
      (S'.evaluation q).lift true P.firstBand = (S.evaluation q).lift true P.firstBand :=
        congrFun (congrFun (hlifts q) true) P.firstBand
      _ = (S.evaluation q).lift true C.firstBand :=
        congrArg (fun j => (S.evaluation q).lift true j)
          (Fin.ext (P.firstBand_zero.trans C.firstBand_zero.symm))

end Hilbert16.FramePolynomial
