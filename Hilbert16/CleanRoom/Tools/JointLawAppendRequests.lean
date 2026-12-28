import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Tools.JointLawSampleLocalRawDomains
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Plan
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Request alignment for appending a frame member -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C}
  {W W' : PacketRequest m n k b} {ι : Type}

private theorem background_cast_trans {a c d : ℕ} (H : ControlledBackground a)
    (h : a = c) (h' : c = d) : (H.cast h).cast h' = H.cast (h.trans h') := by
  subst c
  subst d
  rfl

theorem family_weaken_trans {S : PacketRequest m n k b}
    (A : ControlledPacketTests F b W' ι) (h : S.Refines W) (h' : W.Refines W')
    (order : S.taylorOrder = W.taylorOrder) (order' : W.taylorOrder = W'.taylorOrder) :
    (A.weaken h' order').weaken h order = A.weaken (h.trans h') (order.trans order') := by
  dsimp only [ControlledPacketTests.weaken]
  simp only [background_cast_trans, PacketTest.weaken_trans]

/-- If the larger working request keeps the original datum requests and Taylor
order, their cover and room premises pass to the weakened family. -/
theorem append_old_admissions (D : ∀ e, PacketData (Y e).core)
    (Q : Fin t → PacketRequest m n k b) (A : ControlledPacketTests F b W' ι)
    (h : W.Refines W') (order : W.taylorOrder = W'.taylorOrder)
    (fits : ∀ e, ((D e).plan (Q e)).working.Refines W)
    (taylor : ∀ e, ((D e).plan (Q e)).working.taylorOrder = W.taylorOrder)
    (covers : ∀ e, (A.weaken ((fits e).trans h) ((taylor e).trans order)).Covers
      ((D e).plan (Q e)).comparisons)
    (rooms : ∀ e, (D e).familyRooms (Q e) ι
      (A.weaken ((fits e).trans h) ((taylor e).trans order))) :
    (∀ e, ((A.weaken h order).weaken (fits e) (taylor e)).Covers
      ((D e).plan (Q e)).comparisons) ∧
    (∀ e, (D e).familyRooms (Q e) ι ((A.weaken h order).weaken (fits e) (taylor e))) := by
  constructor
  · intro e
    rw [family_weaken_trans]
    exact covers e
  · intro e
    rw [family_weaken_trans]
    exact rooms e

/-- The Taylor order of the polynomial working request is the order of its
planned context request, at the polynomial's prepared input demand. -/
theorem framePoly_plan_taylor (X : PacketTuple C s) (p : PacketPolynomial s) (D : PacketData C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest X p (polyTransitionClosure X p R)).Refines (Q R))
    (R : PacketRequest m n k b) :
    (framePolyPlan X p D prepare refines Q hQ R).working.taylorOrder =
      (D.plan (framePolyBase prepare (Q (framePolyControlPlan X p D R).working) R)).working.taylorOrder :=
  rfl

/-- A prior request with a label absent from the output demand does not refine
the product rule's output overlay, even when both requests refine the base. -/
theorem oldRequest_not_refines_frameOverlay_of_label {S O : PacketRequest m n k b}
    {a : Bool × PacketLabel m} (old : a ∈ W.labels) (missing : a ∉ S.labels) :
    ¬ W.Refines (S.frameOverlay O) :=
  fun h => missing (h.1 old)

/-- Keeping the larger request's numerical controls does not retain its extra
labels when passing to an output overlay. -/
theorem frameOverlay_can_drop_old_label (S : PacketRequest m n k b)
    (a : Bool × PacketLabel m) (missing : a ∉ S.labels) :
    ∃ O : PacketRequest m n k b, S.Refines O ∧ O.taylorOrder = S.taylorOrder ∧
      ¬ O.Refines (S.frameOverlay O) := by
  classical
  let O := { S with labels := insert a S.labels }
  refine ⟨O, ?_, rfl, oldRequest_not_refines_frameOverlay_of_label (W := O) ?_ missing⟩
  · have h := S.refines_refl
    exact ⟨fun _ h => Finset.mem_insert_of_mem h, h.2⟩
  · exact Finset.mem_insert_self _ _

#print axioms append_old_admissions
#print axioms framePoly_plan_taylor
#print axioms frameOverlay_can_drop_old_label

end Hilbert16.CleanRoom.JointGrowth
