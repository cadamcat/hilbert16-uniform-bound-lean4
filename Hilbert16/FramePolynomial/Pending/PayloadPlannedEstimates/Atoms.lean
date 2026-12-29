import Hilbert16.Blueprint.Controls
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.ItemGuardCopy
/-! # Payload flags, source mechanisms and formula atoms

Source: 03-separation.tex:91–112,174–205;
04-calculus.tex:46–77,95–127,245–313,407–452.
-/

noncomputable section
namespace Hilbert16.FramePolynomial.PayloadPlannedEstimates
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

def payloadEvaluation {C : PacketCore Tag F n b} (A : PacketTuple C s)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (framePolyCore A p) T) :
    PacketEvaluation (framePolyPayloadCore A p Z) T :=
  framePolyPayloadEvaluation A p Z (framePolyGuardedEvaluation A p E)

/-- The copied evaluation has the lifts of the original one. -/
theorem payloadEvaluation_lift {C : PacketCore Tag F n b} (A : PacketTuple C s)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation (framePolyCore A p) T) :
    (payloadEvaluation A p Z E).lift = E.lift :=
  (funext fun sign => funext fun j =>
    itemGuardEvaluation_lift (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) _ sign j).trans
    (funext fun sign => funext fun j =>
      itemGuardEvaluation_lift (framePolyCore A p) (framePolyInitialSourceDomains A p) E sign j)

def originalFlag {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagEvaluation (framePolyPayloadCore A p Z) T) :
    PacketFlagEvaluation (framePolyCore A p) T :=
  ItemGuard.originalFlag (framePolyCore A p) (framePolyInitialSourceDomains A p) (ItemGuard.originalFlag (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) E)

/-- The flags read on the original core have the same lifts. -/
theorem originalFlag_lift {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s)
    (Z : ItemDomainLists m n b) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketFlagEvaluation (framePolyPayloadCore A p Z) T) : (originalFlag A p Z E).lift = E.lift :=
  (ItemGuard.originalFlag_lift (framePolyCore A p) (framePolyInitialSourceDomains A p) _).trans
    (ItemGuard.originalFlag_lift (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) E)

theorem payloadGrowth {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R L : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {K : ℝ} (P : PacketLabelGrowth T E L K) :
    PacketLabelGrowth T (fun i => payloadEvaluation A p Z (E i)) L K :=
  ItemGuard.growth (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.growth (framePolyCore A p) (framePolyInitialSourceDomains A p) P)

end Hilbert16.FramePolynomial.PayloadPlannedEstimates
