import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.ItemGuardCopy
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Atoms
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Formulas
/-! # Payload packet bounds and fixed source losses

Source: 03-separation.tex:91–112,174–205;
04-calculus.tex:46–77,95–127,245–313,407–452.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial.PayloadPlannedEstimates
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- The polynomial with the prescribed ordinary domains retains the uniform estimates.
See 04-calculus.tex:46–71,95–109,291–313,407–429. -/
def payloadUniformBounds {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    (B : UniformPacketBounds T E) :
    UniformPacketBounds T (fun i => payloadEvaluation A p Z (E i)) :=
  ItemGuard.uniformBounds (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.uniformBounds (framePolyCore A p) (framePolyInitialSourceDomains A p) B)

def originalSourceIndex {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {B : UniformPacketBounds T E}
    (q : PacketSourceIndex (payloadUniformBounds A p Z B)) : PacketSourceIndex B :=
  ItemGuard.originalSourceIndex (framePolyCore A p) (framePolyInitialSourceDomains A p) (ItemGuard.originalSourceIndex (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) q)

def originalMechanism {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b) {j : Fin m} :
    SourceMechanism (framePolyPayloadCore A p Z) j → SourceMechanism (framePolyCore A p) j :=
  fun M => ItemGuard.originalMechanism (framePolyCore A p) (framePolyInitialSourceDomains A p) (ItemGuard.originalMechanism (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) M)

theorem mechanism_indices {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {j : Fin m} (M : SourceMechanism (framePolyCore A p) j) :
    originalMechanism A p Z (payloadMechanism A p Z M) = M ∧
    (payloadMechanism A p Z M).joinIndex = M.joinIndex :=
  ⟨(congrArg (ItemGuard.originalMechanism (framePolyCore A p) (framePolyInitialSourceDomains A p)) (ItemGuard.mechanism_indices (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.mechanism (framePolyCore A p) (framePolyInitialSourceDomains A p) M)).1).trans
      (ItemGuard.mechanism_indices (framePolyCore A p) (framePolyInitialSourceDomains A p) M).1,
    (ItemGuard.mechanism_indices (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.mechanism (framePolyCore A p) (framePolyInitialSourceDomains A p) M)).2.trans (ItemGuard.mechanism_indices (framePolyCore A p) (framePolyInitialSourceDomains A p) M).2⟩

theorem sourceIndex_joinIndex {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {B : UniformPacketBounds T E}
    (q : PacketSourceIndex (payloadUniformBounds A p Z B)) :
    q.term.mechanism.joinIndex = (originalSourceIndex A p Z q).term.mechanism.joinIndex :=
  (ItemGuard.sourceIndex_joinIndex (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) q).trans
    (ItemGuard.sourceIndex_joinIndex (framePolyCore A p) (framePolyInitialSourceDomains A p) (ItemGuard.originalSourceIndex (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) q))

def payloadFixedLossData {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {U : UniformPacketBounds T E} (D : FixedSourceLossData T E U) :
    FixedSourceLossData T (fun i => payloadEvaluation A p Z (E i))
      (payloadUniformBounds A p Z U) :=
  ItemGuard.fixedLossData (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.fixedLossData (framePolyCore A p) (framePolyInitialSourceDomains A p) D)


end Hilbert16.FramePolynomial.PayloadPlannedEstimates
