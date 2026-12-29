import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Atoms
/-! # Payload differentiated bounds and responses

Source: 03-separation.tex:91–112,174–205;
04-calculus.tex:46–77,95–127,245–313,407–452.
-/

noncomputable section
namespace Hilbert16.FramePolynomial.PayloadPlannedEstimates
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Transfer the independent derivative bounds and the numerical source estimates to the
prescribed domains.
See 04-calculus.tex:46–71,95–109,291–313,407–429. -/
def payloadDifferentiatedBounds {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    (B : DifferentiatedPacketBounds T E) :
    DifferentiatedPacketBounds T (fun i => payloadEvaluation A p Z (E i)) :=
  ItemGuard.differentiatedBounds (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.differentiatedBounds (framePolyCore A p) (framePolyInitialSourceDomains A p) B)

/-- The payload bounds use the original finite truncation at every transition. -/
theorem payloadDifferentiatedBounds_transition {C : PacketCore Tag F n b} (A : PacketTuple C s)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)} (B : DifferentiatedPacketBounds T E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) :
    ((payloadDifferentiatedBounds A p Z B).transition t ht).truncation = (B.transition t ht).truncation :=
  (ItemGuard.differentiatedBounds_transition (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) _ t ht).trans
    (ItemGuard.differentiatedBounds_transition (framePolyCore A p) (framePolyInitialSourceDomains A p) B t ht)

/-- The payload bounds use the original finite truncation at every background transition. -/
theorem payloadDifferentiatedBounds_background {C : PacketCore Tag F n b} (A : PacketTuple C s)
    (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)} (B : DifferentiatedPacketBounds T E)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (matchAt : t.Matches sign j 0) :
    ((payloadDifferentiatedBounds A p Z B).background_transition l sign j t ht matchAt).truncation =
      (B.background_transition l sign j t ht matchAt).truncation :=
  (ItemGuard.differentiatedBounds_background (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) _
      l sign j t ht matchAt).trans
    (ItemGuard.differentiatedBounds_background (framePolyCore A p) (framePolyInitialSourceDomains A p) B
      l sign j t ht matchAt)

end Hilbert16.FramePolynomial.PayloadPlannedEstimates
