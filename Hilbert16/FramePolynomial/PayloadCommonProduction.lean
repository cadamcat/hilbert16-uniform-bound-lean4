import Hilbert16.FramePolynomial.CommonSelectedHistories
import Hilbert16.FramePolynomial.PayloadGrowth
/-! # Common anchor families on polynomial payloads -/

noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original polynomial regime is retained after adding fixed payload
domains. Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313. -/
def framePolyPayloadRegime {C : PacketCore Tag F n b} (D : PacketData C)
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b) :
    PacketRegimeWitness (framePolyPayloadCore A p Z) :=
  { polyOrdinaryRegime A p D with }

/-- Actual regime points supply targets at every finite payload request.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313. -/
theorem framePolyPayloadTargets_nonempty {C : PacketCore Tag F n b} (D : PacketData C)
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (R : PacketRequest m n k b) : Nonempty (PacketTargets (framePolyPayloadCore A p Z) R) :=
  (framePolyPayloadRegime D A p Z).targets_nonempty R

end Hilbert16.FramePolynomial
