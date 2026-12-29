import Hilbert16.FramePolynomial.Pending.MonomialPreparationDomains
import Hilbert16.FrameMaps.FiniteSourcePreparation
/-! # Domain pullbacks for recursive finite source preparations

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,315–354.
-/

noncomputable section
namespace Hilbert16.FramePolynomial.NativeFiniteRooms
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FrameMaps

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every fixed list of domains of generated items has fixed caller lists. -/
def PullsDomains (C : PacketCore Tag F n b)
    (prepare : PacketRequest m n k b → PacketRequest m n k b) : Prop :=
  ∀ Y : ItemDomainLists m n b, ∃ Z : ItemDomainLists m n b,
    ∀ (K L : PacketRequest m n k b) (U : Set (ComplexSpace n)),
      PacketRequest.NewBaseItemDomain C Y (prepare K) (prepare L) U →
      PacketRequest.NewBaseItemDomain C Z K L U

end Hilbert16.FramePolynomial.NativeFiniteRooms
