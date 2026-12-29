import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.Plan
/-! # Guarded polynomial plans on the context frame

Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313.
-/

noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- The plan of the frame polynomial core, read on the guarded core: the guarded control
plan overlaid with the same context plan at the prepared source request. Its working
request, comparisons and truncations are literally those of the original plan.
Source: 04-calculus.tex:95–127,245–313. -/
def framePolyGuardedPlan (A : PacketTuple C s) (p : PacketPolynomial s) (D : PacketData C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (R : PacketRequest m n k b) : PlannedPacketRequest (framePolyGuardedCore A p) R :=
  itemGuardPlan (framePolyInitialSourceDomains A p) (framePolyPlan A p D prepare refines Q hQ R)

/-- The guarded polynomial core on the original context frame.
Source: 04-calculus.tex:95–109,245–313. -/
def framePolyGuardedAtom (A : PacketTuple C s) (p : PacketPolynomial s) : FrameAtom C :=
  itemGuardAtom (framePolyAtom A p) (framePolyInitialSourceDomains A p)

/-- Keep the original recipe sources and copy its target evaluations to the
guarded core. Source: 04-calculus.tex:95–127,245–313. -/
def framePolyGuardedRecipe (A : PacketTuple C s) (p : PacketPolynomial s)
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    (ρ : SeedRecipe Src prepare refines (framePolyAtom A p)) :
    SeedRecipe Src prepare refines (framePolyGuardedAtom A p) :=
  itemGuardRecipe ρ (framePolyInitialSourceDomains A p)

end Hilbert16.FramePolynomial
