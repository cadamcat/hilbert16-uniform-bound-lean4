import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextBaseGuardCore
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.GuardedPlan
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.Pending.ContextPayloadLists
import Hilbert16.FramePolynomial.SourceItemCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Polynomial cores retaining complete context payloads

Source: 03-separation.tex:91–112,149–204;
04-calculus.tex:46–77,95–127,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Choose one finite assignment retaining the original polynomial source lists
and the complete supplied context payload, before either request is chosen.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
def framePolyPayloadLists (A : PacketTuple C s) (p : PacketPolynomial s)
    (X : ItemDomainLists m n b) : ItemDomainLists m n b :=
  Classical.choose (frameContextPayloadLists_exists C (framePolyGuardedCore A p)
    (framePolyInitialSourceDomains A p) X)

/-- Retain the whole guarded polynomial core, append guards of the chosen
payload, then complete source lists for that decorated core.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,245–313. -/
def framePolyPayloadCore (A : PacketTuple C s) (p : PacketPolynomial s)
    (X : ItemDomainLists m n b) : PacketCore Tag F n b :=
  frameSourceItemCore (frameContextBaseGuardCore (framePolyGuardedCore A p)
    (framePolyPayloadLists A p X))

/-- The fitted control plan on the same source trees and ordinary domain.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
def framePolyPayloadControlPlan (A : PacketTuple C s) (p : PacketPolynomial s)
    (X : ItemDomainLists m n b) (R : PacketRequest m n k b) :
    PlannedPacketRequest (framePolyPayloadCore A p X) R :=
  itemGuardPlan (framePolyPayloadLists A p X) (framePolyGuardedControlPlan A p R)

/-- The plan of the guarded polynomial core, read on the payload core: the payload control
plan overlaid with the same actual context plan at the prepared source request. Its working
request, comparisons and truncations are literally those of the original plan.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313. -/
def framePolyPayloadPlan (A : PacketTuple C s) (p : PacketPolynomial s)
    (X : ItemDomainLists m n b) (D : PacketData C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (R : PacketRequest m n k b) : PlannedPacketRequest (framePolyPayloadCore A p X) R :=
  itemGuardPlan (framePolyPayloadLists A p X) (framePolyGuardedPlan A p D prepare refines Q hQ R)

/-- Copy the original guarded evaluation, preserving every raw function,
lift and cutoff evaluation on the same tests.
Source: 04-calculus.tex:95–127,245–313. -/
def framePolyPayloadEvaluation (A : PacketTuple C s) (p : PacketPolynomial s)
    (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (framePolyGuardedCore A p) T) :
    PacketEvaluation (framePolyPayloadCore A p X) T :=
  itemGuardEvaluation (framePolyGuardedCore A p) (framePolyPayloadLists A p X) E

/-- The payload core on the original context frame.
Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,245–313. -/
def framePolyPayloadAtom (A : PacketTuple C s) (p : PacketPolynomial s)
    (X : ItemDomainLists m n b) : FrameAtom C :=
  itemGuardAtom (framePolyGuardedAtom A p) (framePolyPayloadLists A p X)

/-- Keep the same recipe sources and copy its actual target evaluations to
the payload core, with the same lift identities.
Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,245–313. -/
def framePolyPayloadRecipe (A : PacketTuple C s) (p : PacketPolynomial s)
    (X : ItemDomainLists m n b)
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    (ρ : SeedRecipe Src prepare refines (framePolyGuardedAtom A p)) :
    SeedRecipe Src prepare refines (framePolyPayloadAtom A p X) :=
  itemGuardRecipe ρ (framePolyPayloadLists A p X)

end Hilbert16.FramePolynomial
