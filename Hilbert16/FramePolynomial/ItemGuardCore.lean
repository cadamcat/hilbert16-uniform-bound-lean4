import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextBaseGuardCore
import Hilbert16.FramePolynomial.SourceItemCore
/-! # One layer of fixed item domains on a packet core

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Add guards of the complete base lists of `X` to a core, then complete its
source lists. Only the finite domain lists change.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
abbrev itemGuardCore (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) : PacketCore Tag F n b :=
  frameSourceItemCore (frameContextBaseGuardCore C X)

/-- Copy an evaluation to the core with one more layer of item domains, keeping
every raw function, lift and cutoff evaluation on the same test.
Source: 04-calculus.tex:95–109,245–313. -/
def itemGuardEvaluation (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) : PacketEvaluation (itemGuardCore C X) T :=
  { E with domain := E.domain }

/-- The copied evaluation has the lifts of the original one. -/
theorem itemGuardEvaluation_lift (C : PacketCore Tag F n b) (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) : (itemGuardEvaluation C X E).lift sign j = E.lift sign j := rfl

/-- A plan reads only the source trees of its core, which one more layer of
item domains keeps. The working request is literally the same.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
def itemGuardPlan {C : PacketCore Tag F n b} (X : ItemDomainLists m n b) {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) : PlannedPacketRequest (itemGuardCore C X) R :=
  { P with }

theorem itemGuardPlan_working {C : PacketCore Tag F n b} (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} (P : PlannedPacketRequest C R) :
    (itemGuardPlan X P).working = P.working := rfl

theorem itemGuardPlan_comparisons {C : PacketCore Tag F n b} (X : ItemDomainLists m n b)
    {R : PacketRequest m n k b} (P : PlannedPacketRequest C R) :
    (itemGuardPlan X P).comparisons = P.comparisons := rfl

/-- One more layer of item domains keeps a packet on its context frame. -/
def itemGuardAtom {C : PacketCore Tag F n b} (Y : FrameAtom C) (X : ItemDomainLists m n b) :
    FrameAtom C where
  core := itemGuardCore Y.core X
  backgroundAtlas_frame := Y.backgroundAtlas_frame
  background_frame := Y.background_frame
  logarithm_frame := Y.logarithm_frame
  realLift_frame := Y.realLift_frame
  freeDomain_frame := Y.freeDomain_frame

/-- Keep the sources of a recipe and copy its target evaluations to the core with
one more layer of item domains. Source: 04-calculus.tex:95–127,245–313. -/
def itemGuardRecipe {C : PacketCore Tag F n b} {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)} {Y : FrameAtom C}
    (ρ : SeedRecipe Src prepare refines Y) (X : ItemDomainLists m n b) :
    SeedRecipe Src prepare refines (itemGuardAtom Y X) where
  sourceCount := ρ.sourceCount
  source := ρ.source
  target R' O hPO T E Es hEs := itemGuardEvaluation Y.core X (ρ.target R' O hPO T E Es hEs)
  target_lifts R' O hPO T E Es hEs sign j := ρ.target_lifts R' O hPO T E Es hEs sign j

end Hilbert16.FramePolynomial
