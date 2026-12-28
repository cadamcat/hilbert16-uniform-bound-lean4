import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.ItemGuardCopy
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Atoms
import Hilbert16.FramePolynomial.Pending.PayloadPlannedEstimates.Losses
/-! # Payload differentiated bounds and responses

Source: 03-separation.tex:91–112,174–205;
04-calculus.tex:46–77,95–127,245–313,407–452.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial.PayloadPlannedEstimates
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Keep the background formula, cutoff and zero child on the admitted fringe.
See 03-separation.tex:115–147 and 04-calculus.tex:141–158. -/
def payloadBackgroundTransition {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundTransition T E l sign j M H K) :
    UniformBackgroundTransition T (fun i => payloadEvaluation A p Z (E i))
      l sign j M H K :=
  ItemGuard.backgroundTransition (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.backgroundTransition (framePolyCore A p) (framePolyInitialSourceDomains A p) U)

/-- Retain the differentiated background coefficient on the same owning fringe.
See 03-separation.tex:115–147 and 04-calculus.tex:141–158. -/
def payloadBackgroundLabelTransition {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation (framePolyCore A p) (T.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val}
    {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundLabelTransition T E l sign j α M H K) :
    UniformBackgroundLabelTransition T (fun i => payloadEvaluation A p Z (E i))
      l sign j α M H K :=
  ItemGuard.backgroundLabelTransition (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.backgroundLabelTransition (framePolyCore A p) (framePolyInitialSourceDomains A p) U)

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

def payloadResponse {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation (framePolyPayloadCore A p Z) (T.test i)}
    (P : FlagPacketResponse T (fun i => originalFlag A p Z (seed i))) : FlagPacketResponse T seed :=
  ItemGuard.response (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) (ItemGuard.response (framePolyCore A p) (framePolyInitialSourceDomains A p) P)

theorem response_transition_truncation {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation (framePolyPayloadCore A p Z) (T.test i)}
    (P : FlagPacketResponse T (fun i => originalFlag A p Z (seed i)))
    (t : TransitionRequest m) (ht : t ∈ R.transitions) :
    ((payloadResponse A p Z P).bounds.transition t ht).truncation =
      (P.bounds.transition t ht).truncation :=
  (ItemGuard.response_transition_truncation (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)
    (ItemGuard.response (framePolyCore A p) (framePolyInitialSourceDomains A p) P) t ht).trans
    (ItemGuard.response_transition_truncation (framePolyCore A p) (framePolyInitialSourceDomains A p) P t ht)

theorem response_background_truncation {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation (framePolyPayloadCore A p Z) (T.test i)}
    (P : FlagPacketResponse T (fun i => originalFlag A p Z (seed i)))
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (matchAt : t.Matches sign j 0) :
    ((payloadResponse A p Z P).bounds.background_transition l sign j t ht matchAt).truncation =
      (P.bounds.background_transition l sign j t ht matchAt).truncation :=
  (ItemGuard.response_background_truncation (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)
    (ItemGuard.response (framePolyCore A p) (framePolyInitialSourceDomains A p) P) l sign j t ht matchAt).trans
    (ItemGuard.response_background_truncation (framePolyCore A p) (framePolyInitialSourceDomains A p) P l sign j t ht matchAt)

theorem response_growth {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    {R : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation (framePolyPayloadCore A p Z) (T.test i)}
    (P : FlagPacketResponse T (fun i => originalFlag A p Z (seed i)))
    (L : PacketRequest m n k b) (K : ℝ)
    (hg : PacketLabelGrowth P.family P.evaluation L K) :
    PacketLabelGrowth (payloadResponse A p Z P).family (payloadResponse A p Z P).evaluation L K :=
  ItemGuard.response_growth (framePolyGuardedCore A p) (framePolyPayloadLists A p Z)
    (ItemGuard.response (framePolyCore A p) (framePolyInitialSourceDomains A p) P)
    (ItemGuard.response_growth (framePolyCore A p) (framePolyInitialSourceDomains A p) P hg)

end Hilbert16.FramePolynomial.PayloadPlannedEstimates
