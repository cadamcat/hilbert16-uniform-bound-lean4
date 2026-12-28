import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.DerivOutputFit
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardGrowth
import Hilbert16.Retest.FormalArray
/-! # Finite source closure for derivative outputs

Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:46–77,95–127,245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.IndependentDerivatives Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The source plan of a request `L` with the labels, uses and transitions of the source plan of
`r` is closed under itself: its labels and uses lie in those of `L`. -/
theorem sourceClosed_local {Tag : Type} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (r L : PacketRequest m n k b)
    (hLlabels : L.labels = (buildInitialSourcePlan C r).working.labels)
    (hLuses : L.domainUses = (buildInitialSourcePlan C r).working.domainUses)
    (hLtrans : L.transitions = r.transitions) :
    (buildInitialSourcePlan C L).working.labels ⊆ L.labels ∧
      ∀ u ∈ (buildInitialSourcePlan C L).working.domainUses, u ∈ L.domainUses :=
  sourcePlan_closed C r L hLlabels hLuses hLtrans

/-- Ordinary room fits pass to a later request whose new labels, transitions, uses and
requirements are among those of another later request with the same earlier request. -/
theorem fits_of_new_subset {Tag : Type} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R A B : PacketRequest m n k b} (h : OrdinaryRoomFits C R A)
    (hl : ∀ x ∈ B.labels, x ∉ R.labels → x ∈ A.labels)
    (ht : ∀ t ∈ B.transitions, t ∉ R.transitions → t ∈ A.transitions)
    (hu : ∀ u ∈ B.domainUses, u ∉ R.domainUses → u ∈ A.domainUses)
    (hq : ∀ U ∈ B.ordinaryDomainRequirements, U ∉ R.ordinaryDomainRequirements →
      U ∈ A.ordinaryDomainRequirements) :
    OrdinaryRoomFits C R B := by
  obtain ⟨f1, f2, f3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    refine f1 sign α hα ?_
    rcases hnew with ⟨h1, h2⟩ | ⟨u, hu', hu2, hs, hl'⟩ | ⟨t, ht', ht2, rest⟩
    · exact Or.inl ⟨hl _ h1 h2, h2⟩
    · exact Or.inr (Or.inl ⟨u, hu u hu' hu2, hu2, hs, hl'⟩)
    · exact Or.inr (Or.inr ⟨t, ht t ht' ht2, ht2, rest⟩)
  · intro U hU hnot
    exact f2 U (hq U hU hnot) hnot
  · intro U hU
    apply f3 U
    rcases hU with ⟨t, ht', ht2, hdom⟩ | ⟨x, hx', hx2, hdom⟩ | ⟨u, hu', hu2, hdom⟩
    · exact Or.inl ⟨t, ht t ht' ht2, ht2, hdom⟩
    · exact Or.inr (Or.inl ⟨x, hl x hx' hx2, hx2, hdom⟩)
    · exact Or.inr (Or.inr ⟨u, hu u hu' hu2, hu2, hdom⟩)


end Hilbert16.InversePackets.DatumEstimates.DerivativeMonotoneForward
