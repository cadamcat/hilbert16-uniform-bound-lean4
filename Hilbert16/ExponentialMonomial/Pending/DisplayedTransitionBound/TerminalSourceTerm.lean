import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalDeepTermExpansion
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalDeepRaisedBridge
/-! # Terminal term errors at the original source cutoff -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A terminal term minus its actual deep finite expansion is smooth on
the common parent room and the original ordinary coefficient room. -/
theorem terminalTermDeepExpansion_error_smooth
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (M : ℝ) (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => τ.value (S.valuation x) -
      TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
        (BandExpansion.expandTerm F (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) t.band.isLt M τ))
      (S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)) := by
  let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
  have hfull := BandExpansion.fullTermSeries_factorsWithin_terminal F kids _ t.band.isLt hm M τ hτ
  have hexpand := (TaylorSeries.factorsWithin_basic _).2.2.2.2.1 M _ hfull
  exact ((TaylorRoom.term_value_smooth S τ (fun f hf => mem_termFactors hτ hf)).mono inter_subset_left).sub
    ((terminalDeepSeries_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm _ hexpand S.room).mono
      (fun x hx => ⟨((S.mem_domain x).mp hx.1).1, hx.2⟩))

end Hilbert16.ExponentialMonomial
