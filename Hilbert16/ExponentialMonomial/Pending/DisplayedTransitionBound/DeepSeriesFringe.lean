import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
/-! # Owning fringe uses of the selected deep Taylor coefficients

Source: 04-calculus.tex:141–158,280–313,315–346.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected deep series reads each allowed coefficient on the
original incoming fringe. -/
theorem displayedDeepSeries_factor_fringe
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (f : Fin m × Space (t.band.val + 1))
    (hf : f ∈ deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
      (displayedTerms C γ t.sign t.band t.prefixValues)) :
    (⟨t.sign, ⟨⟨t.band.val + 1, Nat.succ_lt_succ t.band.isLt⟩, f.2⟩,
      some f.1, t.band, .fringe⟩ : PacketDomainUse m) ∈
      (displayedSourceRequest F C γ scaleCoeff scaleRep R).domainUses := by
  classical
  rcases Finset.mem_union.mp hf with zero | factor
  · obtain ⟨l, _, children⟩ := Finset.mem_biUnion.mp zero
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp children
    dsimp [deepChildren] at ha
    rw [dite_eq_right (not_not.mpr rfl)] at ha
    exact displayedDeepBackgroundChild_fringe C γ scaleCoeff scaleRep h_src A E B t ht l ha
  · obtain ⟨g, hg, children⟩ := Finset.mem_biUnion.mp factor
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp children
    exact displayedDeepFactorChild_fringe C γ scaleCoeff scaleRep h_src A E B t ht g hg ha

end Hilbert16.ExponentialMonomial
