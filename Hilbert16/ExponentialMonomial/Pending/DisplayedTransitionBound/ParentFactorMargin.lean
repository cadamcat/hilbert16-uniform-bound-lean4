import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SelectedBackgroundChildGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TermComplexity
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Shared growth margins for all factors of one parent term -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The displayed side guard provides a per-factor loss whose sum is at
most one half, independently of the background transition constant. -/
theorem displayedParentFactorChildren_fringe_growth
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E
      (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (τ : TaylorTerm m t.band.val)
    (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues) (hc : τ.coeff ≠ 0)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives) :
    let eta := 1 / (2 * ((τ.factors.length : ℝ) + 1))
    0 < eta ∧ (τ.factors.length : ℝ) * eta ≤ 1 / 2 ∧
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (hnext : t.band.val + 1 < m) (f : Fin m × Space t.band.val), f ∈ τ.factors →
        ∀ a ∈ (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids f.1 f.2,
        ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        logPlusNorm (((E idx).backgroundRaw f.1 t.sign
          (PacketLabel.child t.band f.2 a)).jet word z) ≤
          eta * (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re + |K| := by
  intro eta
  have hn : 0 ≤ (τ.factors.length : ℝ) := Nat.cast_nonneg _
  have heta : 0 < eta := by dsimp [eta]; positivity
  have hsum : (τ.factors.length : ℝ) * eta ≤ 1 / 2 := by
    dsimp [eta]
    rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 2 * ((τ.factors.length : ℝ) + 1))]
    linarith
  have hweight : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight := by
    have heq : 2 * (|K| + 1) / eta = 4 * (|K| + 1) * ((τ.factors.length : ℝ) + 1) := by
      dsimp [eta]
      field_simp
      <;> ring
    rw [heq]
    exact (displayedSideNeed_factor_count F C γ scaleCoeff R K t ht hword τ hτ hc).trans hside
  obtain ⟨H, hH, hbound⟩ := selectedBackgroundChild_fringe_growth_at_margin A E B
    (displayedSourceRequest F C γ scaleCoeff scaleRep R) K hG eta heta hweight
  refine ⟨heta, hsum, H, hH, ?_⟩
  intro hnext f hf a ha idx word hw z hz hB hReady
  exact hbound idx t.sign t.band hnext f.1 (Fin.snoc f.2 a)
    (displayedDeepFactorChild_fringe C γ scaleCoeff scaleRep h_src A E B t ht f
      (mem_termFactors hτ hf) ha) word hw z hz hB hReady

#print axioms displayedParentFactorChildren_fringe_growth

end Hilbert16.ExponentialMonomial
