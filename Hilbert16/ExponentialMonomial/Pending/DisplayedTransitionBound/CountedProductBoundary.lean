import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductSeriesTail
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Finite product boundaries with a reserved parent factor allowance -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A count on the original untruncated product pays its cutoff error
while retaining the raw factor allowance reserved for the parent term. -/
theorem nonterminalProductBoundary_of_factor_count
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (X Y : TaylorSeries m (t.band.val + 1))
    (hXpoly : TaylorSeries.ScaleProducts F X) (hYpoly : TaylorSeries.ScaleProducts F Y)
    (hX : TaylorSeries.FactorsWithin
      (deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (displayedTerms C γ t.sign t.band t.prefixValues)) X)
    (hY : TaylorSeries.FactorsWithin
      (deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (displayedTerms C γ t.sign t.band t.prefixValues)) Y)
    (M : ℝ) (Nparent Ntotal : ℕ)
    (hcount : ∀ p ∈ TaylorSeries.mul X Y, p.2.coeff ≠ 0 →
      Nparent + p.2.factors.length ≤ Ntotal)
    (eta epsilon : ℝ) (heta : 0 < eta) (heps : 0 < epsilon)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
        deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
          (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
        SubJetBound (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) X *
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) Y -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.mulTrunc M X Y))
          ((A.test idx).input z) word
          (D * Real.exp (-(M - ((Ntotal : ℝ) - (Nparent : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  have hP : TaylorSeries.FactorsWithin
      (deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (displayedTerms C γ t.sign t.band t.prefixValues)) (TaylorSeries.mul X Y) :=
    (TaylorSeries.factorsWithin_basic _).2.2.2.1 _ _ hX hY
  obtain ⟨H, D, hD, hH, htail⟩ := nonterminalScaleProductSeries_cutoff_of_factor_cost
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext (TaylorSeries.mul X Y)
    (hXpoly.mul hYpoly) hP M eta (((Ntotal : ℝ) - (Nparent : ℝ)) * eta)
    (epsilon / 2) (epsilon / 2) heta (by linarith) (by linarith) (by
      intro p hp hMp hc
      have hn : (Nparent : ℝ) + (p.2.factors.length : ℝ) ≤ Ntotal := by
        exact_mod_cast hcount p hp hc
      have hm := mul_le_mul_of_nonneg_right hn heta.le
      nlinarith) hside
  refine ⟨H, D, hD, hH, ?_⟩
  intro idx word hw z hz hb hr s hs hxs terms S hS hxS hDset
  have hh := htail idx word hw z hz hb hr s hs hxs terms S hS hxS hDset
  have heq : M - ((Ntotal : ℝ) - (Nparent : ℝ)) * eta - epsilon / 2 - epsilon / 2 =
      M - ((Ntotal : ℝ) - (Nparent : ℝ)) * eta - epsilon := by ring
  simpa only [TaylorSeries.value_mul, TaylorSeries.mulTrunc, heq] using hh

end Hilbert16.ExponentialMonomial
