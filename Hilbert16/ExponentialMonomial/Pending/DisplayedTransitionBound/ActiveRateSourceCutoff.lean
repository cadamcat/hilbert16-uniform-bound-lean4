import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermSourceDepth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateLargeCutoff
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CoupledSourceMargin
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepFactorMinimum
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SourceActiveRateCounts
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual contributing rate approximations at the displayed source guard -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The adjusted positive cutoff from each actual factor occurrence lies
at least one unit below the original deep background precision. -/
theorem deepFactorOccurrence_cutoff_depth
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (β : ℝ) (ρ : TaylorTerm m (t.band.val + 1))
    (hρ : (β, ρ) ∈ BandExpansion.factorProduct
      (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ) :
    max 0 t.budget + 1 - τ.rate t.band - β + 1 ≤
      max 0 t.budget + displayedTransitionDepth C γ t := by
  have hβ := BandExpansion.factors_lowerBound _ _
    (deepChildren_bound C γ scaleCoeff scaleRep h_src A E B t ht) τ.factors (β, ρ) hρ
  have hd := displayedTerm_sourceDepth C γ t τ hτ
  have ht := min_le_right (0 : ℝ) (termLower C t.sign t.band.val t.band.isLt τ)
  unfold coreKidShift at hd
  unfold termLower at hd ht
  linarith

/-- The frozen displayed side guard controls every contributing actual
rate difference in the larger-cutoff regime. One source count and paired
raw/base margins precede all factor occurrences and all rate nodes. The
parent raw factor loss remains reserved in the resulting decay exponent. -/
theorem activeRateDifference_at_source_guard_large_cutoff
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (hc : τ.coeff ≠ 0) :
    ∃ (N0 : ℕ) (etaR etaB : ℝ),
      (N0 : ℝ) ≤ displayedRequestConst F C γ
        (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives ∧
      0 < etaR ∧ 0 < etaB ∧
      2 * (|K| + 1) / etaR ≤ Q.minimumSideWeight ∧
      2 * (displayedRequestConst F C γ
        (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives + 1) / etaB ≤ Q.minimumSideWeight ∧
      (2 * (N0 : ℝ) + 1) * etaR + etaB < 1 ∧
      ∀ (β : ℝ) (ρ : TaylorTerm m (t.band.val + 1)),
        (β, ρ) ∈ BandExpansion.factorProduct
          (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ →
        let Kd := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
        let M := max 0 t.budget + 1 - τ.rate t.band - β
        (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * etaR < M →
        ∀ (l : Fin m), BandExpansion.ActiveRate F τ l →
        ∀ epsilon : ℝ, 0 < epsilon →
          epsilon < M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * etaR →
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
            deepChildFactorSet Kd (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
            SubJetBound (fun x => s.scaleValue l x - S.room.scaleValue l x -
              TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.rateDifference F Kd M l))
              ((A.test idx).input z) word
              (D * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * etaR - epsilon) *
                (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  obtain ⟨N0, hN0, hparent, hcounts⟩ := displayedSource_activeRate_count_bounds C γ scaleCoeff scaleRep
    h_src A E B t ht hnext hword τ hτ hc
  let a := displayedRequestConst F C γ
    (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives
  let Sside := displayedSideNeed F C γ scaleCoeff R K
  let etaR := 2 * (|K| + 1) / Sside
  let etaB := 2 * (a + 1) / Sside
  obtain ⟨hR, hB, hpaidR, hpaidB, hjoint⟩ :=
    displayedSideNeed_coupled_source_margin C γ scaleCoeff R K N0 hN0
  refine ⟨N0, etaR, etaB, hN0, hR, hB, hpaidR.trans hside, hpaidB.trans hside, hjoint, ?_⟩
  intro β ρ hρ Kd M hM l hl epsilon heps hgap
  have hd := deepFactorOccurrence_cutoff_depth C γ scaleCoeff scaleRep h_src A E B t ht τ hτ β ρ hρ
  exact activeRateDifference_uniform_of_source_count C γ scaleCoeff scaleRep h_src A E B K hG
    t ht hnext τ M N0 hparent (hcounts β ρ hρ).1 etaR hR hM (by dsimp [M]; linarith)
    (hpaidR.trans hside) l hl epsilon heps hgap

end Hilbert16.ExponentialMonomial
