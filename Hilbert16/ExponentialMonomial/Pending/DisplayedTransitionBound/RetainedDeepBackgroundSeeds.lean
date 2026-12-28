import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.AtlasOccurrenceTransfer
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepAtlasOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RetainedBackgroundSeeds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Actual deep background powers pay their original source margin -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A repeated actual deep seed retained in the displayed source pays its
raw factor count and one additional seed. The original child-cutoff factor
and seed occurrences follow from atlas provenance and support lower bounds. -/
theorem retainedDeepBackgroundSeed_side_margin
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hnext : t.band.val + 1 < m)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (hc : τ.coeff ≠ 0) (β a : ℝ) (ha : 0 < a) (N : ℕ) (hN : 1 ≤ N)
    (hret : β + (N : ℝ) * a + τ.rate t.band < max 0 t.budget + 1)
    (ρ : TaylorTerm m (t.band.val + 1))
    (hρ : (β, ρ) ∈ BandExpansion.factorProduct
      (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ)
    (l : Fin m) (hl : τ.background l ≠ 0)
    (hK : a ∈ (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids l 0) :
    let c := β + (N : ℝ) * a + τ.rate t.band
    let Nf := τ.factors.length + N + 1
    let eta := 1 / (2 * ((Nf : ℝ) + 1))
    (τ.factors.length : ℝ) + (N : ℝ) ≤ displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives ∧
    (t.budget < c → displayedSourceMargin F C γ scaleCoeff R ≤ c - t.budget) ∧
    0 < eta ∧ (Nf : ℝ) * eta ≤ 1 / 2 ∧
      2 * (|K| + 1) / eta ≤ displayedSideNeed F C γ scaleCoeff R K := by
  have hprov := deepChildren_mem_atlas C γ scaleCoeff scaleRep h_src A E B t ht
  have hρ' := factorProduct_to_original_child C t.sign t.band.isLt _ hprov τ β ρ hρ
    ((N : ℝ) * a) (mul_nonneg (Nat.cast_nonneg _) ha.le)
  have hK' := atlas_seed_to_original_child C t.sign t.band.isLt _ hprov τ β ρ hρ l a ha hK N hN
  exact retainedBackgroundSeed_side_margin C γ scaleCoeff R K t ht hnext hword τ hτ hc
    β a ha N hret ρ hρ' l hl hK'

end Hilbert16.ExponentialMonomial
