import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceMargin
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExpansionSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SourceCountMargin
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SourceOccurrence
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # The fixed side guard pays one seed beyond an original retained power -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- An actual retained background power controls its total raw count, its
positive source gap, and the per-factor margin for one additional seed.
The original factor occurrence automatically has coefficient one. -/
theorem retainedBackgroundSeed_side_margin
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (K : ℝ)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (hc : τ.coeff ≠ 0) (β a : ℝ) (ha : 0 < a) (N : ℕ)
    (hret : β + (N : ℝ) * a + τ.rate t.band < max 0 t.budget + 1)
    (ρ : TaylorTerm m (t.band.val + 1))
    (hρ : (β, ρ) ∈ BandExpansion.factorProduct
      (coreChildren C t.sign t.band.val t.band.isLt
        (BandExpansion.childCutoff (β + (N : ℝ) * a + τ.rate t.band) +
          coreKidShift C t.sign t.band.val t.band.isLt τ)) τ)
    (l : Fin m) (hl : τ.background l ≠ 0)
    (hK : a ∈ (coreChildren C t.sign t.band.val t.band.isLt
      (BandExpansion.childCutoff (β + (N : ℝ) * a + τ.rate t.band) +
        coreKidShift C t.sign t.band.val t.band.isLt τ)).kids l 0) :
    let c := β + (N : ℝ) * a + τ.rate t.band
    let Nf := τ.factors.length + N + 1
    let eta := 1 / (2 * ((Nf : ℝ) + 1))
    (τ.factors.length : ℝ) + (N : ℝ) ≤ displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives ∧
    (t.budget < c → displayedSourceMargin F C γ scaleCoeff R ≤ c - t.budget) ∧
    0 < eta ∧ (Nf : ℝ) * eta ≤ 1 / 2 ∧
      2 * (|K| + 1) / eta ≤ displayedSideNeed F C γ scaleCoeff R K := by
  intro c Nf eta
  obtain ⟨hρc, hρn⟩ := BandExpansion.factorProduct_occurrence_data _ τ (β, ρ) hρ
  have hρne : ρ.coeff ≠ 0 := by rw [hρc]; exact one_ne_zero
  have hcount := retained_background_seed_power_count_le C γ scaleCoeff R t ht hnext hword
    τ hτ hc β a ha N hret ρ hρ hρne l hl hK
  rw [hρn] at hcount
  have hNf : (Nf : ℝ) ≤ displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives + 1 := by
    dsimp [Nf]
    push_cast
    linarith
  obtain ⟨heta, hsum, hside⟩ := displayedSourceCount_margin F C γ scaleCoeff R K Nf hNf
  refine ⟨hcount, ?_, heta, hsum, hside⟩
  intro htc
  obtain ⟨ψ, hψ, _, _⟩ := BandExpansion.expandTerm_repeated_background_seed F _ t.band.isLt
    (BandExpansion.childCutoff c) τ hc β ρ hρ hρne l hl a ha hK N (BandExpansion.lt_childCutoff c)
  have hm := originalExpansion_mem_displayed_child C γ t.sign t.band t.prefixValues c hnext τ hτ ψ hψ
  have hchild : c ∈ (displayedPacketTree F C γ scaleCoeff).children t.sign t.band t.prefixValues := by
    change childTermsAt C γ t.sign t.band t.prefixValues c ≠ []
    rw [childTermsAt_eq_displayedTerms_snoc C γ t.sign t.band t.prefixValues c hnext]
    exact List.ne_nil_of_mem hm
  have hsrc : c ∈ (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
      t.sign t.band t.prefixValues t.budget).terms :=
    ((sourcePrefixTruncation _ _ _ _ _).exact_terms c).mpr ⟨hchild, hret⟩
  exact (displayedSourceMargin_spec F C γ scaleCoeff R).2.2 t ht c hsrc htc

end Hilbert16.ExponentialMonomial
