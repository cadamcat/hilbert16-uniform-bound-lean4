import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermSourceDepth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.AtlasOccurrenceTransfer
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepAtlasOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepIncrementMembership
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExpansionSeedOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveMembershipBelow
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SeriesMembershipBelow
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SourceOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveCoefficients
import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Deep positive occurrences in original retained source coefficients -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every nonzero deep positive occurrence whose full exponent is retained
embeds in the original child-defining expansion, with its exact raw count.
Both the original finite factor minimum and the actual deep cutoff are kept. -/
theorem deepPositive_to_original_expansion
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (hc : τ.coeff ≠ 0) (M β a : ℝ) (ρ σ : TaylorTerm m (t.band.val + 1))
    (hρ : (β, ρ) ∈ BandExpansion.factorProduct
      (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ)
    (hσ : (a, σ) ∈ BandExpansion.positiveExpansion F
      (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) M τ)
    (hσc : σ.coeff ≠ 0) (hret : β + a + τ.rate t.band < max 0 t.budget + 1) :
    ∃ ψ : TaylorTerm m (t.band.val + 1),
      (β + a + τ.rate t.band, ψ) ∈ BandExpansion.expandTerm F
        (coreChildren C t.sign t.band.val t.band.isLt
          (BandExpansion.childCutoff (β + a + τ.rate t.band) +
            coreKidShift C t.sign t.band.val t.band.isLt τ))
        t.band.isLt (BandExpansion.childCutoff (β + a + τ.rate t.band)) τ ∧
      ψ.coeff ≠ 0 ∧ ψ.factors.length = τ.factors.length + σ.factors.length := by
  let Kd := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
  let c := β + a + τ.rate t.band
  let T := BandExpansion.childCutoff c + coreKidShift C t.sign t.band.val t.band.isLt τ
  let Ko := coreChildren C t.sign t.band.val t.band.isLt T
  let Mp := BandExpansion.childCutoff c - τ.rate t.band -
    min 0 (TaylorSeries.minExponent (BandExpansion.factorProduct Ko τ))
  let Td := max 0 t.budget + displayedTransitionDepth C γ t
  have ha : 0 ≤ a := BandExpansion.positiveExpansion_nonnegative F Kd M τ (a, σ) hσ
  have hρo : (β, ρ) ∈ BandExpansion.factorProduct Ko τ :=
    factorProduct_to_original_child C t.sign t.band.isLt Kd
      (deepChildren_mem_atlas C γ scaleCoeff scaleRep h_src A E B t ht) τ β ρ hρ a ha
  have hρdata := BandExpansion.factorProduct_occurrence_data Kd τ (β, ρ) hρ
  have hβ := BandExpansion.factors_lowerBound Kd
    (fun l α => atlasChildLower C t.sign t.band.val t.band.isLt l α)
    (deepChildren_bound C γ scaleCoeff scaleRep h_src A E B t ht) τ.factors (β, ρ) hρ
  have hshift := min_le_right (0 : ℝ) (termLower C t.sign t.band.val t.band.isLt τ)
  have hcc := BandExpansion.lt_childCutoff c
  have haT : a < T := by
    dsimp [T, c, coreKidShift, termLower] at hshift hcc ⊢
    dsimp at hβ
    linarith
  have haTd : a < Td := by
    have hdepth := displayedTerm_sourceDepth C γ t τ hτ
    dsimp [Td]
    unfold coreKidShift termLower at hdepth hshift
    dsimp at hβ
    linarith
  have haMp : a < Mp := by
    have hmin := (min_le_right (0 : ℝ) (TaylorSeries.minExponent (BandExpansion.factorProduct Ko τ))).trans
      (TaylorSeries.minExponent_lowerBound _ _ hρo)
    dsimp [Mp, c]
    dsimp [c] at hcc
    linarith
  have haM : a < M := of_decide_eq_true (List.mem_filter.mp hσ).2
  let N := min (min Mp M) (min T Td)
  have haN : a < N := lt_min (lt_min haMp haM) (lt_min haT haTd)
  have hNMp : N ≤ Mp := (min_le_left _ _).trans (min_le_left _ _)
  have hNM : N ≤ M := (min_le_left _ _).trans (min_le_right _ _)
  have hNT : N ≤ T := (min_le_right _ _).trans (min_le_left _ _)
  have hNTd : N ≤ Td := (min_le_right _ _).trans (min_le_right _ _)
  have hpos := BandExpansion.positiveExpansion_members_congr F Ko Kd N Mp M hNMp hNM τ
    (backgroundIncrement_core_deep_members_below C γ scaleCoeff scaleRep h_src A E B t ht N T hNT hNTd)
  have hσo : (a, σ) ∈ BandExpansion.positiveExpansion F Ko Mp τ := (hpos (a, σ) haN).mpr hσ
  obtain ⟨ψ, hψ, hψc, hψn⟩ := BandExpansion.expandTerm_occurrence F Ko t.band.isLt
    (BandExpansion.childCutoff c) τ hc β a ρ σ hρo (by rw [hρdata.1]; exact one_ne_zero)
    hσo hσc hcc
  exact ⟨ψ, hψ, hψc, by simpa only [hρdata.2] using hψn⟩

/-- Nonzero retained deep positive terms, together with the original parent
factors, are paid by the actual frozen source child request constant. -/
theorem retainedDeepPositive_factor_count_le_source
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (hc : τ.coeff ≠ 0) (M β a : ℝ) (ρ σ : TaylorTerm m (t.band.val + 1))
    (hρ : (β, ρ) ∈ BandExpansion.factorProduct
      (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ)
    (hσ : (a, σ) ∈ BandExpansion.positiveExpansion F
      (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) M τ)
    (hσc : σ.coeff ≠ 0) (hret : β + a + τ.rate t.band < max 0 t.budget + 1) :
    (τ.factors.length : ℝ) + (σ.factors.length : ℝ) ≤ displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives := by
  obtain ⟨ψ, hψ, hψc, hψn⟩ := deepPositive_to_original_expansion C γ scaleCoeff scaleRep h_src A E B
    t ht τ hτ hc M β a ρ σ hρ hσ hσc hret
  have hb := retainedOriginalExpansion_factor_count_le C γ scaleCoeff R t ht hnext hword
    (β + a + τ.rate t.band) hret τ hτ ψ hψc hψ
  simpa only [hψn, Nat.cast_add] using hb

end Hilbert16.ExponentialMonomial
