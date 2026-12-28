import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepExpansionSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExpandTermOccurrences
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductSmooth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TermFactorization
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.WeightedFactorMultiplier
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.WeightedPositiveSourceGuard
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Uniform errors of individual original deep term expansions -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Each parent term differs from its original deep expansion by the
requested exponential decay, uniformly over every member and requested
sublist jet. Zero coefficients require no source count. -/
theorem displayedTermDeepExpansion_error_uniform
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
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (Rcur : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)),
          Rcur.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ Rcur.domain →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
        deepChildFactorSet kids (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
        SubJetBound (fun x => τ.value (Rcur.valuation x) -
          TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
            (BandExpansion.expandTerm F kids t.band.isLt (max 0 t.budget + 1) τ))
          ((A.test idx).input z) word (D * Real.exp (-t.budget *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  by_cases hc : τ.coeff = 0
  · refine ⟨⟨[]⟩, 0, le_rfl, ?_, ?_⟩
    · intro e he; simp at he
    · intro idx word hw z hz hb hr Rcur hR hxR terms S hS hxS hDset
      have heq : (fun x => τ.value (Rcur.valuation x) -
          TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
            (BandExpansion.expandTerm F kids t.band.isLt (max 0 t.budget + 1) τ)) = fun _ => 0 := by
        funext x
        rw [BandExpansion.expandTerm_value_occurrences]
        simp [TaylorTerm.value, BandExpansion.baseTerm, hc]
      rw [heq]
      simpa using subJetBound_const (0 : ℂ) ((A.test idx).input z) word
  obtain ⟨Hf, Df, hDf, hHf, hfactor⟩ := displayedFactorContribution_error_uniform
    C γ scaleCoeff scaleRep h_src A E B K hG hside t ht τ hτ hc hword
  obtain ⟨Hp, Dp, hDp, hHp, hpositive⟩ := displayedFinitePositiveContribution_error_uniform
    C γ scaleCoeff scaleRep h_src A E B K hG hside t ht hnext hword τ hτ hc
  let H : RateThreshold m := ⟨Hf.comparisons ++ Hp.comparisons⟩
  refine ⟨H, Df + Dp, add_nonneg hDf hDp, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHf e he
    · exact hHp e he
  · intro idx word hw z hz hb hr Rcur hR hxR terms S hS hxS hDset
    have hrf : Hf.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrp : Hp.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hfac : ∀ f ∈ τ.factors, ∀ a ∈ kids.kids f.1 f.2,
        (f.1, Fin.snoc f.2 a) ∈ termFactors terms := by
      intro f hf a ha
      exact hDset (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f, mem_termFactors hτ hf, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩))
    have hxRoom := ((Rcur.mem_domain _).mp hxR).1
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
    have hfjet := (hfactor hnext idx word hw z hz hb hrf Rcur hR hxR terms S hS hxS hfac).mono
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith :
        -(t.budget + (1 / 4 : ℝ)) * u ≤ -t.budget * u)) hDf)
    have hpjet := hpositive idx word hw z hz hb hrp Rcur.room hR hxRoom terms S hS hxS hDset
    let U := Rcur.domain ∩ S.domain
    have hU : IsOpen U := Rcur.domain_open.inter S.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨hxR, hxS⟩
    have hUR : U ⊆ Rcur.room.domain := fun x hx => ((Rcur.mem_domain x).mp hx.1).1
    have hUS : U ⊆ S.room.domain := fun x hx => ((S.mem_domain x).mp hx.2).1
    have hW : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => TaylorSeries.weight (Rcur.room.scaleValue t.band x) (τ.rate t.band)) U :=
      (scaledExponential_smooth Rcur.room (-(τ.rate t.band : ℂ)) t.band).mono hUR
    have hBase : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => (BandExpansion.baseTerm τ).value (S.valuation x)) U :=
      (TaylorRoom.term_value_smooth S (BandExpansion.baseTerm τ)
        (fun f hf => by simp [BandExpansion.baseTerm] at hf)).mono inter_subset_right
    have hFin := (TaylorRoom.factorProduct_value_smooth hnext Rcur.room S kids τ hfac).mono
      (fun x hx => ⟨hUR hx, hx.2⟩)
    have hCur : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => (τ.factors.map fun f => (Rcur.valuation x).factor f).prod) U :=
      (TaylorRoom.factorList_value_smooth Rcur τ
        (fun f hf => mem_termFactors hτ hf)).mono inter_subset_left
    have hPos : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => Complex.exp (positiveRoomExponent hnext τ Rcur.room S.room x)) U :=
      ((positiveRoomExponent_smooth hnext τ Rcur.room S.room).mono
        (fun x hx => ⟨hUR hx, hUS hx⟩)).cexp
    have hFormal := (nonterminalDeepSeries_smooth hnext kids _ _
      (BandExpansion.expandTerm_factorsWithin F kids _ t.band.isLt (max 0 t.budget + 1) τ hτ)
        Rcur.room S hDset).mono (fun x hx => ⟨hUR hx, hx.2⟩)
    have hsum := subJetBound_add hU (((hW.mul hBase).mul (hCur.sub hFin)).mul hPos)
      ((((hW.mul hBase).mul hFin).mul hPos).sub hFormal) hxU hfjet hpjet
    have heq : (fun x => τ.value (Rcur.valuation x) -
          TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
            (BandExpansion.expandTerm F kids t.band.isLt (max 0 t.budget + 1) τ)) =
        fun x =>
          ((TaylorSeries.weight (Rcur.room.scaleValue t.band x) (τ.rate t.band) *
              (BandExpansion.baseTerm τ).value (S.valuation x)) *
            ((τ.factors.map fun f => (Rcur.valuation x).factor f).prod -
              TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
                (BandExpansion.factorProduct kids τ))) *
              Complex.exp (positiveRoomExponent hnext τ Rcur.room S.room x) +
          (TaylorSeries.weight (Rcur.room.scaleValue t.band x) (τ.rate t.band) *
              (BandExpansion.baseTerm τ).value (S.valuation x) *
              TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
                (BandExpansion.factorProduct kids τ) *
              Complex.exp (positiveRoomExponent hnext τ Rcur.room S.room x) -
            TaylorSeries.value (S.valuation x) (Rcur.room.scaleValue t.band x)
              (BandExpansion.expandTerm F kids t.band.isLt (max 0 t.budget + 1) τ)) := by
      funext x
      rw [taylorRoom_term_band_factorization hnext Rcur S τ x]
      ring
    rw [heq]
    exact hsum.mono (le_of_eq (by ring))

end Hilbert16.ExponentialMonomial
