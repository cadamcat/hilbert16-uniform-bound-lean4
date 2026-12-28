import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundFoldOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundProductStructure
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveExpansionRepetition
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveMultiplierUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RepetitionFactorCost
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgument
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductSeriesTail
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SeriesRepetition
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinExponential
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
/-! # Direct positive multiplier estimates below the paid source loss -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Original whole-positive repetition bounds the full retained series
at small cutoffs. The actual multiplier has the same allowed growth,
without an assumption that its rate-only argument is uniformly bounded. -/
theorem positiveExpansion_error_uniform_of_source_count_small
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (τ : TaylorTerm m t.band.val) (M : ℝ) (N0 : ℕ) (hparent : τ.factors.length ≤ N0)
    (hbound : ∀ (a : ℝ) (σ : TaylorTerm m (t.band.val + 1)),
      (a, σ) ∈ BandExpansion.positiveExpansion F
        (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) M τ → σ.coeff ≠ 0 →
      τ.factors.length + σ.factors.length ≤ N0)
    (eta : ℝ) (heta : 0 < eta)
    (hM : M ≤ (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight)
    (epsilon : ℝ) (heps : 0 < epsilon) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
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
        deepChildFactorSet kids (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
        SubJetBound (fun x => Complex.exp (positiveRoomExponent hnext τ s S.room x) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.positiveExpansion F kids M τ))
          ((A.test idx).input z) word
          (D * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  let P := BandExpansion.positiveExpansion F kids M τ
  have hP0 := BandExpansion.positiveExpansion_lowerBound F kids M τ
  have hrep := BandExpansion.positiveExpansion_repeatsBelow F kids M τ
  have hArg := BandExpansion.rootRateArgument_factorsWithin_deep F kids M τ
    (displayedTerms C γ t.sign t.band t.prefixValues)
  have hBg := BandExpansion.backgroundProduct_factorsWithin_deep kids M τ (List.finRange m)
    (displayedTerms C γ t.sign t.band t.prefixValues)
  have hP : TaylorSeries.FactorsWithin
      (deepChildFactorSet kids (displayedTerms C γ t.sign t.band t.prefixValues)) P :=
    (TaylorSeries.factorsWithin_basic _).2.2.2.2.1 M _
      ((TaylorSeries.factorsWithin_basic _).2.2.2.1 _ _ hBg
        ((TaylorSeries.factorsWithin_exponential _ _ hArg).2.2 M))
  have hcost : ∀ p ∈ P, p.2.coeff ≠ 0 → (p.2.factors.length : ℝ) * eta ≤
      p.1 - M + (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta := by
    intro p hp hc
    exact TaylorSeries.factor_cost_le_of_repeated_occurrences P M hP0 hrep τ.factors.length N0 hparent
      (fun q hq hqc => hbound q.1 q.2 hq hqc) eta heta hM p hp hc
  obtain ⟨Hp, Dp, hDp, hHp, hseries⟩ := nonterminalScaleProductSeries_cutoff_of_factor_cost
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext P
    (BandExpansion.positiveExpansion_scaleProducts F kids M τ) hP
    0 eta ((2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - M)
    (epsilon / 4) (epsilon / 4) heta (by linarith) (by linarith) (by
      intro p hp _ hc
      have hh := hcost p hp hc
      linarith) hside
  have hnil : TaylorSeries.truncate 0 P = [] :=
    TaylorSeries.truncate_eq_nil_of_lowerBound_nonneg P hP0 0 le_rfl
  obtain ⟨Ha, Da, hDa, hHa, hactual⟩ := positiveRoomMultiplier_fringe_subJetBound A E B
    t.sign t.band τ (epsilon / 2) (by linarith)
  let H : RateThreshold m := ⟨Ha.comparisons ++ Hp.comparisons⟩
  refine ⟨H, Da + Dp, by linarith, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHa e he
    · exact hHp e he
  · intro idx word hw z hz hb hr s hs hxs terms S hS hxS hD
    have hra : Ha.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrp : Hp.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    let U := s.domain ∩ S.domain
    have hU : IsOpen U := s.domain_open.inter S.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    let alpha := M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
    have hf : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => Complex.exp (positiveRoomExponent hnext τ s S.room x)) U :=
      ((positiveRoomExponent_smooth hnext τ s S.room).cexp).mono
        (fun x hx => ⟨hx.1, ((S.mem_domain x).mp hx.2).1⟩)
    have hg := nonterminalDeepSeries_smooth hnext kids _ P hP s S hD
    have ha : SubJetBound (fun x => Complex.exp (positiveRoomExponent hnext τ s S.room x))
        ((A.test idx).input z) word (Da * Real.exp (-alpha * u)) := by
      refine (hactual hnext idx word (h_src.2.2.1 hw) z hz hb.2 hra s hs hxs S.room hS
        (((S.mem_domain _).mp hxS).1)).mono ?_
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hDa)
      apply Real.exp_le_exp.mpr
      dsimp [alpha]
      nlinarith
    have hp := hseries idx word hw z hz hb hrp s hs hxs terms S hS hxS hD
    have hid : (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) P -
        TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.truncate 0 P)) =
        fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) P := by
      funext x
      rw [hnil]
      simp [TaylorSeries.value]
    rw [hid] at hp
    have hp' : SubJetBound (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) P)
        ((A.test idx).input z) word (Dp * Real.exp (-alpha * u)) := by
      refine hp.mono ?_
      apply mul_le_mul_of_nonneg_left _ hDp
      apply Real.exp_le_exp.mpr
      dsimp [alpha]
      nlinarith
    have hh := subJetBound_sub hU hf hg hxU ha hp'
    exact hh.mono (le_of_eq (by ring))

end Hilbert16.ExponentialMonomial
