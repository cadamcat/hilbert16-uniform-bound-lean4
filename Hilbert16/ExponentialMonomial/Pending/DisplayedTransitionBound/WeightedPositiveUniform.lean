import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BaseTermMargin
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepExpansionSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepPositiveOccurrenceUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExpandTermOccurrences
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCoefficientUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.WeightedPositiveAlgebra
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
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Weighted finite positive errors at a common source allowance -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original finite positive approximation, multiplied by its actual
finite factor product and next-band base term, satisfies the requested
decay whenever the common raw and base source costs total less than one. -/
theorem displayedFinitePositive_error_of_source_count
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (N0 : ℕ) (hparent : τ.factors.length ≤ N0)
    (hbound : ∀ (β a : ℝ) (ρ σ : TaylorTerm m (t.band.val + 1)),
      (β, ρ) ∈ BandExpansion.factorProduct
        (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ →
      (a, σ) ∈ BandExpansion.positiveExpansion F
        (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (max 0 t.budget + 1 - τ.rate t.band - β) τ → σ.coeff ≠ 0 →
      τ.factors.length + σ.factors.length ≤ N0)
    (eta etaB : ℝ) (heta : 0 < eta) (hB : 0 < etaB)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight)
    (hbase : 2 * (displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives + 1) / etaB ≤
        Q.minimumSideWeight)
    (hjoint : (2 * (N0 : ℝ) + 1) * eta + etaB < 1) :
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
        SubJetBound (fun x =>
          TaylorSeries.weight (s.scaleValue t.band x) (τ.rate t.band) *
            (BandExpansion.baseTerm τ).value (S.valuation x) *
            TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.factorProduct kids τ) *
            Complex.exp (positiveRoomExponent hnext τ s S.room x) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
            (BandExpansion.expandTerm F kids t.band.isLt (max 0 t.budget + 1) τ))
          ((A.test idx).input z) word (D * Real.exp (-t.budget *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  let epsilon := (1 - (2 * (N0 : ℝ) + 1) * eta - etaB) / 4
  have heps : 0 < epsilon := by dsimp [epsilon]; linarith
  have hspare : t.budget ≤ max 0 t.budget + 1 - (2 * (N0 : ℝ) + 1) * eta - etaB - 3 * epsilon := by
    dsimp [epsilon]
    linarith [le_max_right (0 : ℝ) t.budget]
  let P := BandExpansion.factorProduct kids τ
  obtain ⟨Hc, Dc, hDc, hHc, hcoeff⟩ := deepFactorProduct_coefficient_subJetBound_uniform
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ hτ eta epsilon heta heps hside
  obtain ⟨Hp, Dp, hDp, hHp, hpos⟩ := deepPositiveOccurrences_error_uniform
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ hτ N0 hparent hbound eta epsilon heta heps hside
  obtain ⟨Hb, Db, hDb, hHb, hbaseJet⟩ := displayedBaseTerm_fringe_subJetBound_at_margin
    C γ scaleCoeff scaleRep h_src A E B etaB hB hbase
  obtain ⟨Bw, _, hweight⟩ := transitionWeightJet_family_small_loss B epsilon heps
  let V := ((m : ℝ) + 1) * Real.exp 1
  let weights := P.flatMap fun p => R.derivatives.toList.map fun w =>
    transitionWeightJetFactor F t.band w (τ.rate t.band + p.1) Bw V
  have hn : ∀ v ∈ weights, 0 ≤ v := by
    intro v hv
    obtain ⟨p, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact transitionWeightJetFactor_nonneg F t.band w _ Bw V
  let Dw := 1 + weights.sum
  have hDw : 1 ≤ Dw := by dsimp [Dw]; linarith [List.sum_nonneg hn]
  have hfactor : ∀ p ∈ P, ∀ w ∈ R.derivatives,
      transitionWeightJetFactor F t.band w (τ.rate t.band + p.1) Bw V ≤ Dw := by
    intro p hp w hw
    have hmem : transitionWeightJetFactor F t.band w (τ.rate t.band + p.1) Bw V ∈ weights :=
      List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩⟩
    have hh := List.single_le_sum hn _ hmem
    dsimp [Dw]
    linarith
  let r := R.derivatives.sup List.length
  let C0 := ((2 : ℝ) ^ r) ^ 3 * Dw * Db * Dc * Dp
  have hDb0 : 0 ≤ Db := zero_le_one.trans hDb
  have hDw0 : 0 ≤ Dw := zero_le_one.trans hDw
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  let D := (P.length : ℝ) * C0
  let Hw := transitionWeightLossThreshold A epsilon
  let H : RateThreshold m := ⟨Hc.comparisons ++ (Hp.comparisons ++ (Hb.comparisons ++ Hw.comparisons))⟩
  refine ⟨H, D, mul_nonneg (Nat.cast_nonneg _) hC0, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHc e he
    rcases List.mem_append.mp he with he | he
    · exact hHp e he
    rcases List.mem_append.mp he with he | he
    · exact hHb e he
    · exact transitionWeightLossThreshold_expressions A epsilon e he
  · intro idx word hw z hz hb hr s hs hxs terms S hS hxS hDset
    have hrc : Hc.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrp : Hp.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_right _ (List.mem_append_left _ he))
    have hrb : Hb.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))
    have hrw : Hw.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
    let U := s.domain ∩ S.domain
    have hU : IsOpen U := s.domain_open.inter S.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
    let W := fun (p : ℝ × TaylorTerm m (t.band.val + 1)) x =>
      TaylorSeries.weight (s.scaleValue t.band x) (τ.rate t.band + p.1)
    let G := fun x => (BandExpansion.baseTerm τ).value (S.valuation x)
    let Cc := fun (p : ℝ × TaylorTerm m (t.band.val + 1)) x => p.2.value (S.valuation x)
    let Ep := fun (p : ℝ × TaylorTerm m (t.band.val + 1)) x =>
      Complex.exp (positiveRoomExponent hnext τ s S.room x) -
        TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
          (BandExpansion.positiveExpansion F kids (max 0 t.budget + 1 - τ.rate t.band - p.1) τ)
    have hWs : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (W p) U := fun p =>
      (scaledExponential_smooth s (-((τ.rate t.band + p.1 : ℝ) : ℂ)) t.band).mono inter_subset_left
    have hGs : ContDiffOn ℝ (⊤ : ℕ∞) G U :=
      (TaylorRoom.term_value_smooth S (BandExpansion.baseTerm τ)
        (fun f hf => by simp [BandExpansion.baseTerm] at hf)).mono inter_subset_right
    have hCs : ∀ p ∈ P, ContDiffOn ℝ (⊤ : ℕ∞) (Cc p) U := by
      intro p hp
      exact (TaylorRoom.term_value_smooth S p.2 (fun f hf => hDset
        (BandExpansion.factorProduct_factorsWithin_deep kids _ τ hτ p hp f hf))).mono inter_subset_right
    have hEs : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (Ep p) U := by
      intro p
      have hactual : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => Complex.exp (positiveRoomExponent hnext τ s S.room x)) U :=
        ((positiveRoomExponent_smooth hnext τ s S.room).mono
        (fun x hx => ⟨hx.1, ((S.mem_domain x).mp hx.2).1⟩)).cexp
      exact hactual.sub (nonterminalDeepSeries_smooth hnext kids _ _
        (fun q hq f hf => Finset.mem_union_left _
          (BandExpansion.positiveExpansion_factorsWithin F kids _ τ q hq f hf)) s S hDset)
    have hterms : ∀ p ∈ P, SubJetBound (fun x => W p x * G x * Cc p x * Ep p x)
        ((A.test idx).input z) word (C0 * Real.exp (-t.budget * u)) := by
      intro p hp
      have hwj : SubJetBound (W p) ((A.test idx).input z) word
          (Dw * Real.exp (-(τ.rate t.band + p.1 - epsilon) * u)) := by
        intro v hv
        simp only [W, TaylorSeries.weight]
        rw [transitionWeightJet_eq_complexIndependentJet (E idx) t.sign t.band _ v hz.1 s hxs hs]
        have hvR := R.derivatives_sublist word hw v hv
        exact (hweight idx t.sign t.band _ v (h_src.2.2.1 hvR) z
          (BandRoom.fringe_subset_belowSide _ hz) hb.2 hrw).trans
          (mul_le_mul_of_nonneg_right (hfactor p hp v hvR) (Real.exp_nonneg _))
      have hbj := hbaseJet t ht τ hτ hnext idx word hw z hz hb.2 hrb terms S hS hxS
      have hcj := hcoeff idx word hw z hz hb hrc terms S hS hxS hDset p hp
      have hpj := hpos idx word hw z hz hb hrp s hs hxs terms S hS hxS hDset p hp
      have hh := subJetBound_weighted_positive_error hU (hWs p) hGs (hCs p hp) (hEs p) hxU
        hDw0 hDb0 hDc hDp hu hspare hwj hbj hcj
        (by simpa only [Ep, sub_sub, add_assoc] using hpj)
      have hpow : ((2 : ℝ) ^ word.length) ^ 3 ≤ ((2 : ℝ) ^ r) ^ 3 := by
        have hlen : word.length ≤ r := Finset.le_sup hw
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlen) 3
      exact hh.mono (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hDw0) hDb0) hDc) hDp)
        (Real.exp_nonneg _))
    have hsum := subJetBound_list_sum_const hU
      (fun p hp => (((hWs p).mul hGs).mul (hCs p hp)).mul (hEs p)) hxU
      (mul_nonneg hC0 (Real.exp_nonneg _)) hterms
    have heq : (fun x =>
        TaylorSeries.weight (s.scaleValue t.band x) (τ.rate t.band) * G x *
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) P *
            Complex.exp (positiveRoomExponent hnext τ s S.room x) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
            (BandExpansion.expandTerm F kids t.band.isLt (max 0 t.budget + 1) τ)) =
        fun x => (P.map fun p => W p x * G x * Cc p x * Ep p x).sum := by
      funext x
      exact BandExpansion.factorProduct_positive_error_occurrences F (S.valuation x)
        (s.scaleValue t.band x) _ kids t.band.isLt _ τ
    rw [heq]
    exact hsum.mono (le_of_eq (by dsimp [D]; ring))

end Hilbert16.ExponentialMonomial
