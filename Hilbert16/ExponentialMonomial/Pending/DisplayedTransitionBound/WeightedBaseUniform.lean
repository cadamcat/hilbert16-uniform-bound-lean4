import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BaseTermUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.NumericalWeightThreshold
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.WeightedFactorError
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # The extracted current weight and next-band base term -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The extracted current weight times the base term loses at most half
an owning phase, with a common numerical tail and prefactor.
Source: 04-calculus.tex:46–77,299–307. -/
theorem displayedWeightedBaseTerm_fringe_subJetBound_numerical
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      CommonFar A H ∧
      ∀ (hnext : t.band.val + 1 < m) (idx : ι)
        (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
        SubJetBound (fun x => TaylorSeries.weight (s.scaleValue t.band x) (τ.rate t.band) *
          (BandExpansion.baseTerm τ).value (S.valuation x)) ((A.test idx).input z) word
          (D * Real.exp (-(τ.rate t.band - (1 / 2 : ℝ)) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  obtain ⟨Hb, Db, hDb, hHb, hbase⟩ := displayedBaseTerm_fringe_subJetBound_numerical
    C γ scaleCoeff scaleRep h_src A E B K hside
  obtain ⟨Bw, hBw, hweight⟩ := transitionWeightJet_family_small_loss B (1 / 4 : ℝ) (by norm_num)
  let V := ((m : ℝ) + 1) * Real.exp 1
  let weights := R.derivatives.toList.map fun w =>
    transitionWeightJetFactor F t.band w (τ.rate t.band) Bw V
  have hnonneg : ∀ v ∈ weights, 0 ≤ v := by
    intro v hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact transitionWeightJetFactor_nonneg F t.band w (τ.rate t.band) Bw V
  let Dw := 1 + weights.sum
  have hDw : 1 ≤ Dw := by dsimp [Dw]; linarith [List.sum_nonneg hnonneg]
  have hDw0 : 0 ≤ Dw := zero_le_one.trans hDw
  have hDb0 : 0 ≤ Db := zero_le_one.trans hDb
  have hfactor : ∀ w ∈ R.derivatives,
      transitionWeightJetFactor F t.band w (τ.rate t.band) Bw V ≤ Dw := by
    intro w hw
    have hmem : transitionWeightJetFactor F t.band w (τ.rate t.band) Bw V ∈ weights :=
      List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩
    have hle := List.single_le_sum hnonneg _ hmem
    dsimp [Dw]
    linarith
  let r := R.derivatives.sup List.length
  let D := (2 : ℝ) ^ r * Dw * Db
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hDw) hDb
  let Hw := transitionWeightLossThreshold A (1 / 4 : ℝ)
  let H : RateThreshold m := ⟨Hb.comparisons ++ Hw.comparisons⟩
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHb e he
    · exact transitionWeightLossThreshold_commonFar A (1 / 4 : ℝ) e he
  · intro hnext idx word hw z hz hb hr s hs hxs terms S hS hxS
    have hrb : Hb.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrw : Hw.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    let U := s.domain ∩ S.domain
    have hU : IsOpen U := s.domain_open.inter S.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
    have hwjet : SubJetBound (fun x => TaylorSeries.weight (s.scaleValue t.band x) (τ.rate t.band))
        ((A.test idx).input z) word (Dw * Real.exp (-(τ.rate t.band - (1 / 4 : ℝ)) * u)) := by
      intro v hv
      simp only [TaylorSeries.weight]
      rw [transitionWeightJet_eq_complexIndependentJet (E idx) t.sign t.band (τ.rate t.band) v hz.1 s hxs hs]
      have hvR := R.derivatives_sublist word hw v hv
      exact (hweight idx t.sign t.band (τ.rate t.band) v (h_src.2.2.1 hvR) z
        (BandRoom.fringe_subset_belowSide _ hz) hb hrw).trans
        (mul_le_mul_of_nonneg_right (hfactor v hvR) (Real.exp_nonneg _))
    have hbjet := hbase t ht τ hτ hnext idx word hw z hz hb hrb terms S hS hxS
    have hWsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => TaylorSeries.weight (s.scaleValue t.band x) (τ.rate t.band)) U :=
      (scaledExponential_smooth s (-(τ.rate t.band : ℂ)) t.band).mono inter_subset_left
    have hBsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => (BandExpansion.baseTerm τ).value (S.valuation x)) U :=
      (TaylorRoom.term_value_smooth S (BandExpansion.baseTerm τ)
        (fun f hf => by simp [BandExpansion.baseTerm] at hf)).mono inter_subset_right
    have hmul := subJetBound_mul hU hWsmooth hBsmooth hxU hwjet hbjet
    refine hmul.mono ?_
    have heq : Real.exp (-(τ.rate t.band - (1 / 4 : ℝ)) * u) * Real.exp ((1 / 4 : ℝ) * u) =
        Real.exp (-(τ.rate t.band - (1 / 2 : ℝ)) * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpow : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ r :=
      pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)
    calc
      _ = ((2 : ℝ) ^ word.length * Dw * Db) *
          (Real.exp (-(τ.rate t.band - (1 / 4 : ℝ)) * u) * Real.exp ((1 / 4 : ℝ) * u)) := by ring
      _ = ((2 : ℝ) ^ word.length * Dw * Db) *
          Real.exp (-(τ.rate t.band - (1 / 2 : ℝ)) * u) := by rw [heq]
      _ ≤ D * Real.exp (-(τ.rate t.band - (1 / 2 : ℝ)) * u) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hDw0) hDb0)
          (Real.exp_nonneg _)

/-- The extracted current weight times the base term loses at most half
an owning phase, with a common prefactor for every requested word. -/
theorem displayedWeightedBaseTerm_fringe_subJetBound
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (hnext : t.band.val + 1 < m) (idx : ι)
        (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
        SubJetBound (fun x => TaylorSeries.weight (s.scaleValue t.band x) (τ.rate t.band) *
          (BandExpansion.baseTerm τ).value (S.valuation x)) ((A.test idx).input z) word
          (D * Real.exp (-(τ.rate t.band - (1 / 2 : ℝ)) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  obtain ⟨H, D, positive, numerical, bounds⟩ :=
    displayedWeightedBaseTerm_fringe_subJetBound_numerical C γ scaleCoeff scaleRep h_src A E B K hside
      t ht τ hτ
  exact ⟨H, D, positive, numerical.expressions, bounds⟩

#print axioms displayedWeightedBaseTerm_fringe_subJetBound_numerical

end Hilbert16.ExponentialMonomial
