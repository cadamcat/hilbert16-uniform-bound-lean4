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
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductSeriesCoefficients
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.UniformOmittedJets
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
/-! # Positive finite cutoff errors paid by raw factor counts -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The cutoff loss is proportional only to the number of raw atlas
factors in nonzero coefficients. All retained scale powers spend an
arbitrary positive loss, independently of their degrees and coefficients. -/
theorem nonterminalScaleProductSeries_cutoff_of_factor_cost
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (P : TaylorSeries m (t.band.val + 1)) (hpoly : TaylorSeries.ScaleProducts F P)
    (hP : TaylorSeries.FactorsWithin
      (deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (displayedTerms C γ t.sign t.band t.prefixValues)) P)
    (M eta loss epsilon etaW : ℝ) (heta : 0 < eta) (heps : 0 < epsilon) (hW : 0 < etaW)
    (hcost : ∀ p ∈ P, M ≤ p.1 → p.2.coeff ≠ 0 →
      (p.2.factors.length : ℝ) * eta ≤ p.1 - M + loss)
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
        SubJetBound (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) P -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.truncate M P))
          ((A.test idx).input z) word (D * Real.exp (-(M - loss - epsilon - etaW) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  obtain ⟨Hc, Dc, hDc, hHc, hcoef⟩ := nonterminalScaleProductCoefficients_subJetBound_uniform
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext P hpoly hP eta epsilon heta heps hside
  obtain ⟨Bw, _, hweight⟩ := transitionWeightJet_family_small_loss B etaW hW
  let V := ((m : ℝ) + 1) * Real.exp 1
  let weights := P.flatMap fun p => R.derivatives.toList.map fun w =>
    transitionWeightJetFactor F t.band w p.1 Bw V
  have hn : ∀ v ∈ weights, 0 ≤ v := by
    intro v hv
    obtain ⟨p, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact transitionWeightJetFactor_nonneg F t.band w p.1 Bw V
  let Dw := 1 + weights.sum
  have hDw : 1 ≤ Dw := by dsimp [Dw]; linarith [List.sum_nonneg hn]
  have hfactor : ∀ p ∈ P, ∀ w ∈ R.derivatives,
      transitionWeightJetFactor F t.band w p.1 Bw V ≤ Dw := by
    intro p hp w hw
    have hmem : transitionWeightJetFactor F t.band w p.1 Bw V ∈ weights :=
      List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩⟩
    have hh := List.single_le_sum hn _ hmem
    dsimp [Dw]
    linarith
  let r := R.derivatives.sup List.length
  let C0 := (2 : ℝ) ^ r * Dw * Dc
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  let D := (P.length : ℝ) * C0
  let Hw := transitionWeightLossThreshold A etaW
  let H : RateThreshold m := ⟨Hc.comparisons ++ Hw.comparisons⟩
  refine ⟨H, D, mul_nonneg (Nat.cast_nonneg _) hC0, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHc e he
    · exact transitionWeightLossThreshold_expressions A etaW e he
  · intro idx word hw z hz hb hr s hs hxs terms S hS hxS hD
    have hrc : Hc.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrw : Hw.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    let U := s.domain ∩ S.domain
    have hU : IsOpen U := s.domain_open.inter S.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
    let W := fun (p : ℝ × TaylorTerm m (t.band.val + 1)) x => TaylorSeries.weight (s.scaleValue t.band x) p.1
    let G := fun (p : ℝ × TaylorTerm m (t.band.val + 1)) x => p.2.value (S.valuation x)
    have hWs : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (W p) U := fun p =>
      (scaledExponential_smooth s (-(p.1 : ℂ)) t.band).mono inter_subset_left
    have hGs : ∀ p ∈ P, ContDiffOn ℝ (⊤ : ℕ∞) (G p) U := by
      intro p hp
      exact (TaylorRoom.term_value_smooth S p.2 (fun f hf => hD (hP p hp f hf))).mono inter_subset_right
    have hterms : ∀ p ∈ P, M ≤ p.1 → SubJetBound (fun x => W p x * G p x)
        ((A.test idx).input z) word (C0 * Real.exp (-(M - loss - epsilon - etaW) * u)) := by
      intro p hp hpM
      by_cases hc : p.2.coeff = 0
      · have heq : (fun x => W p x * G p x) = fun _ => 0 := by
          funext x
          simp [W, G, TaylorTerm.value, hc]
        rw [heq]
        exact (subJetBound_const (0 : ℂ) ((A.test idx).input z) word).mono
          (by simpa using mul_nonneg hC0 (Real.exp_nonneg _))
      have hwj : SubJetBound (W p) ((A.test idx).input z) word (Dw * Real.exp (-(p.1 - etaW) * u)) := by
        intro v hv
        simp only [W, TaylorSeries.weight]
        rw [transitionWeightJet_eq_complexIndependentJet (E idx) t.sign t.band p.1 v hz.1 s hxs hs]
        have hvR := R.derivatives_sublist word hw v hv
        exact (hweight idx t.sign t.band p.1 v (h_src.2.2.1 hvR) z
          (BandRoom.fringe_subset_belowSide _ hz) hb.2 hrw).trans
          (mul_le_mul_of_nonneg_right (hfactor p hp v hvR) (Real.exp_nonneg _))
      have hcj := hcoef idx word hw z hz hb hrc terms S hS hxS hD p hp
      have hh := subJetBound_mul hU (hWs p) (hGs p hp) hxU hwj hcj
      refine hh.mono ?_
      calc
        _ = ((2 : ℝ) ^ word.length * Dw * Dc) * Real.exp (-(p.1 - (p.2.factors.length : ℝ) * eta - epsilon - etaW) * u) := by
          calc
            _ = ((2 : ℝ) ^ word.length * Dw * Dc) *
                (Real.exp (-(p.1 - etaW) * u) * Real.exp (((p.2.factors.length : ℝ) * eta + epsilon) * u)) := by ring
            _ = _ := by rw [← Real.exp_add]; congr 2; ring
        _ ≤ C0 * Real.exp (-(M - loss - epsilon - etaW) * u) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)) (zero_le_one.trans hDw)) hDc
          · apply Real.exp_le_exp.mpr
            have hc := hcost p hp hpM hc
            nlinarith
          · exact Real.exp_nonneg _
          · exact hC0
    have htail := TaylorSeries.subJetBound_truncation_of_omitted_bound
      (fun x => S.valuation x) (fun x => s.scaleValue t.band x) P M hU
      (fun p hp => (hWs p).mul (hGs p hp)) hxU
      (mul_nonneg hC0 (Real.exp_nonneg _)) hterms
    exact htail.mono (le_of_eq (by dsimp only [D]; ring))

/-- A common raw factor count gives the corresponding special case of
an exponent-dependent factor cost. Zero coefficients need no count bound. -/
theorem nonterminalScaleProductSeries_cutoff_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (P : TaylorSeries m (t.band.val + 1)) (hpoly : TaylorSeries.ScaleProducts F P)
    (hP : TaylorSeries.FactorsWithin
      (deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (displayedTerms C γ t.sign t.band t.prefixValues)) P)
    (Nf : ℕ) (M eta epsilon etaW : ℝ) (heta : 0 < eta) (heps : 0 < epsilon) (hW : 0 < etaW)
    (hcount : ∀ p ∈ P, p.2.coeff ≠ 0 → p.2.factors.length ≤ Nf)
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
        SubJetBound (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) P -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (TaylorSeries.truncate M P))
          ((A.test idx).input z) word (D * Real.exp (-(M - (Nf : ℝ) * eta - epsilon - etaW) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  apply nonterminalScaleProductSeries_cutoff_of_factor_cost C γ scaleCoeff scaleRep h_src A E B K hG
    t ht hnext P hpoly hP M eta ((Nf : ℝ) * eta) epsilon etaW heta heps hW ?_ hside
  intro p hp hpM hc
  have hn : (p.2.factors.length : ℝ) ≤ Nf := Nat.cast_le.mpr (hcount p hp hc)
  nlinarith

end Hilbert16.ExponentialMonomial
