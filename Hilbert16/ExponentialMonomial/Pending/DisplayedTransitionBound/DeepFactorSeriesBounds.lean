import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorSeriesJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentFactorMargin
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SelectedBackgroundChildRoom
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Uniform bounds for deep factor series at the paid parent margin -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- All deep factor series of a fixed parent term have one prefactor and
threshold. Their exponent losses sum to less than one across the factors. -/
theorem displayedDeepFactorSeries_uniform_bound
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E
      (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (τ : TaylorTerm m t.band.val)
    (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues) (hc : τ.coeff ≠ 0)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives) :
    let etaC := 1 / (2 * ((τ.factors.length : ℝ) + 1))
    let etaW := 1 / (4 * ((τ.factors.length : ℝ) + 1))
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (hnext : t.band.val + 1 < m) (idx : ι)
        (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
          (∀ f ∈ τ.factors, ∀ a ∈ kids.kids f.1 f.2,
            (f.1, Fin.snoc f.2 a) ∈ termFactors terms) →
        ∀ f ∈ τ.factors,
          SubJetBound (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
            (BandExpansion.factorSeries kids f.1 f.2)) ((A.test idx).input z) word
            (D * Real.exp (-(atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2 - etaW - etaC) *
              (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro etaC etaW kids
  have hn : 0 ≤ (τ.factors.length : ℝ) := Nat.cast_nonneg _
  have hetaW : 0 < etaW := by dsimp [etaW]; positivity
  obtain ⟨-, -, Hg, hHg, hgrowth⟩ := displayedParentFactorChildren_fringe_growth
    C γ scaleCoeff scaleRep h_src A E B K hG hside t ht τ hτ hc hword
  obtain ⟨Bw, hBw, hweight⟩ := transitionWeightJet_family_small_loss B etaW hetaW
  let r := R.derivatives.sup List.length
  let V := ((m : ℝ) + 1) * Real.exp 1
  let weights : List ℝ := τ.factors.flatMap fun f =>
    (kids.kids f.1 f.2).toList.flatMap fun a =>
      R.derivatives.toList.map fun w => transitionWeightJetFactor F t.band w a Bw V
  have hweights : ∀ v ∈ weights, 0 ≤ v := by
    intro v hv
    obtain ⟨f, -, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨a, -, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact transitionWeightJetFactor_nonneg F t.band w a Bw V
  let Dw := 1 + weights.sum
  have hDw : 1 ≤ Dw := by dsimp [Dw]; linarith [List.sum_nonneg hweights]
  have hDw0 : 0 ≤ Dw := zero_le_one.trans hDw
  have hfactor : ∀ f ∈ τ.factors, ∀ a ∈ kids.kids f.1 f.2, ∀ w ∈ R.derivatives,
      transitionWeightJetFactor F t.band w a Bw V ≤ Dw := by
    intro f hf a ha w hw
    have hmem : transitionWeightJetFactor F t.band w a Bw V ∈ weights :=
      List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr ha,
        List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩⟩⟩
    have hle := List.single_le_sum hweights _ hmem
    dsimp [Dw]
    linarith
  let N := (τ.factors.map fun f => (kids.kids f.1 f.2).card).sum
  have hcard : ∀ f ∈ τ.factors, (kids.kids f.1 f.2).card ≤ N := by
    intro f hf
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map.mpr ⟨f, hf, rfl⟩)
  let D := 1 + (N : ℝ) * (2 : ℝ) ^ r * Dw * Real.exp |K|
  have hD : 1 ≤ D := by
    have hnonneg : 0 ≤ (N : ℝ) * (2 : ℝ) ^ r * Dw * Real.exp |K| := by positivity
    dsimp [D]
    linarith
  let Hw := transitionWeightLossThreshold A etaW
  let H : RateThreshold m := ⟨Hg.comparisons ++ Hw.comparisons⟩
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHg e he
    · exact transitionWeightLossThreshold_expressions A etaW e he
  · intro hnext idx word hw z hz hb hr s hs hxs terms S hS hxS hfac f hf
    have hrg : Hg.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrw : Hw.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
    have hcoef : ∀ a ∈ kids.kids f.1 f.2,
        SubJetBound (fun x => (S.valuation x).factor (f.1, Fin.snoc f.2 a))
          ((A.test idx).input z) word (Real.exp (etaC * u + |K|)) := by
      intro a ha
      refine selectedBackgroundChild_room_subJetBound (E idx) h_src S hS
        (B.coverage idx z hb) hxS (f.1, Fin.snoc f.2 a) (hfac f hf a ha)
        ⟨_, displayedDeepFactorChild_fringe C γ scaleCoeff scaleRep h_src A E B t ht f
          (mem_termFactors hτ hf) ha, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩ ?_
      intro v hv
      exact hgrowth hnext f hf a ha idx v (R.derivatives_sublist word hw v hv) z hz hb hrg
    have hwt : ∀ a ∈ kids.kids f.1 f.2,
        SubJetBound (fun x => TaylorSeries.weight (s.scaleValue t.band x) a)
          ((A.test idx).input z) word (Dw * Real.exp (-(a - etaW) * u)) := by
      intro a ha v hv
      simp only [TaylorSeries.weight]
      rw [transitionWeightJet_eq_complexIndependentJet (E idx) t.sign t.band a v hz.1 s hxs hs]
      have hvR := R.derivatives_sublist word hw v hv
      exact (hweight idx t.sign t.band a v (h_src.2.2.1 hvR) z
        (BandRoom.fringe_subset_belowSide _ hz) hb.2 hrw).trans
        (mul_le_mul_of_nonneg_right (hfactor f hf a ha v hvR) (Real.exp_nonneg _))
    have hbound := atlasChildSeries_subJetBound_of_bounds hnext s S f.1 f.2 (kids.kids f.1 f.2)
      (hfac f hf) hxs hxS hDw0 hu
      (deepChildren_bound C γ scaleCoeff scaleRep h_src A E B t ht f.1 f.2) hwt hcoef
    have hcardR : ((kids.kids f.1 f.2).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard f hf
    have hpow : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ r :=
      pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)
    have hcD : ((kids.kids f.1 f.2).card : ℝ) * (2 : ℝ) ^ word.length * Dw * Real.exp |K| ≤ D := by
      have hsmall := mul_le_mul hcardR hpow (by positivity : 0 ≤ (2 : ℝ) ^ word.length) (Nat.cast_nonneg N)
      have hscaled := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall hDw0)
        (Real.exp_nonneg |K|)
      dsimp [D]
      linarith
    exact hbound.mono (mul_le_mul_of_nonneg_right hcD (Real.exp_nonneg _))

#print axioms displayedDeepFactorSeries_uniform_bound

end Hilbert16.ExponentialMonomial
