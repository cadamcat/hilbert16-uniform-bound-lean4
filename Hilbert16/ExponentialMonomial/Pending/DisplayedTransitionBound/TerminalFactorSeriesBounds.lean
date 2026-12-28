import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.NumericalWeightThreshold
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalChildJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalSeriesJets
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Retest.FormalArray
/-! # Uniform bounds for all deep terminal factor series of one term -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Compact terminal coefficient jets retain each atlas support lower bound,
with any positive loss for the differentiated owning weights. -/
theorem terminalDeepFactorSeries_uniform_bound
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (eta : ℝ) (heta : 0 < eta) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ Q.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        ∀ f ∈ τ.factors,
          SubJetBound (fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x)
            (s.scaleValue t.band x) (BandExpansion.factorSeries kids f.1 f.2))
            ((A.test idx).input z) word
            (D * Real.exp (-(atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2 - eta) *
              (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  obtain ⟨Dc, hDc, hcoef⟩ := displayedTerminalDeepChildren_jets_uniform C γ scaleCoeff scaleRep h_src A E B
  obtain ⟨Bw, _, hweight⟩ := transitionWeightJet_family_small_loss B eta heta
  let r := Q.derivatives.sup List.length
  let V := ((m : ℝ) + 1) * Real.exp 1
  let weights := τ.factors.flatMap fun f => (kids.kids f.1 f.2).toList.flatMap fun a =>
    Q.derivatives.toList.map fun w => transitionWeightJetFactor F t.band w a Bw V
  have hn : ∀ v ∈ weights, 0 ≤ v := by
    intro v hv
    obtain ⟨f, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨a, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact transitionWeightJetFactor_nonneg F t.band w a Bw V
  let Dw := 1 + weights.sum
  have hDw : 1 ≤ Dw := by dsimp [Dw]; linarith [List.sum_nonneg hn]
  have hfactor : ∀ f ∈ τ.factors, ∀ a ∈ kids.kids f.1 f.2, ∀ w ∈ Q.derivatives,
      transitionWeightJetFactor F t.band w a Bw V ≤ Dw := by
    intro f hf a ha w hw
    have hmem : transitionWeightJetFactor F t.band w a Bw V ∈ weights :=
      List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr ha,
        List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩⟩⟩
    have hh := List.single_le_sum hn _ hmem
    dsimp [Dw]; linarith
  let N := (τ.factors.map fun f => (kids.kids f.1 f.2).card).sum
  have hcard : ∀ f ∈ τ.factors, (kids.kids f.1 f.2).card ≤ N := by
    intro f hf
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
  let D := 1 + (N : ℝ) * (2 : ℝ) ^ r * Dw * Dc
  have hD : 1 ≤ D := by
    have hnonneg : 0 ≤ (N : ℝ) * (2 : ℝ) ^ r * Dw * Dc := by positivity
    dsimp [D]; linarith
  let H := transitionWeightLossThreshold A eta
  refine ⟨H, D, hD, transitionWeightLossThreshold_commonFar A eta, ?_⟩
  intro idx word hw z hz hb hr s hs hxs f hf
  let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
  have hxO := ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1
  have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
  have hdom : ∀ a ∈ kids.kids f.1 f.2, Q.ordinary.larger ⊆
      ((C.backgroundAtlas f.1).coefficient t.sign (castLeaf (PacketLabel.child t.band f.2 a) hm)).domain :=
    fun a ha => displayedDeepFactorChild_terminal_domain C γ scaleCoeff scaleRep h_src A E B
      t ht hm f (mem_termFactors hτ hf) ha
  have hwt : ∀ a ∈ kids.kids f.1 f.2,
      SubJetBound (fun x => TaylorSeries.weight (s.scaleValue t.band x) a)
        ((A.test idx).input z) word (Dw * Real.exp (-(a - eta) * u)) := by
    intro a ha v hv
    simp only [TaylorSeries.weight]
    rw [transitionWeightJet_eq_complexIndependentJet (E idx) t.sign t.band a v hz.1 s hxs hs]
    have hvQ := Q.derivatives_sublist word hw v hv
    exact (hweight idx t.sign t.band a v hvQ z (BandRoom.fringe_subset_belowSide _ hz) hb hr).trans
      (mul_le_mul_of_nonneg_right (hfactor f hf a ha v hvQ) (Real.exp_nonneg _))
  have hc := (hcoef t ht hm word hw ((A.test idx).input z) hxO).1 f (mem_termFactors hτ hf)
  have hh := terminalAtlasChildSeries_subJetBound C hm s Q f.1 f.2 (kids.kids f.1 f.2) hdom
    hxs hxO (zero_le_one.trans hDw) (zero_le_one.trans hDc) hu
    (deepChildren_bound C γ scaleCoeff scaleRep h_src A E B t ht f.1 f.2) hwt hc
  have hcardR : ((kids.kids f.1 f.2).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard f hf
  have hpow : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ r :=
    pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)
  have hsmall := mul_le_mul hcardR hpow (by positivity : 0 ≤ (2 : ℝ) ^ word.length) (Nat.cast_nonneg N)
  have hscaled := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans hDw)) (zero_le_one.trans hDc)
  refine hh.mono (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  dsimp [D]; linarith

end Hilbert16.ExponentialMonomial
