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
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundIncrementBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepBackgroundIncrementUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.NumericalWeightThreshold
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalChildJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalSeriesJets
import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.Pending.TaylorPositiveMinExponent
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Retest.FormalArray
/-! # Terminal background increments have decaying independent jets -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Positive ordinary terminal children and the deep transition error give
positive decay for all requested independent jets of the terminal increment.
The exponent, threshold and prefactor precede all members and representatives. -/
theorem terminalBackgroundIncrement_decay_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m) (l : Fin m) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (sigma : ℝ) (H : RateThreshold m) (D : ℝ), 0 < sigma ∧ 1 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)),
          S.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ S.domain →
        let f := fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x)
          (S.room.scaleValue t.band x) (BandExpansion.backgroundIncrement kids l)
        let g := fun x => (C.background t.sign t.band l).value (S.room.background l) x -
          (terminalChildValuation C t.sign hm x).background l
        let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
        SubJetBound f ((A.test idx).input z) word (D * Real.exp (-sigma * u)) ∧
        SubJetBound g ((A.test idx).input z) word (D * Real.exp (-sigma * u)) := by
  intro kids
  let children := (kids.kids l 0).filter fun a => 0 < a
  let P := atlasChildSeries l (0 : Space t.band.val) children
  have hpos : TaylorSeries.Positive P := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
  let delta := TaylorSeries.minExponent P
  have hdelta : 0 < delta := TaylorSeries.minExponent_pos P hpos
  have hlower : ∀ a ∈ children, delta ≤ a := by
    intro a ha
    exact TaylorSeries.minExponent_lowerBound P (a, TaylorTerm.factor l (Fin.snoc 0 a))
      (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩)
  let eta := delta / 2
  have heta : 0 < eta := by dsimp [eta]; positivity
  let sigma := min eta 2
  have hsigma : 0 < sigma := lt_min heta (by norm_num)
  obtain ⟨Dc, hDc, hcoef⟩ := displayedTerminalDeepChildren_jets_uniform C γ scaleCoeff scaleRep h_src A E B
  obtain ⟨Bw, _, hweight⟩ := transitionWeightJet_family_small_loss B eta heta
  let V := ((m : ℝ) + 1) * Real.exp 1
  let weights := children.toList.flatMap fun a => R.derivatives.toList.map fun w =>
    transitionWeightJetFactor F t.band w a Bw V
  have hweights : ∀ v ∈ weights, 0 ≤ v := by
    intro v hv
    obtain ⟨a, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact transitionWeightJetFactor_nonneg F t.band w a Bw V
  let Dw := 1 + weights.sum
  have hDw : 1 ≤ Dw := by dsimp [Dw]; linarith [List.sum_nonneg hweights]
  have hfactor : ∀ a ∈ children, ∀ w ∈ R.derivatives,
      transitionWeightJetFactor F t.band w a Bw V ≤ Dw := by
    intro a ha w hw
    have hmem : transitionWeightJetFactor F t.band w a Bw V ∈ weights :=
      List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr ha,
        List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩⟩
    have hh := List.single_le_sum hweights _ hmem
    dsimp [Dw]
    linarith
  let r := R.derivatives.sup List.length
  let Ds := 1 + (children.card : ℝ) * (2 : ℝ) ^ r * Dw * Dc
  have hDs : 1 ≤ Ds := by
    have hh : 0 ≤ (children.card : ℝ) * (2 : ℝ) ^ r * Dw * Dc :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        (zero_le_one.trans hDw)) (zero_le_one.trans hDc)
    dsimp [Ds]
    linarith
  let D := Ds + B.constant
  have hD : 1 ≤ D := by dsimp [D]; linarith [B.constant_positive]
  let H := transitionWeightLossThreshold A eta
  refine ⟨sigma, H, D, hsigma, hD, transitionWeightLossThreshold_commonFar A eta, ?_⟩
  intro idx word hw z hz hb hr S hS hxS f g u
  have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
  have hxO := ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1
  have hxs := ((S.mem_domain _).mp hxS).1
  have hk : kids.kids l 0 =
      (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l).truncation.terms := by
    dsimp [kids, deepChildren]
    rw [dite_eq_right (not_not.mpr rfl)]
  have hdom : ∀ a ∈ children, Q.ordinary.larger ⊆
      ((C.backgroundAtlas l).coefficient t.sign (castLeaf (PacketLabel.child t.band 0 a) hm)).domain :=
    fun a ha => displayedDeepBackgroundChild_terminal_domain C γ scaleCoeff scaleRep h_src A E B
      t ht hm l (hk ▸ (Finset.mem_filter.mp ha).1)
  have hc : ∀ a ∈ children, SubJetBound
      (fun x => (terminalChildValuation C t.sign hm x).factor (l, Fin.snoc 0 a))
      ((A.test idx).input z) word Dc := fun a ha =>
    (hcoef t ht hm word (h_src.2.2.1 hw) _ hxO).2.1 l a (Finset.mem_filter.mp ha).1
  have hwj : ∀ a ∈ children, SubJetBound
      (fun x => TaylorSeries.weight (S.room.scaleValue t.band x) a)
      ((A.test idx).input z) word (Dw * Real.exp (-(a - eta) * u)) := by
    intro a ha v hv
    simp only [TaylorSeries.weight]
    rw [transitionWeightJet_eq_complexIndependentJet (E idx) t.sign t.band a v hz.1 S.room hxs hS]
    have hvR := R.derivatives_sublist word hw v hv
    exact (hweight idx t.sign t.band a v (h_src.2.2.1 hvR) z
      (BandRoom.fringe_subset_belowSide _ hz) hb.2 hr).trans
      (mul_le_mul_of_nonneg_right (hfactor a ha v hvR) (Real.exp_nonneg _))
  have heq : f = fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x)
      (S.room.scaleValue t.band x) (atlasChildSeries l 0 children) := by
    funext x
    exact BandExpansion.backgroundIncrement_value_eq_positive kids l _ _
  have hf : SubJetBound f ((A.test idx).input z) word (Ds * Real.exp (-sigma * u)) := by
    rw [heq]
    have hh := terminalAtlasChildSeries_subJetBound C hm S.room Q l 0 children hdom hxs hxO
      (zero_le_one.trans hDw) (zero_le_one.trans hDc) hu hlower hwj hc
    refine hh.mono ?_
    have hpow : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ r :=
      pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)
    have hscale : (children.card : ℝ) * (2 : ℝ) ^ word.length * Dw * Dc ≤ Ds := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg children.card)) (zero_le_one.trans hDw))
          (zero_le_one.trans hDc)
      dsimp [Ds]
      linarith
    apply mul_le_mul hscale _ (Real.exp_nonneg _) (zero_le_one.trans hDs)
    apply Real.exp_le_exp.mpr
    have hsig : sigma ≤ delta - eta := by
      dsimp [sigma, eta]
      linarith [min_le_left (delta / 2) (2 : ℝ)]
    nlinarith
  let U := S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
  have hU : IsOpen U := S.domain_open.inter
    (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
  have hxU : (A.test idx).input z ∈ U := ⟨hxS, hxO⟩
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) f U := by
    rw [heq]
    exact (terminalAtlasChildSeries_smooth C hm S.room Q l 0 children hdom).mono
      (fun x hx => ⟨((S.mem_domain x).mp hx.1).1, hx.2⟩)
  have hgs : ContDiffOn ℝ (⊤ : ℕ∞) g U := by
    apply (((C.background t.sign t.band l).smooth (S.room.background l)).mono
      (fun x hx => ((S.room.mem_domain x).mp ((S.mem_domain x).mp hx.1).1).2 l)).sub
    exact (ordinaryCoefficient_pullback_smooth ((C.backgroundAtlas l).coefficient t.sign 0) Q
      (displayedZeroLeaf_terminal_domain C γ scaleCoeff scaleRep h_src t ht l t.sign)).mono inter_subset_right
  have herr := backgroundIncrement_deep_subJetBound_terminal C γ scaleCoeff scaleRep h_src A E B
    t ht hm idx hz hb S hxS hS l hw
  have heT : Real.exp (-(max 0 t.budget + displayedTransitionDepth C γ t) * u) ≤
      Real.exp (-sigma * u) := by
    apply Real.exp_le_exp.mpr
    nlinarith [displayedDeepBudget_ge_two C γ t, min_le_right eta (2 : ℝ)]
  have he : SubJetBound (fun x => g x - f x) ((A.test idx).input z) word
      (B.constant * Real.exp (-sigma * u)) :=
    herr.mono (mul_le_mul_of_nonneg_left heT B.constant_positive.le)
  have hsum := subJetBound_add hU (hgs.sub hfs) hfs hxU he hf
  have hcancel : (fun x => (g x - f x) + f x) = g := by funext x; ring
  rw [hcancel] at hsum
  refine ⟨hf.mono (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith [B.constant_positive])
    (Real.exp_nonneg _)), hsum.mono (le_of_eq ?_)⟩
  dsimp [D]
  ring

end Hilbert16.ExponentialMonomial
