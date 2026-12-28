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
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.NumericalWeightThreshold
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalSeriesJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalTermOrdinary
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Retest.FormalArray
/-! # Finite omitted terminal series retain any prescribed weight loss -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Compact ordinary coefficient domains bound a finite terminal series tail
at its cutoff minus any positive loss, uniformly over the family and words. -/
theorem terminalSeries_tail_subJetBound_uniform
    (C : PacketCore Tag F n b) {Q : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b Q ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (sign : Bool) (j : Fin m) (hm : j.val + 1 = m)
    (P : TaylorSeries m (j.val + 1)) (M eta : ℝ) (heta : 0 < eta)
    {Kc : Set (ComplexSpace n)} (hKc : IsCompact Kc) (hQK : Q.ordinary.larger ⊆ Kc)
    (hfac : ∀ p ∈ P, ∀ f ∈ p.2.factors, Kc ⊆
      ((C.backgroundAtlas f.1).coefficient sign (fun i => f.2 (Fin.cast hm.symm i))).domain)
    (hbg : ∀ l : Fin m, Kc ⊆ ((C.backgroundAtlas l).coefficient sign 0).domain) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ Q.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room sign j).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C sign j), s.lift = (E idx).lift sign j → (A.test idx).input z ∈ s.domain →
        SubJetBound (fun x => TaylorSeries.value (terminalChildValuation C sign hm x) (s.scaleValue j x)
          (P.filter fun p => decide (M ≤ p.1))) ((A.test idx).input z) word
          (D * Real.exp (-(M - eta) * (((A.test idx).geometry.determination sign j).scale j z).re)) := by
  obtain ⟨Dc, hDc, hcoef⟩ := terminalSeries_coefficients_jets_bounded C sign hm P Q.derivatives
    Q.derivatives_sublist hKc hfac hbg
  obtain ⟨Bw, _, hweight⟩ := transitionWeightJet_family_small_loss B eta heta
  let V := ((m : ℝ) + 1) * Real.exp 1
  let weights := P.flatMap fun p => Q.derivatives.toList.map fun w =>
    transitionWeightJetFactor F j w p.1 Bw V
  have hn : ∀ v ∈ weights, 0 ≤ v := by
    intro v hv
    obtain ⟨p, _, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact transitionWeightJetFactor_nonneg F j w p.1 Bw V
  let Dw := 1 + weights.sum
  have hDw : 1 ≤ Dw := by dsimp [Dw]; linarith [List.sum_nonneg hn]
  have hfactor : ∀ p ∈ P, ∀ w ∈ Q.derivatives,
      transitionWeightJetFactor F j w p.1 Bw V ≤ Dw := by
    intro p hp w hw
    have hmem : transitionWeightJetFactor F j w p.1 Bw V ∈ weights :=
      List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩⟩
    have hh := List.single_le_sum hn _ hmem
    dsimp [Dw]
    linarith
  let r := Q.derivatives.sup List.length
  let D := (P.length : ℝ) * (2 : ℝ) ^ r * Dw * Dc
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    (zero_le_one.trans hDw)) (zero_le_one.trans hDc)
  let H := transitionWeightLossThreshold A eta
  refine ⟨H, D, hD, transitionWeightLossThreshold_commonFar A eta, ?_⟩
  intro idx word hw z hz hb hr s hs hxs
  let U := s.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
  have hU : IsOpen U := s.domain_open.inter
    (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
  have hxO := ordinaryProjection_input_mem (A.test idx) sign j hz.1
  have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxO⟩
  let u := (((A.test idx).geometry.determination sign j).scale j z).re
  have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx sign j hz
  let L := P.filter fun p => decide (M ≤ p.1)
  let W := fun (p : ℝ × TaylorTerm m (j.val + 1)) x => TaylorSeries.weight (s.scaleValue j x) p.1
  let G := fun (p : ℝ × TaylorTerm m (j.val + 1)) x => p.2.value (terminalChildValuation C sign hm x)
  have hW : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (W p) U := fun p =>
    (scaledExponential_smooth s (-(p.1 : ℂ)) j).mono inter_subset_left
  have hG : ∀ p ∈ P, ContDiffOn ℝ (⊤ : ℕ∞) (G p) U := by
    intro p hp
    have heq : G p = fun x => (terminalTermOrdinary C sign hm p.2).value (ordinaryProjection x) :=
      funext fun x => (terminalTermOrdinary_value C sign hm p.2 x).symm
    rw [heq]
    apply (ordinaryCoefficient_pullback_smooth (terminalTermOrdinary C sign hm p.2) Q ?_).mono inter_subset_right
    intro x hx
    exact terminalTermOrdinary_mem_domain C sign hm p.2 x
      (fun f hf => hfac p hp f hf (hQK hx)) (fun l => hbg l (hQK hx))
  let K := (2 : ℝ) ^ r * Dw * Dc * Real.exp (-(M - eta) * u)
  have hterm : ∀ p ∈ L, SubJetBound (fun x => W p x * G p x) ((A.test idx).input z) word K := by
    intro p hp
    have hpP := (List.mem_filter.mp hp).1
    have hpM : M ≤ p.1 := of_decide_eq_true (List.mem_filter.mp hp).2
    have hwj : SubJetBound (W p) ((A.test idx).input z) word (Dw * Real.exp (-(p.1 - eta) * u)) := by
      intro v hv
      simp only [W, TaylorSeries.weight]
      rw [transitionWeightJet_eq_complexIndependentJet (E idx) sign j p.1 v hz.1 s hxs hs]
      have hvQ := Q.derivatives_sublist word hw v hv
      exact (hweight idx sign j p.1 v hvQ z (BandRoom.fringe_subset_belowSide _ hz) hb hr).trans
        (mul_le_mul_of_nonneg_right (hfactor p hpP v hvQ) (Real.exp_nonneg _))
    have hcj := hcoef p hpP word hw ((A.test idx).input z) (hQK hxO)
    have hh := subJetBound_mul hU (hW p) (hG p hpP) hxU hwj hcj
    refine hh.mono ?_
    have hpow : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ r :=
      pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)
    calc
      _ = ((2 : ℝ) ^ word.length * Dw * Dc) * Real.exp (-(p.1 - eta) * u) := by ring
      _ ≤ K := mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (zero_le_one.trans hDw))
          (zero_le_one.trans hDc))
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _) (by positivity)
  have hsum := subJetBound_list_sum_const (K := K) hU
    (fun p hp => (hW p).mul (hG p (List.mem_filter.mp hp).1)) hxU (by dsimp [K]; positivity) hterm
  change SubJetBound (fun x => (L.map fun p => W p x * G p x).sum) ((A.test idx).input z) word _
  refine hsum.mono ?_
  have hlen : (L.length : ℝ) ≤ (P.length : ℝ) := by exact_mod_cast List.length_filter_le _ P
  calc
    _ ≤ (P.length : ℝ) * K := mul_le_mul_of_nonneg_right hlen (by dsimp [K]; positivity)
    _ = D * Real.exp (-(M - eta) * u) := by dsimp [D, K]; ring

end Hilbert16.ExponentialMonomial
