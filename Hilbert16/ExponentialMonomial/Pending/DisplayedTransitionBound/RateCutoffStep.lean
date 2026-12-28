import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PolynomialArgumentError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PolynomialPerturbation
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryAlgebra
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PowerBoundaryJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentStructure
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentValues
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateTranslationExponent
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinExponential
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # One dependent rate cutoff from bounded aggregate arguments -/

noncomputable section

open Classical Set Filter
open scoped Topology BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}

/-- One dependent rate step preserves the argument error and original
multiplication boundary errors. The analytic Taylor order appears only in
numerical constants, while the outer dependent scale is kept separate. -/
theorem rateDifference_cutoff_subJetBound_step
    (hnext : j.val + 1 < m) (K : BandChildren m j.val)
    (parents : List (TaylorTerm m j.val)) (M : ℝ) (l : Fin m)
    (hjl : j < l) (hl : l ∉ Set.range F.freeNode)
    (s : CurrentRoom C sign j) {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ terms)
    (hD : deepChildFactorSet K parents ⊆ termFactors terms)
    {x : ComplexSpace (n + k)} (hx : x ∈ s.domain ∩ S.domain)
    {word : List (ComplexDerivativeSlot (n + k))} {r : ℕ} (hr : word.length ≤ r)
    (N : ℕ) (hN : TaylorSeries.taylorDegree M (BandExpansion.rateArgument F K M l) + 1 ≤ N)
    (Av De Earg Eboundary Ds T : ℝ) (hAv : 0 ≤ Av) (hDe : 0 ≤ De)
    (hEa : 0 ≤ Earg) (hEb : 0 ≤ Eboundary) (hEDe : Earg ≤ De)
    (hbound : SubJetBound (fun y => TaylorSeries.value (S.valuation y) (s.scaleValue j y)
      (BandExpansion.rateArgument F K M l)) x word Av)
    (herror : SubJetBound (fun y => s.translationExponent S.room l y -
      TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.rateArgument F K M l))
      x word Earg)
    (hboundary : ∀ a : ℕ, SubJetBound (fun y =>
      TaylorSeries.value (S.valuation y) (s.scaleValue j y)
        (TaylorSeries.powTrunc M (BandExpansion.rateArgument F K M l) a) *
      TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.rateArgument F K M l) -
      TaylorSeries.value (S.valuation y) (s.scaleValue j y)
        (TaylorSeries.powTrunc M (BandExpansion.rateArgument F K M l) (a + 1))) x word Eboundary)
    (hscale : SubJetBound (S.room.scaleValue l) x word Ds)
    (htaylor : SubJetBound (fun y => s.scaleValue l y - S.room.scaleValue l y -
      S.room.scaleValue l y * (exponentialTaylor N (s.translationExponent S.room l y) - 1))
      x word T) :
    SubJetBound (fun y => s.scaleValue l y - S.room.scaleValue l y -
      TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.rateDifference F K M l))
      x word
      (T + (2 : ℝ) ^ r * Ds *
        ((∑ a ∈ Finset.range N, ‖((a.factorial : ℂ)⁻¹)‖ *
          powerPerturbationConst r (Av + De) a) * Earg +
         (∑ a ∈ Finset.range N, ‖((a.factorial : ℂ)⁻¹)‖ *
          powerBoundaryConst r Av a) * Eboundary)) := by
  let U := s.domain ∩ S.domain
  have hU : IsOpen U := s.domain_open.inter S.domain_open
  let X := BandExpansion.rateArgument F K M l
  let g := fun y => TaylorSeries.value (S.valuation y) (s.scaleValue j y) X
  let f := s.translationExponent S.room l
  let p := fun a y => TaylorSeries.value (S.valuation y) (s.scaleValue j y) (TaylorSeries.powTrunc M X a)
  let L := fun y => TaylorSeries.value (S.valuation y) (s.scaleValue j y) (TaylorSeries.expTrunc M X)
  have hX := BandExpansion.rateArgument_factorsWithin_deep F K M l parents
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g U := nonterminalDeepSeries_smooth hnext K parents X hX s S hD
  have hp : ∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (p a) U := fun a =>
    nonterminalDeepSeries_smooth hnext K parents _
      ((TaylorSeries.factorsWithin_exponential _ X hX).1 M a) s S hD
  have hL : ContDiffOn ℝ (⊤ : ℕ∞) L U :=
    nonterminalDeepSeries_smooth hnext K parents _
      ((TaylorSeries.factorsWithin_exponential _ X hX).2.2 M) s S hD
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U := by
    have hh := positiveRoomExponent_smooth hnext (rateTranslationTerm F l) s S.room
    have heq : positiveRoomExponent hnext (rateTranslationTerm F l) s S.room = f :=
      funext (positiveRoomExponent_rateTranslationTerm hnext l hjl s S.room)
    rw [heq] at hh
    exact hh.mono (fun y hy => ⟨hy.1, ((S.mem_domain y).mp hy.2).1⟩)
  have hp0 : p 0 = fun _ => 1 := by funext y; simp [p, TaylorSeries.powTrunc, TaylorSeries.value_one]
  have hpoly := subJetBound_exponentialTaylor_cutoff_of_argument_error p hU hf hg hp hp0 hx hr
    hAv hDe hEa hEb hEDe hbound herror hboundary N
  have heq : (fun y => exponentialTaylor N (f y) -
      ∑ a ∈ Finset.range N, ((a.factorial : ℂ)⁻¹) * p a y) =
      fun y => exponentialTaylor N (f y) - L y := by
    funext y
    rw [show L y = ∑ a ∈ Finset.range N, ((a.factorial : ℂ)⁻¹) * p a y from
      TaylorSeries.expTrunc_value_padded (S.valuation y) (s.scaleValue j y) M X
        (BandExpansion.rateArgument_positive F K M l) N hN]
  rw [heq] at hpoly
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) (S.room.scaleValue l) U :=
    (S.room.scale_smooth l).mono (fun y hy => ((S.mem_domain y).mp hy.2).1)
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => s.scaleValue l y - S.room.scaleValue l y) U :=
    ((s.scale_smooth l).mono inter_subset_left).sub hs
  have hmul := subJetBound_mul hU hs ((exponentialTaylor_smooth hf N).sub hL) hx hscale hpoly
  have hh := subJetBound_add hU
    (hd.sub (hs.mul ((exponentialTaylor_smooth hf N).sub contDiffOn_const)))
    (hs.mul ((exponentialTaylor_smooth hf N).sub hL)) hx htaylor hmul
  have hev : (fun y => s.scaleValue l y - S.room.scaleValue l y -
      TaylorSeries.value (S.valuation y) (s.scaleValue j y) (BandExpansion.rateDifference F K M l)) =ᶠ[𝓝 x]
      (fun y => (s.scaleValue l y - S.room.scaleValue l y -
        S.room.scaleValue l y * (exponentialTaylor N (f y) - 1)) +
        S.room.scaleValue l y * (exponentialTaylor N (f y) - L y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [BandExpansion.rateDifference_value F K M l hl,
      dependentScale_value_eq_room hnext S l hjl hl y hy.2]
    dsimp [L, X]
    ring
  intro v hv
  rw [(complexIndependentJet_eventuallyEq hev v).self_of_nhds]
  refine (hh v hv).trans ?_
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr
  have hDs : 0 ≤ Ds := hscale.nonneg
  have hc : 0 ≤ (∑ a ∈ Finset.range N, ‖((a.factorial : ℂ)⁻¹)‖ *
      powerPerturbationConst r (Av + De) a) * Earg +
      (∑ a ∈ Finset.range N, ‖((a.factorial : ℂ)⁻¹)‖ * powerBoundaryConst r Av a) * Eboundary := by
    apply add_nonneg
    · exact mul_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _)
        (powerPerturbationConst_nonneg r (add_nonneg hAv hDe) a)) hEa
    · exact mul_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (norm_nonneg _)
        (powerBoundaryConst_nonneg r hAv a)) hEb
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow hDs) hc)

end Hilbert16.ExponentialMonomial
