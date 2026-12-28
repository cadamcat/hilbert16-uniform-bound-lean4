import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BoundedExponentialJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgument
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateArgumentUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateErrorUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RootRateExponential
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinExponential
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Bounded actual and formal root rate exponentials -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original root rate cutoff and actual multiplier have common
numerical bounds in the larger-cutoff regime, without spending phase loss. -/
theorem rootRateFactor_uniform_of_source_count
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
    (hM : (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta < M)
    (hdepth : M ≤ max 0 t.budget + displayedTransitionDepth C γ t)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight)
    (epsilon : ℝ) (heps : 0 < epsilon)
    (hgap : epsilon < M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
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
        let f := fun x => Complex.exp (positiveRoomExponent hnext (BandExpansion.rateOnlyTerm τ) s S.room x)
        let g := fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
          (TaylorSeries.expTrunc M (BandExpansion.rootRateArgument F kids M τ))
        SubJetBound f ((A.test idx).input z) word D ∧
        SubJetBound g ((A.test idx).input z) word D ∧
        SubJetBound (fun x => f x - g x) ((A.test idx).input z) word
          (D * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  obtain ⟨Hv, Av, hAv, hHv, hvalue⟩ := rootRateArgument_uniform_of_source_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hparent hbound eta heta hM hside
  obtain ⟨He, De, hDe, hHe, herror⟩ := rootRateArgument_error_uniform_of_source_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hparent hbound eta heta hM hdepth hside
    (epsilon / 2) (by linarith) (by linarith)
  obtain ⟨Hx, Dx, hDx, hHx, hexpError⟩ := rootRateExponential_uniform_of_source_count
    C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hparent hbound eta heta hM hdepth hside
    epsilon heps hgap
  let r := R.derivatives.sup List.length
  let Da := boundedExponentialJetConst r (Av + De)
  have hDa : 0 ≤ Da := boundedExponentialJetConst_nonneg r _
  let D := max 1 (Da + Dx)
  have hDal : Da ≤ D := (by linarith : Da ≤ Da + Dx).trans (le_max_right _ _)
  have hDxl : Dx ≤ D := (by linarith : Dx ≤ Da + Dx).trans (le_max_right _ _)
  let H : RateThreshold m := ⟨(Hv.comparisons ++ He.comparisons) ++ Hx.comparisons⟩
  refine ⟨H, D, le_max_left _ _, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hHv e he
      · exact hHe e he
    · exact hHx e he
  · intro idx word hw z hz hb hr s hs hxs terms S hS hxS hD f g
    have hrv : Hv.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_left _ (List.mem_append_left _ he))
    have hre : He.Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_append_left _ (List.mem_append_right _ he))
    have hrx : Hx.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    let U := s.domain ∩ S.domain
    have hU : IsOpen U := s.domain_open.inter S.domain_open
    have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
    let a := positiveRoomExponent hnext (BandExpansion.rateOnlyTerm τ) s S.room
    let v := fun x => TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
      (BandExpansion.rootRateArgument F kids M τ)
    have ha : ContDiffOn ℝ (⊤ : ℕ∞) a U :=
      (positiveRoomExponent_smooth hnext (BandExpansion.rateOnlyTerm τ) s S.room).mono
        (fun x hx => ⟨hx.1, ((S.mem_domain x).mp hx.2).1⟩)
    have hX := BandExpansion.rootRateArgument_factorsWithin_deep F kids M τ
      (displayedTerms C γ t.sign t.band t.prefixValues)
    have hv : ContDiffOn ℝ (⊤ : ℕ∞) v U := nonterminalDeepSeries_smooth hnext kids _ _ hX s S hD
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) g U := nonterminalDeepSeries_smooth hnext kids _ _
      ((TaylorSeries.factorsWithin_exponential _ _ hX).2.2 M) s S hD
    have hu : 0 ≤ (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re :=
      fringe_diagonal_real_nonneg idx t.sign t.band hz
    have he1 : Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon / 2) *
        (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith
    have harg := subJetBound_add hU hv (ha.sub hv) hxU
      (hvalue idx word hw z hz hb hrv s hs hxs terms S hS hxS hD)
      ((herror idx word hw z hz hb hre s hs hxs terms S hS hxS hD).mono
        (mul_le_of_le_one_right hDe he1))
    have hid : (fun x => v x + (a x - v x)) = a := by funext x; ring
    rw [hid] at harg
    have hactual : SubJetBound f ((A.test idx).input z) word Da :=
      subJetBound_exp_of_uniform hU ha hxU (Finset.le_sup hw) harg
    have herr := hexpError idx word hw z hz hb hrx s hs hxs terms S hS hxS hD
    have he2 : Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
        (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith
    have hformal := subJetBound_sub hU ha.cexp (ha.cexp.sub hg) hxU hactual
      (herr.mono (mul_le_of_le_one_right hDx he2))
    have hid' : (fun x => f x - (f x - g x)) = g := by funext x; ring
    rw [hid'] at hformal
    exact ⟨hactual.mono hDal, hformal.mono (le_max_right _ _),
      herr.mono (mul_le_mul_of_nonneg_right hDxl (Real.exp_nonneg _))⟩

end Hilbert16.ExponentialMonomial
