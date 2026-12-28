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
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FiniteTermSeries
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalDeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalMultiplier
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveSubstitution
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Complete terminal substitution for both signs of the adjusted cutoff -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- If the adjusted cutoff is nonpositive, the formal positive factor is
empty and the extracted finite factor term already has the required decay.
Together with positive substitution this covers every adjusted cutoff. -/
theorem terminalFiniteSubstitution_error_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (M : ℝ) (hmargin : t.budget + 1 ≤ M) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)),
          S.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ S.domain →
        SubJetBound (fun x =>
          TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
            (BandExpansion.factorTermSeries kids t.band.isLt τ) * terminalRoomMultiplier C hm τ S.room x -
          TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
            (BandExpansion.fullTermSeries F kids t.band.isLt M τ)) ((A.test idx).input z) word
          (D * Real.exp (-(t.budget + (1 / 2 : ℝ)) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  by_cases hpos : 0 < M - τ.rate t.band - min 0 (TaylorSeries.minExponent (BandExpansion.factorProduct kids τ))
  · exact terminalPositiveSubstitution_error_uniform C γ scaleCoeff scaleRep h_src A E B t ht hm τ hτ M hmargin hpos
  · have hnonpos := le_of_not_gt hpos
    let L := min 0 (TaylorSeries.minExponent (BandExpansion.factorProduct kids τ))
    let e := τ.rate t.band
    let P := BandExpansion.factorTermSeries kids t.band.isLt τ
    have hP := BandExpansion.factorTermSeries_factorsWithin_deep kids _ t.band.isLt τ hτ
    obtain ⟨Hf, Df, hDf, hHf, hfinite⟩ := terminalDeepSeries_bound_uniform C γ scaleCoeff scaleRep h_src A E B
      t ht hm P hP (e + L) (1 / 8 : ℝ) (BandExpansion.factorTermSeries_lowerBound kids t.band.isLt τ) (by norm_num)
    obtain ⟨Hp, Dp, hDp, hHp, hpositive⟩ := terminalRoomMultiplier_uniform_bound C γ scaleCoeff scaleRep h_src A E B t ht hm τ
    let r := R.derivatives.sup List.length
    let D := (2 : ℝ) ^ r * Df * Dp
    have hD : 0 ≤ D := by dsimp [D]; positivity
    let H : RateThreshold m := ⟨Hf.comparisons ++ Hp.comparisons⟩
    refine ⟨H, D, hD, ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hHf v hv
      · exact hHp v hv
    · intro idx word hw z hz hb hr S hS hxS
      have hrf : Hf.Ready (A.test idx).path z.re := fun v hv => hr v (List.mem_append_left _ hv)
      have hrp : Hp.Ready (A.test idx).path z.re := fun v hv => hr v (List.mem_append_right _ hv)
      let U := S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
      have hU : IsOpen U := S.domain_open.inter
        (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
      have hxU : (A.test idx).input z ∈ U :=
        ⟨hxS, ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1⟩
      have hsub : U ⊆ S.room.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger) :=
        fun x hx => ⟨((S.mem_domain x).mp hx.1).1, hx.2⟩
      let V := fun T x => TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x) T
      have hF := (terminalDeepSeries_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm P hP S.room).mono hsub
      have hActual := terminalRoomMultiplier_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm τ S
      have hfj := hfinite idx word (h_src.2.2.1 hw) z hz hb.2 hrf S.room hS ((S.mem_domain _).mp hxS).1
      have hpj := hpositive idx word hw z hz hb hrp S hS hxS
      have hh := subJetBound_mul hU hF hActual hxU hfj hpj
      have hnil := BandExpansion.fullTermSeries_eq_nil_terminal_of_nonpos F kids t.band.isLt hm M τ hnonpos
      have heq : (fun x => V P x * terminalRoomMultiplier C hm τ S.room x -
          V (BandExpansion.fullTermSeries F kids t.band.isLt M τ) x) =
          fun x => V P x * terminalRoomMultiplier C hm τ S.room x := by
        funext x
        simp only [V, hnil, TaylorSeries.value, List.map_nil, List.sum_nil, sub_zero]
      rw [heq]
      refine hh.mono ?_
      let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
      have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
      have hrate : t.budget + (1 / 2 : ℝ) ≤ e + L - (1 / 8 : ℝ) := by
        change M - e - L ≤ 0 at hnonpos
        linarith
      have hdecay : Real.exp (-(e + L - (1 / 8 : ℝ)) * u) ≤
          Real.exp (-(t.budget + (1 / 2 : ℝ)) * u) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hrate hu])
      calc
        _ = ((2 : ℝ) ^ word.length * Df * Dp) * Real.exp (-(e + L - (1 / 8 : ℝ)) * u) := by ring
        _ ≤ D * Real.exp (-(t.budget + (1 / 2 : ℝ)) * u) := mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)) hDf) hDp)
          hdecay (Real.exp_nonneg _) hD

end Hilbert16.ExponentialMonomial
