import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductSmooth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBaseTerm
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorProductBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalIncrementSmooth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveExpansion
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalTermFactorization
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalWeightedFactorUniform
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual terminal terms after truncating their atlas factors -/

noncomputable section

open Classical Set
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Replacing all actual terminal atlas factors by their deep finite series,
while retaining the actual background multiplier, leaves a full unit beyond
the requested budget for every requested sublist jet. -/
theorem terminalTermFactorTruncation_error_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)),
          S.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ S.domain →
        SubJetBound (fun x => τ.value (S.valuation x) -
          ((TaylorSeries.weight (S.room.scaleValue t.band x) (τ.rate t.band) *
            (BandExpansion.baseTerm τ).value (terminalChildValuation C t.sign hm x)) *
            TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
              (BandExpansion.factorProduct kids τ)) *
            Complex.exp (∑ l, (τ.background l : ℂ) *
              ((C.background t.sign t.band l).value (S.room.background l) x -
                (terminalChildValuation C t.sign hm x).background l))) ((A.test idx).input z) word
          (D * Real.exp (-(t.budget + 1) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  obtain ⟨Hf, Df, hDf, hHf, hfactor⟩ := terminalWeightedFactorProduct_error_uniform
    C γ scaleCoeff scaleRep h_src A E B t ht hm τ hτ
  obtain ⟨Hp, Dp, _, _, hDp, _, _, hHp, hpositive⟩ := terminalPositiveExpansion_error_uniform
    C γ scaleCoeff scaleRep h_src A E B t ht hm τ 1 (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  let r := R.derivatives.sup List.length
  let D := (2 : ℝ) ^ r * Df * Dp
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let H : RateThreshold m := ⟨Hf.comparisons ++ Hp.comparisons⟩
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHf e he
    · exact hHp e he
  · intro idx word hw z hz hb hr S hS hxS
    have hrf : Hf.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrp : Hp.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hfj := hfactor idx word hw z hz hb hrf S hS hxS
    have hpj := (hpositive idx word hw z hz hb hrp S hS hxS).1
    let U := S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
    have hU : IsOpen U := S.domain_open.inter
      (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
    have hxU : (A.test idx).input z ∈ U :=
      ⟨hxS, ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1⟩
    have hsub : U ⊆ S.room.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger) :=
      fun x hx => ⟨((S.mem_domain x).mp hx.1).1, hx.2⟩
    have hW : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => TaylorSeries.weight (S.room.scaleValue t.band x) (τ.rate t.band)) U :=
      (scaledExponential_smooth S.room (-(τ.rate t.band : ℂ)) t.band).mono
        (fun x hx => ((S.mem_domain x).mp hx.1).1)
    obtain ⟨_, _, hBase, _⟩ := terminalBaseTerm_jets_bounded C γ scaleCoeff scaleRep h_src A E B t ht hm τ
    have hFin := (terminalDeepFactorProduct_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm τ hτ S.room).mono hsub
    have hCur : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (τ.factors.map fun f => (S.valuation x).factor f).prod) U :=
      (TaylorRoom.factorList_value_smooth S τ (fun f hf => mem_termFactors hτ hf)).mono inter_subset_left
    have hPos : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Complex.exp (∑ l, (τ.background l : ℂ) *
        ((C.background t.sign t.band l).value (S.room.background l) x -
          (terminalChildValuation C t.sign hm x).background l))) U := by
      apply ContDiffOn.cexp
      apply ContDiffOn.sum
      intro l _
      exact contDiffOn_const.mul
        (terminalBackgroundIncrement_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm l S).2
    have hh := subJetBound_mul hU ((hW.mul (hBase.mono inter_subset_right)).mul (hCur.sub hFin)) hPos hxU hfj hpj
    have heq : (fun x =>
        ((TaylorSeries.weight (S.room.scaleValue t.band x) (τ.rate t.band) *
          (BandExpansion.baseTerm τ).value (terminalChildValuation C t.sign hm x)) *
          ((τ.factors.map fun f => (S.valuation x).factor f).prod -
            TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
              (BandExpansion.factorProduct kids τ))) *
          Complex.exp (∑ l, (τ.background l : ℂ) *
            ((C.background t.sign t.band l).value (S.room.background l) x -
              (terminalChildValuation C t.sign hm x).background l))) =
        fun x => τ.value (S.valuation x) -
          ((TaylorSeries.weight (S.room.scaleValue t.band x) (τ.rate t.band) *
            (BandExpansion.baseTerm τ).value (terminalChildValuation C t.sign hm x)) *
            TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
              (BandExpansion.factorProduct kids τ)) *
            Complex.exp (∑ l, (τ.background l : ℂ) *
              ((C.background t.sign t.band l).value (S.room.background l) x -
                (terminalChildValuation C t.sign hm x).background l)) := by
      funext x
      rw [taylorRoom_term_terminal_factorization hm S τ x]
      ring
    rw [heq] at hh
    refine hh.mono ?_
    calc
      _ = ((2 : ℝ) ^ word.length * Df * Dp) *
          Real.exp (-(t.budget + 1) * (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) := by ring
      _ ≤ D * _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)) hDf) hDp) (Real.exp_nonneg _)

end Hilbert16.ExponentialMonomial
