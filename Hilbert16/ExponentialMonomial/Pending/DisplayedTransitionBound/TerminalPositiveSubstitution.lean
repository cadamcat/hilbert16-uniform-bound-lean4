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
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepFactorMinimum
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FiniteTermSeries
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalDeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalMultiplier
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveExpansion
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Terminal positive substitution at the actual adjusted cutoff -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- At a positive adjusted cutoff, the finite extracted factor product
times the actual multiplier differs from the complete formal term by an
error beyond the requested budget. All finite coefficient losses are paid
on their original compact ordinary domains. -/
theorem terminalPositiveSubstitution_error_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (M : ℝ) (hmargin : t.budget + 1 ≤ M)
    (hpos : 0 < M - τ.rate t.band - min 0 (TaylorSeries.minExponent
      (BandExpansion.factorProduct (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ))) :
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
  let L := min 0 (TaylorSeries.minExponent (BandExpansion.factorProduct kids τ))
  let e := τ.rate t.band
  let Mp := M - e - L
  have hMp : 0 < Mp := hpos
  let delta := min (1 / 8 : ℝ) (Mp / 2)
  have hdelta : 0 < delta := lt_min (by norm_num) (by positivity)
  have hdeltaM : delta < Mp := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let P := BandExpansion.factorTermSeries kids t.band.isLt τ
  have hP := BandExpansion.factorTermSeries_factorsWithin_deep kids _ t.band.isLt τ hτ
  obtain ⟨Hf, Df, hDf, hHf, hfinite⟩ := terminalDeepSeries_bound_uniform C γ scaleCoeff scaleRep h_src A E B
    t ht hm P hP (e + L) (1 / 8 : ℝ) (BandExpansion.factorTermSeries_lowerBound kids t.band.isLt τ) (by norm_num)
  obtain ⟨Hp, _, D1, D2, _, hD1, hD2, hHp, hpositive⟩ := terminalPositiveExpansion_error_uniform
    C γ scaleCoeff scaleRep h_src A E B t ht hm τ Mp delta hMp hdelta hdeltaM
  let r := R.derivatives.sup List.length
  let D := (2 : ℝ) ^ r * Df * (D1 + D2)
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
    have hFormal := (terminalBackgroundSeries_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm
      (BandExpansion.positiveExpansion F kids Mp τ)
      (BandExpansion.positiveExpansion_factorsWithin_terminal F kids hm Mp τ) S.room).mono hsub
    have hfj := hfinite idx word (h_src.2.2.1 hw) z hz hb.2 hrf S.room hS ((S.mem_domain _).mp hxS).1
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    let T := max 0 t.budget + displayedTransitionDepth C γ t
    have hpj : SubJetBound (fun x => terminalRoomMultiplier C hm τ S.room x -
        V (BandExpansion.positiveExpansion F kids Mp τ) x) ((A.test idx).input z) word
        (D1 * Real.exp (-T * u) + D2 * Real.exp (-(Mp - delta) * u)) :=
      (hpositive idx word hw z hz hb hrp S hS hxS).2
    have hh := subJetBound_mul hU hF (hActual.sub hFormal) hxU hfj hpj
    have heq : (fun x => V P x * terminalRoomMultiplier C hm τ S.room x -
        V (BandExpansion.fullTermSeries F kids t.band.isLt M τ) x) =
        fun x => V P x * (terminalRoomMultiplier C hm τ S.room x -
          V (BandExpansion.positiveExpansion F kids Mp τ) x) := by
      funext x
      dsimp only [V, P]
      rw [BandExpansion.fullTermSeries_value]
      ring
    rw [heq]
    refine hh.mono ?_
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
    have hdepth : t.budget + 2 ≤ T + e + L :=
      deepFactorProduct_minimum_depth_ge C γ scaleCoeff scaleRep h_src A E B t ht τ hτ
    have hdelta8 : delta ≤ 1 / 8 := min_le_left _ _
    have hcut : Mp + e + L = M := by dsimp [Mp]; ring
    have hE1 : Real.exp (-(e + L - (1 / 8 : ℝ)) * u) * Real.exp (-T * u) =
        Real.exp (-(T + e + L - (1 / 8 : ℝ)) * u) := by rw [← Real.exp_add]; congr 1; ring
    have hE2 : Real.exp (-(e + L - (1 / 8 : ℝ)) * u) * Real.exp (-(Mp - delta) * u) =
        Real.exp (-(Mp + e + L - (1 / 8 : ℝ) - delta) * u) := by rw [← Real.exp_add]; congr 1; ring
    have hdecay1 : Real.exp (-(T + e + L - (1 / 8 : ℝ)) * u) ≤
        Real.exp (-(t.budget + (1 / 2 : ℝ)) * u) := by
      apply Real.exp_le_exp.mpr
      have hrate : t.budget + (1 / 2 : ℝ) ≤ T + e + L - (1 / 8 : ℝ) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hrate hu]
    have hdecay2 : Real.exp (-(Mp + e + L - (1 / 8 : ℝ) - delta) * u) ≤
        Real.exp (-(t.budget + (1 / 2 : ℝ)) * u) := by
      apply Real.exp_le_exp.mpr
      have hrate : t.budget + (1 / 2 : ℝ) ≤ Mp + e + L - (1 / 8 : ℝ) - delta := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hrate hu]
    calc
      _ = ((2 : ℝ) ^ word.length * Df) *
          (D1 * (Real.exp (-(e + L - (1 / 8 : ℝ)) * u) * Real.exp (-T * u)) +
            D2 * (Real.exp (-(e + L - (1 / 8 : ℝ)) * u) * Real.exp (-(Mp - delta) * u))) := by ring
      _ = ((2 : ℝ) ^ word.length * Df) *
          (D1 * Real.exp (-(T + e + L - (1 / 8 : ℝ)) * u) +
            D2 * Real.exp (-(Mp + e + L - (1 / 8 : ℝ) - delta) * u)) := by rw [hE1, hE2]
      _ ≤ ((2 : ℝ) ^ word.length * Df) * ((D1 + D2) * Real.exp (-(t.budget + (1 / 2 : ℝ)) * u)) := by
        rw [add_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hdecay1 hD1) (mul_le_mul_of_nonneg_left hdecay2 hD2)) (by positivity)
      _ ≤ D * Real.exp (-(t.budget + (1 / 2 : ℝ)) * u) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)) hDf)
          (add_nonneg hD1 hD2)) (Real.exp_nonneg _)

end Hilbert16.ExponentialMonomial
