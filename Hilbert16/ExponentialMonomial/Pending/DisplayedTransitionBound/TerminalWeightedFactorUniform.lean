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
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermSourceDepth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductSmooth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBaseTerm
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorProductBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalWeightedBase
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
/-! # The extracted weight preserves a full unit of terminal factor-error margin -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The extracted owning weight and ordinary base term multiply the deep
factor error without exhausting the fixed source depth. -/
theorem terminalWeightedFactorProduct_error_uniform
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
        SubJetBound (fun x =>
          (TaylorSeries.weight (S.room.scaleValue t.band x) (τ.rate t.band) *
            (BandExpansion.baseTerm τ).value (terminalChildValuation C t.sign hm x)) *
          ((τ.factors.map fun f => (S.valuation x).factor f).prod -
            TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
              (BandExpansion.factorProduct kids τ))) ((A.test idx).input z) word
          (D * Real.exp (-(t.budget + 1) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  let eta := 1 / (4 * ((τ.factors.length : ℝ) + 1))
  have hn : 0 ≤ (τ.factors.length : ℝ) := Nat.cast_nonneg _
  have heta : 0 < eta := by dsimp [eta]; positivity
  have hloss : (τ.factors.length : ℝ) * eta ≤ 1 / 4 := by
    dsimp [eta]
    rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 4 * ((τ.factors.length : ℝ) + 1))]
    linarith
  obtain ⟨Hf, Df, hDf, hHf, hseries⟩ := terminalDeepFactorSeries_uniform_bound
    C γ scaleCoeff scaleRep h_src A E B t ht hm τ hτ eta heta
  obtain ⟨Hb, Db, hDb, hHb, houter⟩ := terminalWeightedBase_fringe_subJetBound_uniform
    C γ scaleCoeff scaleRep h_src A E B t ht hm τ (1 / 4 : ℝ) (by norm_num)
  let r := R.derivatives.sup List.length
  let Dprod := (τ.factors.length : ℝ) * ((2 : ℝ) ^ r * (Df + B.constant)) ^ τ.factors.length * B.constant
  have hB : 0 ≤ B.constant := B.constant_positive.le
  have hDprod : 0 ≤ Dprod := by dsimp [Dprod]; positivity
  let D := (2 : ℝ) ^ r * Db * Dprod
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let H : RateThreshold m := ⟨Hf.comparisons ++ Hb.comparisons⟩
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHf e he
    · exact hHb e he
  · intro idx word hw z hz hb hr S hS hxS
    have hrf : Hf.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrb : Hb.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hxroom := ((S.mem_domain _).mp hxS).1
    have hsj := hseries idx word (h_src.2.2.1 hw) z hz hb.2 hrf S.room hS hxroom
    have hoj := houter idx word (h_src.2.2.1 hw) z hz hb.2 hrb S.room hS hxroom
    have hpj := terminalDeepFactorProduct_error C γ scaleCoeff scaleRep h_src A E B
      t ht hm τ hτ idx hz hb S hxS hS hw hDf heta.le hsj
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
    have hh := subJetBound_mul hU (hW.mul (hBase.mono inter_subset_right)) (hCur.sub hFin) hxU hoj hpj
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    let T := max 0 t.budget + displayedTransitionDepth C γ t
    let lower := fun f : Fin m × Space t.band.val => atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2
    let Cprod := (τ.factors.length : ℝ) * ((2 : ℝ) ^ word.length * (Df + B.constant)) ^ τ.factors.length * B.constant
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
    have hdepth := displayedTerm_sourceDepth C γ t τ hτ
    have hTterm : t.budget + 2 ≤ T + termLower C t.sign t.band.val t.band.isLt τ := by
      dsimp [T]
      unfold coreKidShift at hdepth
      linarith [min_le_right (0 : ℝ) (termLower C t.sign t.band.val t.band.isLt τ), le_max_right (0 : ℝ) t.budget]
    have hterm : (τ.factors.map lower).sum + τ.rate t.band = termLower C t.sign t.band.val t.band.isLt τ := rfl
    have heq : Real.exp (-(τ.rate t.band - (1 / 4 : ℝ)) * u) *
        Real.exp (-(T + (τ.factors.map lower).sum - (τ.factors.length : ℝ) * eta) * u) =
        Real.exp (-(T + termLower C t.sign t.band.val t.band.isLt τ -
          (τ.factors.length : ℝ) * eta - (1 / 4 : ℝ)) * u) := by
      rw [← Real.exp_add]
      congr 1
      rw [← hterm]
      ring
    have hexp : Real.exp (-(T + termLower C t.sign t.band.val t.band.isLt τ -
        (τ.factors.length : ℝ) * eta - (1 / 4 : ℝ)) * u) ≤ Real.exp (-(t.budget + 1) * u) := by
      apply Real.exp_le_exp.mpr
      have hrate : t.budget + 1 ≤ T + termLower C t.sign t.band.val t.band.isLt τ -
          (τ.factors.length : ℝ) * eta - (1 / 4 : ℝ) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hrate hu]
    have hpow : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)
    have hCp : Cprod ≤ Dprod := by
      dsimp [Cprod, Dprod]
      gcongr
    refine hh.mono ?_
    change (2 : ℝ) ^ word.length * (Db * Real.exp (-(τ.rate t.band - (1 / 4 : ℝ)) * u)) *
      (Cprod * Real.exp (-(T + (τ.factors.map lower).sum - (τ.factors.length : ℝ) * eta) * u)) ≤ _
    calc
      _ = ((2 : ℝ) ^ word.length * Db * Cprod) *
          (Real.exp (-(τ.rate t.band - (1 / 4 : ℝ)) * u) *
            Real.exp (-(T + (τ.factors.map lower).sum - (τ.factors.length : ℝ) * eta) * u)) := by ring
      _ = ((2 : ℝ) ^ word.length * Db * Cprod) *
          Real.exp (-(T + termLower C t.sign t.band.val t.band.isLt τ -
            (τ.factors.length : ℝ) * eta - (1 / 4 : ℝ)) * u) := by rw [heq]
      _ ≤ D * Real.exp (-(t.budget + 1) * u) := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_right hpow (zero_le_one.trans hDb)) hCp
          (by dsimp [Cprod]; positivity) (by positivity)) hexp (Real.exp_nonneg _) hD

end Hilbert16.ExponentialMonomial
