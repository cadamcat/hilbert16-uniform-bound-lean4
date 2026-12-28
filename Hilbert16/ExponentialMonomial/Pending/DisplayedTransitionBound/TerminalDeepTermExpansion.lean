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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalActualFactorError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalDeepSeriesRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFiniteSubstitution
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalMultiplier
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Complete terminal term estimates at deep finite expansions -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Each actual terminal term agrees with its original deep finite band
expansion up to a differentiated error beyond the requested budget.
The adjusted cutoff may have either sign. -/
theorem terminalTermDeepExpansion_error_uniform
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
        SubJetBound (fun x => τ.value (S.valuation x) -
          TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
            (BandExpansion.expandTerm F kids t.band.isLt M τ)) ((A.test idx).input z) word
          (D * Real.exp (-(t.budget + (1 / 2 : ℝ)) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  obtain ⟨Hf, Df, hDf, hHf, hfactor⟩ := terminalTermFactorTruncation_error_uniform
    C γ scaleCoeff scaleRep h_src A E B t ht hm τ hτ
  obtain ⟨Hs, Ds, hDs, hHs, hsubst⟩ := terminalFiniteSubstitution_error_uniform
    C γ scaleCoeff scaleRep h_src A E B t ht hm τ hτ M hmargin
  let Full := BandExpansion.fullTermSeries F kids t.band.isLt M τ
  have hFull := BandExpansion.fullTermSeries_factorsWithin_terminal F kids _ t.band.isLt hm M τ hτ
  obtain ⟨Ho, Do, hDo, hHo, houter⟩ := terminalDeepSeries_cutoff_uniform
    C γ scaleCoeff scaleRep h_src A E B t ht hm Full hFull M (1 / 4 : ℝ) (by norm_num)
  let H : RateThreshold m := ⟨Hf.comparisons ++ (Hs.comparisons ++ Ho.comparisons)⟩
  refine ⟨H, Df + Ds + Do, by linarith, ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hHf v hv
    · rcases List.mem_append.mp hv with hv | hv
      · exact hHs v hv
      · exact hHo v hv
  · intro idx word hw z hz hb hr S hS hxS
    have hrf : Hf.Ready (A.test idx).path z.re := fun v hv => hr v (List.mem_append_left _ hv)
    have hrs : Hs.Ready (A.test idx).path z.re := fun v hv =>
      hr v (List.mem_append_right _ (List.mem_append_left _ hv))
    have hro : Ho.Ready (A.test idx).path z.re := fun v hv =>
      hr v (List.mem_append_right _ (List.mem_append_right _ hv))
    let U := S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
    have hU : IsOpen U := S.domain_open.inter
      (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
    have hxU : (A.test idx).input z ∈ U :=
      ⟨hxS, ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1⟩
    have hsub : U ⊆ S.room.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger) :=
      fun x hx => ⟨((S.mem_domain x).mp hx.1).1, hx.2⟩
    let V := fun T x => TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x) T
    let P := BandExpansion.factorTermSeries kids t.band.isLt τ
    let mid := fun x => V P x * terminalRoomMultiplier C hm τ S.room x
    have hP := BandExpansion.factorTermSeries_factorsWithin_deep kids _ t.band.isLt τ hτ
    have hActual : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => τ.value (S.valuation x)) U :=
      (TaylorRoom.term_value_smooth S τ (fun f hf => mem_termFactors hτ hf)).mono inter_subset_left
    have hMid : ContDiffOn ℝ (⊤ : ℕ∞) mid U :=
      ((terminalDeepSeries_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm P hP S.room).mono hsub).mul
        (terminalRoomMultiplier_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm τ S)
    have hFullSmooth := (terminalDeepSeries_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm Full hFull S.room).mono hsub
    have hTruncP := (TaylorSeries.factorsWithin_basic _).2.2.2.2.1 M Full hFull
    have hTrunc := (terminalDeepSeries_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm
      (TaylorSeries.truncate M Full) hTruncP S.room).mono hsub
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
    have hfj : SubJetBound (fun x => τ.value (S.valuation x) - mid x) ((A.test idx).input z) word
        (Df * Real.exp (-(t.budget + 1) * u)) := by
      simpa only [mid, V, P, BandExpansion.factorTermSeries_value, terminalRoomMultiplier] using
        hfactor idx word hw z hz hb hrf S hS hxS
    have hfj' : SubJetBound (fun x => τ.value (S.valuation x) - mid x) ((A.test idx).input z) word
        (Df * Real.exp (-(t.budget + (1 / 2 : ℝ)) * u)) := hfj.mono (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) hDf)
    have hsj := hsubst idx word hw z hz hb hrs S hS hxS
    have hoj := houter idx word (h_src.2.2.1 hw) z hz hb.2 hro S.room hS ((S.mem_domain _).mp hxS).1
    have hrate : t.budget + (1 / 2 : ℝ) ≤ M - (1 / 4 : ℝ) := by linarith
    have hoj' : SubJetBound (fun x => V Full x - V (TaylorSeries.truncate M Full) x)
        ((A.test idx).input z) word (Do * Real.exp (-(t.budget + (1 / 2 : ℝ)) * u)) :=
      hoj.mono (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hrate hu])) hDo)
    have hsum1 := subJetBound_add hU (hActual.sub hMid) (hMid.sub hFullSmooth) hxU hfj' hsj
    have heq1 : (fun x => τ.value (S.valuation x) - mid x + (mid x - V Full x)) =
        fun x => τ.value (S.valuation x) - V Full x := by funext x; ring
    rw [heq1] at hsum1
    have hsum2 := subJetBound_add hU (hActual.sub hFullSmooth) (hFullSmooth.sub hTrunc) hxU hsum1 hoj'
    have heq2 : (fun x => τ.value (S.valuation x) - V Full x + (V Full x - V (TaylorSeries.truncate M Full) x)) =
        fun x => τ.value (S.valuation x) - TaylorSeries.value (terminalChildValuation C t.sign hm x)
          (S.room.scaleValue t.band x) (BandExpansion.expandTerm F kids t.band.isLt M τ) := by
      funext x
      rw [BandExpansion.expandTerm_eq_truncate_fullTermSeries]
      dsimp only [V, Full]
      ring
    rw [heq2] at hsum2
    exact hsum2.mono (le_of_eq (by ring))

end Hilbert16.ExponentialMonomial
