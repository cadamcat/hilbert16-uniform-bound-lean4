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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepBackgroundIncrementUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundFactor
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalExponentialJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalIncrementSmooth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TwoRateProduct
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual terminal background products and their original finite expansion -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The complete background fold approximates the actual product of
background increment exponentials. Both the full deep-transition rate and
the chosen finite-cutoff rate survive all truncated multiplications. -/
theorem terminalBackgroundProduct_error_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) (M eta : ℝ) (hM : 0 < M)
    (heta : 0 < eta) (hetaM : eta < M) (ls : List (Fin m)) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    let P := ls.foldr (fun l acc => TaylorSeries.mulTrunc M (BandExpansion.backgroundFactor kids M τ l) acc)
      TaylorSeries.one
    ∃ (H : RateThreshold m) (D D1 D2 : ℝ), 0 ≤ D ∧ 0 ≤ D1 ∧ 0 ≤ D2 ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)),
          S.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ S.domain →
        let f := fun x => (ls.map fun l => Complex.exp ((τ.background l : ℂ) *
          ((C.background t.sign t.band l).value (S.room.background l) x -
            (terminalChildValuation C t.sign hm x).background l))).prod
        let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
        SubJetBound f ((A.test idx).input z) word D ∧
        SubJetBound (fun x => f x - TaylorSeries.value (terminalChildValuation C t.sign hm x)
          (S.room.scaleValue t.band x) P) ((A.test idx).input z) word
          (D1 * Real.exp (-(max 0 t.budget + displayedTransitionDepth C γ t) * u) +
            D2 * Real.exp (-(M - eta) * u)) := by
  induction ls with
  | nil =>
    refine ⟨⟨[]⟩, 1, 0, 0, by norm_num, le_rfl, le_rfl, ?_, ?_⟩
    · intro e he; simp at he
    · intro idx word _ z _ _ _ S _ _
      constructor
      · simpa using subJetBound_const (1 : ℂ) ((A.test idx).input z) word
      · simpa [TaylorSeries.value_one] using subJetBound_const (0 : ℂ) ((A.test idx).input z) word
  | cons l ls ih =>
    obtain ⟨Ht, Dt, A1, A2, hDt, hA1, hA2, hHt, htail⟩ := ih
    obtain ⟨Hf, B1, B2, hB1, hB2, hHf, hfactor⟩ :=
      terminalBackgroundFactor_error_uniform C γ scaleCoeff scaleRep h_src A E B t ht hm τ l M eta hM heta
    obtain ⟨Hj, Dj, hDj, hHj, hjet⟩ :=
      terminalBackgroundExponential_jets_uniform C γ scaleCoeff scaleRep h_src A E B t ht hm l (τ.background l : ℂ)
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    let head := BandExpansion.backgroundFactor kids M τ l
    let tail := ls.foldr (fun q acc => TaylorSeries.mulTrunc M (BandExpansion.backgroundFactor kids M τ q) acc)
      TaylorSeries.one
    have hhead := BandExpansion.backgroundFactor_factorsWithin kids M τ l
    have htailP := BandExpansion.backgroundProduct_factorsWithin kids M τ ls
    have hmulP := (TaylorSeries.factorsWithin_basic (backgroundChildFactorSet kids)).2.2.2.1
      head tail hhead htailP
    obtain ⟨Hc, Dc, hDc, hHc, hcut⟩ := terminalBackgroundSeries_cutoff_uniform C γ scaleCoeff scaleRep
      h_src A E B t ht hm (TaylorSeries.mul head tail) hmulP M eta heta
    let H : RateThreshold m := ⟨Ht.comparisons ++ (Hf.comparisons ++ (Hj.comparisons ++ Hc.comparisons))⟩
    let r := R.derivatives.sup List.length
    let Da := Dj + B1 + B2
    have hDa : 0 ≤ Da := by dsimp [Da]; linarith
    let D := (2 : ℝ) ^ r * Dj * Dt
    let D1 := (2 : ℝ) ^ r * (B1 * Dt + Da * A1)
    let D2 := (2 : ℝ) ^ r * (B2 * Dt + Da * A2) + Dc
    refine ⟨H, D, D1, D2, by dsimp [D]; positivity,
      by dsimp [D1]; positivity, by dsimp [D2]; positivity, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hHt e he
      · rcases List.mem_append.mp he with he | he
        · exact hHf e he
        · rcases List.mem_append.mp he with he | he
          · exact hHj e he
          · exact hHc e he
    · intro idx word hw z hz hb hr S hS hxS
      have hrt : Ht.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
      have hrf : Hf.Ready (A.test idx).path z.re := fun e he =>
        hr e (List.mem_append_right _ (List.mem_append_left _ he))
      have hrj : Hj.Ready (A.test idx).path z.re := fun e he =>
        hr e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))
      have hrc : Hc.Ready (A.test idx).path z.re := fun e he =>
        hr e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
      let U := S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
      have hU : IsOpen U := S.domain_open.inter
        (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
      have hxU : (A.test idx).input z ∈ U :=
        ⟨hxS, ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1⟩
      let F0 := fun q x => Complex.exp ((τ.background q : ℂ) *
        ((C.background t.sign t.band q).value (S.room.background q) x -
          (terminalChildValuation C t.sign hm x).background q))
      let f := F0 l
      let g := fun x => (ls.map fun q => F0 q x).prod
      let V := fun P x => TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x) P
      have hF0 : ∀ q, ContDiffOn ℝ (⊤ : ℕ∞) (F0 q) U := fun q =>
        (contDiffOn_const.mul (terminalBackgroundIncrement_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm q S).2).cexp
      have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U := hF0 l
      have hg : ContDiffOn ℝ (⊤ : ℕ∞) g U := list_prod_contDiffOn_local F0 (fun q _ => hF0 q)
      have hsub : U ⊆ S.room.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger) :=
        fun x hx => ⟨((S.mem_domain x).mp hx.1).1, hx.2⟩
      have ha := (terminalBackgroundSeries_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm head hhead S.room).mono hsub
      have hbb := (terminalBackgroundSeries_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm tail htailP S.room).mono hsub
      obtain ⟨_, hc0, hcj⟩ := hcut idx word (h_src.2.2.1 hw) z hz hb.2 hrc S.room hS ((S.mem_domain _).mp hxS).1
      have hc := hc0.mono hsub
      have hfj := hjet idx word hw z hz hb hrj S hS hxS
      obtain ⟨hgj, hge⟩ := htail idx word hw z hz hb hrt S hS hxS
      have hfe := hfactor idx word hw z hz hb hrf S hS hxS
      let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
      let T := max 0 t.budget + displayedTransitionDepth C γ t
      have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
      have hT : 0 ≤ T := le_trans (by norm_num) (displayedDeepBudget_ge_two C γ t)
      have heT : Real.exp (-T * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have heM : Real.exp (-(M - eta) * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have haj : SubJetBound (V head) ((A.test idx).input z) word Da := by
        apply (subJetBound_approximant hU hf ha hxU hfj hfe).mono
        dsimp [Da]
        nlinarith [mul_le_mul_of_nonneg_left heT hB1, mul_le_mul_of_nonneg_left heM hB2]
      have hpow : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ r :=
        pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)
      constructor
      · have hh := subJetBound_mul hU hf hg hxU hfj hgj
        exact hh.mono (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (zero_le_one.trans hDj)) hDt)
      · have hct : SubJetBound (fun x => V head x * V tail x - V (TaylorSeries.mulTrunc M head tail) x)
            ((A.test idx).input z) word (Dc * Real.exp (-(M - eta) * u)) := by
          simpa only [V, u, TaylorSeries.mulTrunc, TaylorSeries.value_mul] using hcj
        have hh := subJetBound_product_cutoff_twoRates hU hf hg ha hbb hc hxU hgj haj hfe hge hct
        apply hh.mono
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow
            (add_nonneg (mul_nonneg hB1 hDt) (mul_nonneg hDa hA1))) (Real.exp_nonneg _)
        · exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hpow
            (add_nonneg (mul_nonneg hB2 hDt) (mul_nonneg hDa hA2))) le_rfl) (Real.exp_nonneg _)

end Hilbert16.ExponentialMonomial
