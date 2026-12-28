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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundExponential
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundTaylor
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalIncrementSmooth
import Hilbert16.ExponentialMonomial.Pending.TaylorExponentialPolynomialValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueSmul
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorPolynomialSeries
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Complete finite polynomial approximations at terminal transitions -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Actual terminal background exponentials have complete finite child
polynomial approximations, retaining separate deep and analytic error rates. -/
theorem terminalBackgroundExponential_deepPolynomial_uniformOrder
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (l : Fin m) (c : ℂ) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (H : RateThreshold m) (D1 : ℝ), 0 ≤ D1 ∧
      CommonFar A H ∧
      ∀ (M : ℝ) (N0 : ℕ), ∃ (N : ℕ) (D2 : ℝ), N0 ≤ N ∧
        R.derivatives.sup List.length ≤ N ∧ 1 ≤ D2 ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)),
          S.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ S.domain →
        let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
        SubJetBound (fun x => Complex.exp (c *
          ((C.background t.sign t.band l).value (S.room.background l) x -
            (terminalChildValuation C t.sign hm x).background l)) -
          TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
            (TaylorSeries.exponentialPolynomial N
              (TaylorSeries.smul c (BandExpansion.backgroundIncrement kids l))))
          ((A.test idx).input z) word
          (D1 * Real.exp (-(max 0 t.budget + displayedTransitionDepth C γ t) * u) +
            D2 * Real.exp (-M * u)) := by
  intro kids
  obtain ⟨Hr, D1, hD1, hHr, hreplace⟩ := terminalBackgroundExponential_deep_replacement_uniform
    C γ scaleCoeff scaleRep h_src A E B t ht hm l c
  obtain ⟨Ht, hHt, hTaylor⟩ := terminalBackgroundIncrement_taylor_uniformOrder
    C γ scaleCoeff scaleRep h_src A E B t ht hm l c
  let H : RateThreshold m := ⟨Hr.comparisons ++ Ht.comparisons⟩
  refine ⟨H, D1, hD1, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHr e he
    · exact hHt e he
  · intro M N0
    obtain ⟨N, D2, hN0, hrN, hD2, htaylor⟩ := hTaylor M N0
    refine ⟨N, D2, hN0, hrN, hD2, ?_⟩
    intro idx word hw z hz hb hr S hS hxS u
    have hrr : Hr.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrt : Ht.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have he := hreplace idx word hw z hz hb hrr S hS hxS
    have hp := (htaylor idx word hw z hz hb hrt S hS hxS).1
    let f := fun x => c * ((C.background t.sign t.band l).value (S.room.background l) x -
      (terminalChildValuation C t.sign hm x).background l)
    let g := fun x => c * TaylorSeries.value (terminalChildValuation C t.sign hm x)
      (S.room.scaleValue t.band x) (BandExpansion.backgroundIncrement kids l)
    let U := S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
    have hU : IsOpen U := S.domain_open.inter
      (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
    have hxU : (A.test idx).input z ∈ U :=
      ⟨hxS, ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1⟩
    obtain ⟨hg0, hf0⟩ := terminalBackgroundIncrement_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm l S
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U := contDiffOn_const.mul hf0
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) g U := contDiffOn_const.mul hg0
    have hsum := subJetBound_add hU (hf.cexp.sub hg.cexp)
      (hg.cexp.sub (exponentialTaylor_smooth hg N)) hxU he hp
    have heq : (fun x => Complex.exp (f x) - Complex.exp (g x) +
        (Complex.exp (g x) - exponentialTaylor N (g x))) =
        fun x => Complex.exp (f x) - exponentialTaylor N (g x) := by funext x; ring
    rw [heq] at hsum
    simpa only [TaylorSeries.exponentialPolynomial_value, TaylorSeries.value_smul] using hsum

end Hilbert16.ExponentialMonomial
