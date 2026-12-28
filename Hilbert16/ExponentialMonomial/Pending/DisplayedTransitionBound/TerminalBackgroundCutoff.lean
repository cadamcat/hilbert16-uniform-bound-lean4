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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundPolynomial
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalIncrementSmooth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPolynomialTail
import Hilbert16.ExponentialMonomial.Pending.TaylorExponentialPolynomialRemainder
import Hilbert16.ExponentialMonomial.Pending.TaylorExponentialPolynomialValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueSmul
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorPolynomialSeries
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual terminal background exponentials at their formal cutoff -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original formal exponential truncation approximates the actual
terminal background exponential with its full deep error and any positive
cutoff loss. All constants and thresholds precede the family inputs. -/
theorem terminalBackgroundExponential_expTrunc_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (l : Fin m) (c : ℂ) (M eta : ℝ) (heta : 0 < eta) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    let seed := TaylorSeries.smul c (BandExpansion.backgroundIncrement kids l)
    ∃ (H : RateThreshold m) (D1 D2 : ℝ), 0 ≤ D1 ∧ 0 ≤ D2 ∧
      CommonFar A H ∧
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
            (TaylorSeries.truncate M (TaylorSeries.expTrunc M seed)))
          ((A.test idx).input z) word
          (D1 * Real.exp (-(max 0 t.budget + displayedTransitionDepth C γ t) * u) +
            D2 * Real.exp (-(M - eta) * u)) := by
  intro kids seed
  obtain ⟨Hp, D1, hD1, hHp, hpoly⟩ := terminalBackgroundExponential_deepPolynomial_uniformOrder
    C γ scaleCoeff scaleRep h_src A E B t ht hm l c
  obtain ⟨N, D2, hN, _, hD2, hfull⟩ := hpoly (M - eta) (TaylorSeries.taylorDegree M seed + 1)
  obtain ⟨Ht, D3, hD3, hHt, htail⟩ := terminalBackgroundPolynomial_tail_uniform
    C γ scaleCoeff scaleRep h_src A E B t ht hm l c N M eta heta
  let H : RateThreshold m := ⟨Hp.comparisons ++ Ht.comparisons⟩
  refine ⟨H, D1, D2 + D3, hD1, by linarith, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHp e he
    · exact hHt e he
  · intro idx word hw z hz hb hr S hS hxS u
    have hrp : Hp.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrt : Ht.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hp := hfull idx word hw z hz hb hrp S hS hxS
    obtain ⟨hts, htj⟩ := htail idx word (h_src.2.2.1 hw) z hz hb.2 hrt S.room hS ((S.mem_domain _).mp hxS).1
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
    have hps : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => Complex.exp (f x) - exponentialTaylor N (g x)) U :=
      hf.cexp.sub (exponentialTaylor_smooth hg N)
    have htsU := hts.mono (fun x (hx : x ∈ U) => ⟨((S.mem_domain x).mp hx.1).1, hx.2⟩)
    have hp' : SubJetBound (fun x => Complex.exp (f x) - exponentialTaylor N (g x))
        ((A.test idx).input z) word
        (D1 * Real.exp (-(max 0 t.budget + displayedTransitionDepth C γ t) * u) +
          D2 * Real.exp (-(M - eta) * u)) := by
      simpa only [TaylorSeries.exponentialPolynomial_value, TaylorSeries.value_smul] using hp
    have hsum := subJetBound_add hU hps htsU hxU hp' htj
    have hpos : TaylorSeries.Positive seed :=
      TaylorSeries.positive_smul c (BandExpansion.backgroundIncrement_positive kids l)
    have heq : (fun x => Complex.exp (f x) - exponentialTaylor N (g x) +
        TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
          ((TaylorSeries.exponentialPolynomial N seed).filter fun p => decide (M ≤ p.1))) =
        fun x => Complex.exp (f x) -
          TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
            (TaylorSeries.truncate M (TaylorSeries.expTrunc M seed)) := by
      funext x
      have hrem := TaylorSeries.exponentialPolynomial_remainder
        (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x) M seed hpos N hN
      rw [← hrem]
      have hseed : TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x) seed = g x :=
        TaylorSeries.value_smul _ _ c _
      rw [hseed]
      ring
    rw [heq] at hsum
    exact hsum.mono (le_of_eq (by ring))

end Hilbert16.ExponentialMonomial
