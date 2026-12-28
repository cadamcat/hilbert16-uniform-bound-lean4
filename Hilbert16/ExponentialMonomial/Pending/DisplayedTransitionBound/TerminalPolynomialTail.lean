import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ExponentialPolynomialFactors
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalDeepCompactRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalSeriesSmooth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalSeriesTail
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorPolynomialSeries
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.FormalArray
/-! # The actual omitted terminal exponential polynomial tail -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every discarded monomial of the actual finite terminal exponential
polynomial is bounded at the cutoff minus any chosen positive weight loss. -/
theorem terminalBackgroundPolynomial_tail_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (l : Fin m) (c : ℂ) (N : ℕ) (M eta : ℝ) (heta : 0 < eta) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    let P := TaylorSeries.exponentialPolynomial N (TaylorSeries.smul c (BandExpansion.backgroundIncrement kids l))
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ Q.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        let f := fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x) (s.scaleValue t.band x)
          (P.filter fun p => decide (M ≤ p.1))
        ContDiffOn ℝ (⊤ : ℕ∞) f (s.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)) ∧
        SubJetBound f ((A.test idx).input z) word
          (D * Real.exp (-(M - eta) * (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids P
  obtain ⟨Kc, hKc, hQK, _, hchild, hzero⟩ :=
    displayedTerminalDeepChildren_compact C γ scaleCoeff scaleRep h_src A E B t ht hm
  let D0 : Finset (Fin m × Space (t.band.val + 1)) :=
    (kids.kids l 0).image fun a : ℝ => (l, Fin.snoc (0 : Space t.band.val) a)
  have hseed : TaylorSeries.FactorsWithin D0 (BandExpansion.backgroundIncrement kids l) := by
    intro p hp f hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    have haK := Finset.mem_toList.mp (List.mem_filter.mp ha).1
    simp only [TaylorTerm.factor, List.mem_singleton] at hf
    subst f
    exact Finset.mem_image.mpr ⟨a, haK, rfl⟩
  have hP : TaylorSeries.FactorsWithin D0 P :=
    TaylorSeries.factorsWithin_exponentialPolynomial D0 _
      ((TaylorSeries.factorsWithin_basic D0).2.2.1 c _ hseed) N
  have hfac : ∀ p ∈ P, ∀ f ∈ p.2.factors, Kc ⊆
      ((C.backgroundAtlas f.1).coefficient t.sign (fun i => f.2 (Fin.cast hm.symm i))).domain := by
    intro p hp f hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hP p hp f hf)
    exact hchild l a ha
  obtain ⟨H, D, hD, hH, htail⟩ := terminalSeries_tail_subJetBound_uniform C A E B
    t.sign t.band hm P M eta heta hKc hQK hfac hzero
  refine ⟨H, D, hD, hH, ?_⟩
  intro idx word hw z hz hb hr s hs hxs f
  refine ⟨?_, htail idx word hw z hz hb hr s hs hxs⟩
  exact terminalSeries_value_smooth C hm s Q (P.filter fun p => decide (M ≤ p.1))
    (fun p hp g hg x hx => hfac p (List.mem_filter.mp hp).1 g hg (hQK hx))
    (fun g x hx => hzero g (hQK hx))

end Hilbert16.ExponentialMonomial
