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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalDeepCompactRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalSeriesSmooth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalSeriesTail
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueTruncate
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.FormalArray
/-! # Paid ordinary domains for every finite background product -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Original source domains pay the smooth value of every finite series
whose factors are zero-prefix deep background children. -/
theorem terminalBackgroundSeries_smooth
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (P : TaylorSeries m (t.band.val + 1))
    (hP : TaylorSeries.FactorsWithin
      (backgroundChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)) P)
    (s : CurrentRoom C t.sign t.band) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x =>
      TaylorSeries.value (terminalChildValuation C t.sign hm x) (s.scaleValue t.band x) P)
      (s.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)) := by
  obtain ⟨Kc, _, hQK, _, hchild, hzero⟩ :=
    displayedTerminalDeepChildren_compact C γ scaleCoeff scaleRep h_src A E B t ht hm
  apply terminalSeries_value_smooth C hm s Q P
  · intro p hp f hf
    obtain ⟨l, _, hf⟩ := Finset.mem_biUnion.mp (hP p hp f hf)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    exact fun x hx => hchild l a ha (hQK hx)
  · exact fun l x hx => hzero l (hQK hx)

/-- Every finite series using the actual zero-prefix children has smooth
terminal values and a cutoff error with any prescribed positive weight loss. -/
theorem terminalBackgroundSeries_cutoff_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (P : TaylorSeries m (t.band.val + 1))
    (hP : TaylorSeries.FactorsWithin
      (backgroundChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)) P)
    (M eta : ℝ) (heta : 0 < eta) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ Q.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        let V := fun (T : TaylorSeries m (t.band.val + 1)) x =>
          TaylorSeries.value (terminalChildValuation C t.sign hm x) (s.scaleValue t.band x) T
        let U := s.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
        ContDiffOn ℝ (⊤ : ℕ∞) (V P) U ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (V (TaylorSeries.truncate M P)) U ∧
        SubJetBound (fun x => V P x - V (TaylorSeries.truncate M P) x) ((A.test idx).input z) word
          (D * Real.exp (-(M - eta) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  obtain ⟨Kc, hKc, hQK, _, hchild, hzero⟩ :=
    displayedTerminalDeepChildren_compact C γ scaleCoeff scaleRep h_src A E B t ht hm
  have hfac : ∀ p ∈ P, ∀ f ∈ p.2.factors, Kc ⊆
      ((C.backgroundAtlas f.1).coefficient t.sign (fun i => f.2 (Fin.cast hm.symm i))).domain := by
    intro p hp f hf
    obtain ⟨l, _, hf⟩ := Finset.mem_biUnion.mp (hP p hp f hf)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    exact hchild l a ha
  obtain ⟨H, D, hD, hH, htail⟩ := terminalSeries_tail_subJetBound_uniform C A E B
    t.sign t.band hm P M eta heta hKc hQK hfac hzero
  refine ⟨H, D, hD, hH, ?_⟩
  intro idx word hw z hz hb hr s hs hxs V U
  have hfacQ := fun p hp f hf (x : ComplexSpace n) (hx : x ∈ Q.ordinary.larger) => hfac p hp f hf (hQK hx)
  have hzeroQ := fun l (x : ComplexSpace n) (hx : x ∈ Q.ordinary.larger) => hzero l (hQK hx)
  refine ⟨terminalSeries_value_smooth C hm s Q P hfacQ hzeroQ,
    terminalSeries_value_smooth C hm s Q (TaylorSeries.truncate M P)
      (fun p hp => hfacQ p (List.mem_filter.mp hp).1) hzeroQ, ?_⟩
  have htj := htail idx word hw z hz hb hr s hs hxs
  have hfilt : (P.filter fun p => decide (¬p.1 < M)) =
      P.filter fun p => decide (M ≤ p.1) := by simp only [not_lt]
  have heq : (fun x => V P x - V (TaylorSeries.truncate M P) x) =
      fun x => V (P.filter fun p => decide (M ≤ p.1)) x := by
    funext x
    have hsplit := TaylorSeries.value_truncate_add (terminalChildValuation C t.sign hm x)
      (s.scaleValue t.band x) M P
    rw [hfilt] at hsplit
    change V (TaylorSeries.truncate M P) x + V (P.filter fun p => decide (M ≤ p.1)) x = V P x at hsplit
    rw [← hsplit]
    ring
  rw [heq]
  exact htj

end Hilbert16.ExponentialMonomial
