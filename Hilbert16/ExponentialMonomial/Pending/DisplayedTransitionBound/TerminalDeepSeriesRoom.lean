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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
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
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.FormalArray
/-! # Paid terminal values of complete deep finite series -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One compact source enlargement pays every coefficient of a finite
series using the actual deep parent-factor and zero-prefix children. -/
theorem terminalDeepSeries_compact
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
      (deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (displayedTerms C γ t.sign t.band t.prefixValues)) P) :
    ∃ Kc : Set (ComplexSpace n), IsCompact Kc ∧ Q.ordinary.larger ⊆ Kc ∧
      (∀ p ∈ P, ∀ f ∈ p.2.factors, Kc ⊆ ((C.backgroundAtlas f.1).coefficient t.sign
        (fun i => f.2 (Fin.cast hm.symm i))).domain) ∧
      (∀ l : Fin m, Kc ⊆ ((C.backgroundAtlas l).coefficient t.sign 0).domain) := by
  obtain ⟨Kc, hKc, hQK, hparent, hchild, hzero⟩ :=
    displayedTerminalDeepChildren_compact C γ scaleCoeff scaleRep h_src A E B t ht hm
  refine ⟨Kc, hKc, hQK, ?_, hzero⟩
  intro p hp f hf
  rcases Finset.mem_union.mp (hP p hp f hf) with hf | hf
  · obtain ⟨l, _, hf⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    exact hchild l a ha
  · obtain ⟨g, hg, hf⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    exact hparent g hg a ha

/-- All complete deep finite terminal series are smooth on their original
ordinary coefficient room and any current representative. -/
theorem terminalDeepSeries_smooth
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
      (deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (displayedTerms C γ t.sign t.band t.prefixValues)) P)
    (s : CurrentRoom C t.sign t.band) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x)
      (s.scaleValue t.band x) P) (s.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)) := by
  obtain ⟨Kc, _, hQK, hfac, hzero⟩ := terminalDeepSeries_compact C γ scaleCoeff scaleRep h_src A E B t ht hm P hP
  exact terminalSeries_value_smooth C hm s Q P
    (fun p hp f hf x hx => hfac p hp f hf (hQK hx)) (fun l x hx => hzero l (hQK hx))

/-- Any actual exponent lower bound is retained with an arbitrarily small
positive weight loss, including negative and empty supports. -/
theorem terminalDeepSeries_bound_uniform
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
      (deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (displayedTerms C γ t.sign t.band t.prefixValues)) P)
    (L eta : ℝ) (hL : TaylorSeries.LowerBound L P) (heta : 0 < eta) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ Q.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ s.domain →
        SubJetBound (fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x)
          (s.scaleValue t.band x) P) ((A.test idx).input z) word
          (D * Real.exp (-(L - eta) * (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  obtain ⟨Kc, hKc, hQK, hfac, hzero⟩ := terminalDeepSeries_compact C γ scaleCoeff scaleRep h_src A E B t ht hm P hP
  obtain ⟨H, D, hD, hH, htail⟩ := terminalSeries_tail_subJetBound_uniform C A E B t.sign t.band hm
    P L eta heta hKc hQK hfac hzero
  have hfilter : (P.filter fun p => decide (L ≤ p.1)) = P :=
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (hL p hp))
  refine ⟨H, D, hD, hH, ?_⟩
  simpa only [hfilter] using htail

/-- The discarded tail is exactly the difference from the last truncation. -/
theorem TaylorSeries.value_sub_truncate_eq_tail {m d : ℕ} (v : TermValuation m d)
    (Z : ℂ) (M : ℝ) (P : TaylorSeries m d) :
    value v Z P - value v Z (truncate M P) = value v Z (P.filter fun p => decide (M ≤ p.1)) := by
  have hsplit := value_truncate_add v Z M P
  simp only [not_lt] at hsplit
  rw [← hsplit]
  ring

/-- Every final cutoff tail of a paid complete terminal series has the
cutoff rate minus any prescribed positive weight loss. -/
theorem terminalDeepSeries_cutoff_uniform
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
      (deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
        (displayedTerms C γ t.sign t.band t.prefixValues)) P)
    (M eta : ℝ) (heta : 0 < eta) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ Q.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ s.domain →
        SubJetBound (fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x) (s.scaleValue t.band x) P -
          TaylorSeries.value (terminalChildValuation C t.sign hm x) (s.scaleValue t.band x) (TaylorSeries.truncate M P))
          ((A.test idx).input z) word
          (D * Real.exp (-(M - eta) * (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  obtain ⟨Kc, hKc, hQK, hfac, hzero⟩ := terminalDeepSeries_compact C γ scaleCoeff scaleRep h_src A E B t ht hm P hP
  obtain ⟨H, D, hD, hH, htail⟩ := terminalSeries_tail_subJetBound_uniform C A E B t.sign t.band hm
    P M eta heta hKc hQK hfac hzero
  refine ⟨H, D, hD, hH, ?_⟩
  simpa only [TaylorSeries.value_sub_truncate_eq_tail] using htail

end Hilbert16.ExponentialMonomial
