import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundIncrementBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Deep triangular argument errors with a common decay exponent -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual deep background transition and contributing later errors
give the whole triangular argument error, at one chosen decay exponent. -/
theorem deepRateArgument_error_of_later_errors
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (M : ℝ) (l : Fin m) (alpha Ds : ℝ)
    (hdepth : alpha ≤ max 0 t.budget + displayedTransitionDepth C γ t)
    (idx : ι) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (z : ℂ) (hz : z ∈ ((A.test idx).geometry.room t.sign t.band).fringe)
    (hb : (A.test idx).InWindow B.threshold z.re)
    (s : CurrentRoom C t.sign t.band) (hs : s.lift = (E idx).lift t.sign t.band)
    (hxs : (A.test idx).input z ∈ s.domain)
    {terms : List (TaylorTerm m (t.band.val + 1))}
    (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms)
    (hSlift : S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩)
    (hxS : (A.test idx).input z ∈ S.domain)
    (hD : deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
      (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms)
    (hdiff : ∀ q, l < q → F.coefficient l q ≠ 0 → SubJetBound
      (fun x => s.scaleValue q x - S.room.scaleValue q x -
        TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
          (BandExpansion.rateDifference F (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) M q))
      ((A.test idx).input z) word
      (Ds * Real.exp (-alpha * (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re))) :
    let Kd := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    SubJetBound (fun x => s.translationExponent S.room l x -
      TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.rateArgument F Kd M l))
      ((A.test idx).input z) word
      (((∑ q ∈ Finset.univ.filter (l < ·), ‖(F.coefficient l q : ℂ)‖) * Ds + B.constant) *
        Real.exp (-alpha * u)) := by
  intro Kd u
  have hsub : TaylorSeries.FactorsWithin (termFactors terms)
      (atlasChildSeries l 0 ((Kd.kids l 0).filter fun a => 0 < a)) := by
    intro p hp f hf
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    simp only [TaylorTerm.factor, List.mem_singleton] at hf
    subst f
    have hak := (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1
    exact hD (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨l, Finset.mem_univ l, Finset.mem_image.mpr ⟨a, hak, rfl⟩⟩))
  have hi := backgroundIncrement_deep_subJetBound_nonterminal C γ scaleCoeff scaleRep
    h_src A E B t ht hnext idx hz hb s hs hxs S hxS hSlift l hsub hw
  have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
  have hib : SubJetBound (fun x => backgroundRoomIncrement hnext l s S.room x -
      TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.backgroundIncrement Kd l))
      ((A.test idx).input z) word (B.constant * Real.exp (-alpha * u)) := by
    refine hi.mono ?_
    apply mul_le_mul_of_nonneg_left _ B.constant_positive.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hdepth hu]
  have hh := rateArgument_error_subJetBound hnext Kd
    (displayedTerms C γ t.sign t.band t.prefixValues) M l s S hD ⟨hxs, hxS⟩ word
    (B.constant * Real.exp (-alpha * u)) (fun _ => Ds * Real.exp (-alpha * u)) hib hdiff
  exact hh.mono (le_of_eq (by rw [← Finset.sum_mul]; ring))

end Hilbert16.ExponentialMonomial
