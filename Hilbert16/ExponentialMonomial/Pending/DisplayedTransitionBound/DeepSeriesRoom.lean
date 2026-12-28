import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedDeepBackgroundChildRequest
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.CombinedChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepExpansionSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Original domains for finite nonterminal deep series -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The common auxiliary room contains the entire allowed deep factor set. -/
theorem deepChildFactorSet_subset_common {d : ℕ} (K : BandChildren m d)
    (parents : List (TaylorTerm m d)) (terms : List (TaylorTerm m (d + 1)))
    (hparent : ∀ f ∈ termFactors parents, ∀ a ∈ K.kids f.1 f.2,
      (f.1, Fin.snoc f.2 a) ∈ termFactors terms)
    (hzero : ∀ l a, a ∈ K.kids l 0 → (l, Fin.snoc (0 : Space d) a) ∈ termFactors terms) :
    deepChildFactorSet K parents ⊆ termFactors terms := by
  intro f hf
  rcases Finset.mem_union.mp hf with hf | hf
  · obtain ⟨l, _, hf⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    exact hzero l a ha
  · obtain ⟨g, hg, hf⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    exact hparent g hg a ha

/-- Every allowed deep factor has its actual requested next-band label;
the proof retains its original atlas and prefix. -/
theorem displayedDeepSeries_factor_requested
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (f : Fin m × Space (t.band.val + 1))
    (hf : f ∈ deepChildFactorSet (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht)
      (displayedTerms C γ t.sign t.band t.prefixValues)) :
    RequestedBackgroundLabel (displayedSourceRequest F C γ scaleCoeff scaleRep R)
      t.sign ⟨t.band.val + 1, hnext⟩ f.2 f.1 := by
  rcases Finset.mem_union.mp hf with hf | hf
  · obtain ⟨l, _, hf⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    have hk : (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids l 0 =
        (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l).truncation.terms := by
      dsimp [deepChildren]
      rw [dite_eq_right (not_not.mpr rfl)]
    rw [hk] at ha
    exact displayedDeepBackgroundChild_requested C γ scaleCoeff scaleRep h_src A E B t ht l hnext ha
  · obtain ⟨g, hg, hf⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
    exact displayedDeepFactorChild_requested C γ scaleCoeff scaleRep h_src A E B t ht hnext g hg ha

/-- All complete finite deep series are smooth in any room containing
their original child factors. No quantitative growth assumption is needed. -/
theorem nonterminalDeepSeries_smooth
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m} (hnext : j.val + 1 < m)
    (K : BandChildren m j.val) (parents : List (TaylorTerm m j.val))
    (P : TaylorSeries m (j.val + 1)) (hP : TaylorSeries.FactorsWithin (deepChildFactorSet K parents) P)
    (s : CurrentRoom C sign j) {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ terms)
    (hD : deepChildFactorSet K parents ⊆ termFactors terms) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue j x) P)
      (s.domain ∩ S.domain) :=
  TaylorRoom.series_value_smooth s S P (fun p hp f hf => hD (hP p hp f hf))

/-- The actual term error against its original deep finite expansion is
smooth on the common parent and child room. -/
theorem nonterminalTermDeepExpansion_error_smooth
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m} (hnext : j.val + 1 < m)
    (K : BandChildren m j.val) (parents : List (TaylorTerm m j.val))
    (S0 : TaylorRoom C sign j parents) {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ terms)
    (hD : deepChildFactorSet K parents ⊆ termFactors terms)
    (τ : TaylorTerm m j.val) (hτ : τ ∈ parents) (M : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => τ.value (S0.valuation x) -
      TaylorSeries.value (S.valuation x) (S0.room.scaleValue j x) (BandExpansion.expandTerm F K j.isLt M τ))
      (S0.domain ∩ S.domain) := by
  have hsub : S0.domain ∩ S.domain ⊆ S0.room.domain ∩ S.domain :=
    fun x hx => ⟨((S0.mem_domain x).mp hx.1).1, hx.2⟩
  exact ((TaylorRoom.term_value_smooth S0 τ (fun f hf => mem_termFactors hτ hf)).mono inter_subset_left).sub
    ((nonterminalDeepSeries_smooth hnext K parents _
      (BandExpansion.expandTerm_factorsWithin F K parents j.isLt M τ hτ) S0.room S hD).mono hsub)

end Hilbert16.ExponentialMonomial
