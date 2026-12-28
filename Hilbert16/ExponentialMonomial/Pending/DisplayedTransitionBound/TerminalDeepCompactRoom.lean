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
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildUses
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalChildJets
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
/-! # A compact ordinary room for every terminal deep transition factor -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original source cut has a compact enlargement inside all actual deep
terminal factor domains and all zero-leaf domains. -/
theorem displayedTerminalDeepChildren_compact
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ Kc : Set (ComplexSpace n), IsCompact Kc ∧ Q.ordinary.larger ⊆ Kc ∧
      (∀ f ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues), ∀ a ∈ kids.kids f.1 f.2,
        Kc ⊆ ((C.backgroundAtlas f.1).coefficient t.sign
          (castLeaf (PacketLabel.child t.band f.2 a) hm)).domain) ∧
      (∀ (l : Fin m) a, a ∈ kids.kids l 0 →
        Kc ⊆ ((C.backgroundAtlas l).coefficient t.sign
          (castLeaf (PacketLabel.child t.band 0 a) hm)).domain) ∧
      (∀ l : Fin m, Kc ⊆ ((C.backgroundAtlas l).coefficient t.sign 0).domain) := by
  intro kids
  obtain ⟨Kc, hKc, hKdom, hsource⟩ :=
    displayedSourceRoom_larger_subset_compact F C γ scaleCoeff scaleRep R
  have hQK : Q.ordinary.larger ⊆ Kc :=
    fun x hx => hsource (h_src.2.2.2.2.2.2.2.2.2.2.2.2.1 hx)
  have hdom : ∀ u ∈ displayedSourceUses F C γ scaleCoeff R, ∀ (l : Fin m),
      u.backgroundNode = some l → ∀ hleaf : u.label.1.val = m,
      Kc ⊆ ((C.backgroundAtlas l).coefficient u.sign (castLeaf u.label hleaf)).domain := by
    intro u hu l hl hleaf x hx
    have hh := displayedTerminalUsesDomain_subset_of_mem F C γ scaleCoeff scaleRep
      (show u ∈ displayedRoomUses F C γ scaleCoeff R from List.mem_append_left _ hu) (hKdom hx).2
    simpa only [displayedTerminalUseDomain, hl, dite_eq_left hleaf] using hh
  refine ⟨Kc, hKc, hQK, ?_, ?_, ?_⟩
  · intro f hf a ha
    exact hdom _ (displayedDeepFactorChild_sourceUse C γ scaleCoeff scaleRep h_src A E B t ht f hf ha)
      f.1 rfl hm
  · intro l a ha
    have hk : kids.kids l 0 =
        (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l).truncation.terms := by
      dsimp [kids, deepChildren]
      rw [dite_eq_right (not_not.mpr rfl)]
    exact hdom _ (displayedDeepBackgroundChild_sourceUse C γ scaleCoeff scaleRep h_src A E B t ht l (hk ▸ ha))
      l rfl hm
  · intro l
    let u : PacketDomainUse m := ⟨t.sign, PacketLabel.leaf m 0, some l, C.firstBand, .band⟩
    have used := displayedFixedTerminalBackground_sourceUse C γ scaleCoeff R t.sign l
    have hh := hdom u used l rfl rfl
    change Kc ⊆ ((C.backgroundAtlas l).coefficient t.sign (castLeaf (PacketLabel.leaf m 0) rfl)).domain at hh
    rwa [castLeaf_leaf] at hh

#print axioms displayedTerminalDeepChildren_compact

end Hilbert16.ExponentialMonomial
