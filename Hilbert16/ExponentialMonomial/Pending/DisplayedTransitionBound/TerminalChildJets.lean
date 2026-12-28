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
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildUses
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalCoefficientBounds
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
/-! # Compact ordinary jet bounds for actual terminal deep children -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every request retains the fixed terminal zero use of each background atlas. -/
theorem displayedFixedTerminalBackground_sourceUse (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (sign : Bool) (l : Fin m) :
    PacketDomainUse.mk sign (PacketLabel.leaf m 0) (some l) C.firstBand .band ∈
      displayedSourceUses F C γ scaleCoeff R := by
  apply List.mem_append_right
  apply List.mem_append_right
  unfold terminalBackgroundUses
  refine List.mem_flatMap.mpr ⟨l, List.mem_finRange l, ?_⟩
  exact List.mem_map.mpr ⟨sign, by cases sign <;> simp, rfl⟩

/-- One ordinary jet bound controls every terminal factor child, every terminal
zero-prefix child, and every terminal zero leaf used by the deep transitions. -/
theorem displayedTerminalDeepChildren_jets_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m),
        ∀ word ∈ Q.derivatives, ∀ x : ComplexSpace (n + k),
          ordinaryProjection x ∈ Q.ordinary.larger →
      let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
      (∀ f ∈ termFactors (displayedTerms C γ t.sign t.band t.prefixValues),
        ∀ a ∈ kids.kids f.1 f.2,
          SubJetBound (fun y => (terminalChildValuation C t.sign hm y).factor
            (f.1, Fin.snoc f.2 a)) x word D) ∧
      (∀ (l : Fin m) a, a ∈ kids.kids l 0 →
          SubJetBound (fun y => (terminalChildValuation C t.sign hm y).factor
            (l, Fin.snoc (0 : Space t.band.val) a)) x word D) ∧
      (∀ l : Fin m, SubJetBound
        (fun y => (terminalChildValuation C t.sign hm y).background l) x word D) := by
  obtain ⟨D, hD, hbound⟩ := displayedTerminalBackground_jets_uniform C γ scaleCoeff scaleRep h_src
  refine ⟨D, hD, ?_⟩
  intro t ht hm word hw x hx kids
  have huse : ∀ u ∈ displayedSourceUses F C γ scaleCoeff R,
      u ∈ displayedRoomUses F C γ scaleCoeff R :=
    fun u hu => List.mem_append_left _ hu
  refine ⟨?_, ?_, ?_⟩
  · intro f hf a ha
    have hu := displayedDeepFactorChild_sourceUse C γ scaleCoeff scaleRep h_src A E B t ht f hf ha
    exact hbound _ (huse _ hu) f.1 rfl hm word hw x hx
  · intro l a ha
    have hk : kids.kids l 0 =
        (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l).truncation.terms := by
      dsimp [kids, deepChildren]
      rw [dite_eq_right (not_not.mpr rfl)]
    have hu := displayedDeepBackgroundChild_sourceUse C γ scaleCoeff scaleRep h_src A E B t ht l (hk ▸ ha)
    exact hbound _ (huse _ hu) l rfl hm word hw x hx
  · intro l
    let u : PacketDomainUse m := ⟨t.sign, PacketLabel.leaf m 0, some l, C.firstBand, .band⟩
    have used := displayedFixedTerminalBackground_sourceUse C γ scaleCoeff R t.sign l
    have hh := hbound u (huse u used)
      l rfl rfl word hw x hx
    change SubJetBound (fun y => ((C.backgroundAtlas l).coefficient t.sign
      (castLeaf (PacketLabel.leaf m 0) rfl)).value (ordinaryProjection y)) x word D at hh
    rw [castLeaf_leaf] at hh
    exact hh

#print axioms displayedTerminalDeepChildren_jets_uniform

end Hilbert16.ExponentialMonomial
