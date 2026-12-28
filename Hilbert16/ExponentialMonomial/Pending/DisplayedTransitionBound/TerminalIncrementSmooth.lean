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
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BackgroundIncrementBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalIncrementDecay
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalSeriesJets
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.FormalArray
/-! # Smooth representatives of terminal background increments -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Both actual and deep terminal increments are smooth on the common
current Taylor room intersected with the paid ordinary coefficient room. -/
theorem terminalBackgroundIncrement_smooth
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m) (l : Fin m)
    (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    let U := S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x)
      (S.room.scaleValue t.band x) (BandExpansion.backgroundIncrement kids l)) U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x =>
      (C.background t.sign t.band l).value (S.room.background l) x -
        (terminalChildValuation C t.sign hm x).background l) U := by
  intro kids U
  constructor
  · have heq : (fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x)
        (S.room.scaleValue t.band x) (BandExpansion.backgroundIncrement kids l)) =
        fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x)
          (S.room.scaleValue t.band x) (atlasChildSeries l 0 ((kids.kids l 0).filter fun a => 0 < a)) := by
      funext x
      exact BandExpansion.backgroundIncrement_value_eq_positive kids l _ _
    rw [heq]
    apply (terminalAtlasChildSeries_smooth C hm S.room Q l 0
      ((kids.kids l 0).filter fun a => 0 < a) ?_).mono
        (fun x hx => ⟨((S.mem_domain x).mp hx.1).1, hx.2⟩)
    intro a ha
    have hk : kids.kids l 0 =
        (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l).truncation.terms := by
      dsimp [kids, deepChildren]
      rw [dite_eq_right (not_not.mpr rfl)]
    exact displayedDeepBackgroundChild_terminal_domain C γ scaleCoeff scaleRep h_src A E B
      t ht hm l (hk ▸ (Finset.mem_filter.mp ha).1)
  · apply (((C.background t.sign t.band l).smooth (S.room.background l)).mono
      (fun x hx => ((S.room.mem_domain x).mp ((S.mem_domain x).mp hx.1).1).2 l)).sub
    exact (ordinaryCoefficient_pullback_smooth ((C.backgroundAtlas l).coefficient t.sign 0) Q
      (displayedZeroLeaf_terminal_domain C γ scaleCoeff scaleRep h_src t ht l t.sign)).mono inter_subset_right

end Hilbert16.ExponentialMonomial
