import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalDeepCompactRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalSeriesSmooth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalTermOrdinary
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
/-! # Terminal base terms have bounded ordinary coefficient jets -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The terminal base term has a constant bound on the paid ordinary room,
uniformly over all requested sublist jets and current representatives. -/
theorem terminalBaseTerm_jets_bounded
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) :
    ∃ D : ℝ, 1 ≤ D ∧
      (ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (BandExpansion.baseTerm τ).value
        (terminalChildValuation C t.sign hm x)) (ordinaryProjection ⁻¹' Q.ordinary.larger)) ∧
      ∀ word ∈ Q.derivatives, ∀ x : ComplexSpace (n + k), ordinaryProjection x ∈ Q.ordinary.larger →
        SubJetBound (fun y => (BandExpansion.baseTerm τ).value (terminalChildValuation C t.sign hm y)) x word D := by
  obtain ⟨Kc, hKc, hQK, _, _, hzero⟩ :=
    displayedTerminalDeepChildren_compact C γ scaleCoeff scaleRep h_src A E B t ht hm
  let P : TaylorSeries m (t.band.val + 1) := [(0, BandExpansion.baseTerm τ)]
  have hfac : ∀ p ∈ P, ∀ f ∈ p.2.factors, Kc ⊆
      ((C.backgroundAtlas f.1).coefficient t.sign (fun i => f.2 (Fin.cast hm.symm i))).domain := by
    intro p hp f hf
    obtain rfl := List.mem_singleton.mp hp
    simp [BandExpansion.baseTerm] at hf
  obtain ⟨D, hD, hbound⟩ := terminalSeries_coefficients_jets_bounded C t.sign hm P
    Q.derivatives Q.derivatives_sublist hKc hfac hzero
  refine ⟨D, hD, ?_, ?_⟩
  · have heq : (fun x => (BandExpansion.baseTerm τ).value (terminalChildValuation C t.sign hm x)) =
        fun x => (terminalTermOrdinary C t.sign hm (BandExpansion.baseTerm τ)).value (ordinaryProjection x) :=
      funext fun x => (terminalTermOrdinary_value C t.sign hm (BandExpansion.baseTerm τ) x).symm
    rw [heq]
    apply ordinaryCoefficient_pullback_smooth _ Q
    intro x hx
    exact terminalTermOrdinary_mem_domain C t.sign hm (BandExpansion.baseTerm τ) x
      (by intro f hf; simp [BandExpansion.baseTerm] at hf) (fun l => hzero l (hQK hx))
  · intro word hw x hx
    exact hbound (0, BandExpansion.baseTerm τ) (by simp [P]) word hw x (hQK hx)

end Hilbert16.ExponentialMonomial
