import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorProductError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalSeriesJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalTermOrdinary
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.FormalArray
/-! # Smooth finite terminal series on their paid ordinary room -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A finite terminal series is smooth wherever its original ordinary
coefficients and the current scale representative are defined. -/
theorem terminalSeries_value_smooth
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) {sign : Bool} {j : Fin m} (hm : j.val + 1 = m)
    (s : CurrentRoom C sign j) (Q : PacketRequest m n k b) (P : TaylorSeries m (j.val + 1))
    (hfac : ∀ p ∈ P, ∀ f ∈ p.2.factors, Q.ordinary.larger ⊆
      ((C.backgroundAtlas f.1).coefficient sign (fun i => f.2 (Fin.cast hm.symm i))).domain)
    (hbg : ∀ l : Fin m, Q.ordinary.larger ⊆ ((C.backgroundAtlas l).coefficient sign 0).domain) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x =>
      TaylorSeries.value (terminalChildValuation C sign hm x) (s.scaleValue j x) P)
      (s.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)) := by
  apply list_sum_contDiffOn_local
  intro p hp
  apply ((scaledExponential_smooth s (-(p.1 : ℂ)) j).mono inter_subset_left).mul
  have heq : (fun x : ComplexSpace (n + k) => p.2.value (terminalChildValuation C sign hm x)) =
      fun x => (terminalTermOrdinary C sign hm p.2).value (ordinaryProjection x) :=
    funext fun x => (terminalTermOrdinary_value C sign hm p.2 x).symm
  rw [heq]
  apply (ordinaryCoefficient_pullback_smooth (terminalTermOrdinary C sign hm p.2) Q ?_).mono inter_subset_right
  intro x hx
  exact terminalTermOrdinary_mem_domain C sign hm p.2 x
    (fun f hf => hfac p hp f hf hx) (fun l => hbg l hx)

end Hilbert16.ExponentialMonomial
