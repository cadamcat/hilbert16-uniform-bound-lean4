import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TermFactorization
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalTermOrdinary
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Exact extraction of a terminal Taylor term -/

noncomputable section

open Classical
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- At the final band the extracted owning rate is the only retained rate.
The remaining positive multiplier consists of background increments. -/
theorem taylorRoom_term_terminal_factorization
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m} (hm : j.val + 1 = m)
    {terms : List (TaylorTerm m j.val)} (S : TaylorRoom C sign j terms)
    (τ : TaylorTerm m j.val) (x : ComplexSpace (n + k)) :
    τ.value (S.valuation x) =
      (TaylorSeries.weight (S.room.scaleValue j x) (τ.rate j) *
        (BandExpansion.baseTerm τ).value (terminalChildValuation C sign hm x)) *
        (τ.factors.map fun f => (S.valuation x).factor f).prod *
        Complex.exp (∑ l, (τ.background l : ℂ) *
          ((C.background sign j l).value (S.room.background l) x -
            (terminalChildValuation C sign hm x).background l)) := by
  have hempty : Finset.univ.filter (j < ·) = (∅ : Finset (Fin m)) := by
    apply Finset.filter_eq_empty_iff.mpr
    intro l _ h
    have := l.isLt
    change j.val < l.val at h
    omega
  simpa only [hempty, Finset.sum_empty, sub_zero, TaylorRoom.valuation, CurrentRoom.scaleValue] using
    TaylorTerm.value_band_factorization j τ (S.valuation x) (terminalChildValuation C sign hm x)

end Hilbert16.ExponentialMonomial
