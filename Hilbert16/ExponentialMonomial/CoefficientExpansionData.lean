import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.Blueprint.PacketData
import Hilbert16.ExponentialMonomial.Pending.BackgroundPositiveRoomJet
import Hilbert16.ExponentialMonomial.Pending.RestrictedTaylorValues
/-! # Fixed factors in finite expansions of the actual scale coefficients -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Every atlas factor in a finite series belongs to one fixed set.
Source: 04-calculus.tex:291–313,315–346. -/
def TaylorSeries.FactorsWithin {m d : ℕ} (D : Finset (Fin m × Space d))
    (x : TaylorSeries m d) : Prop :=
  ∀ p ∈ x, ∀ f ∈ p.2.factors, f ∈ D

end Hilbert16.ExponentialMonomial
