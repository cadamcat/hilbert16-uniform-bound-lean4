import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.RealSquareAngularRead
/-! # One room of the angular estimates for every order

A request fixes its labels, uses, transitions and budgets before its orders. A derivative of higher order adds words,
not terminal labels, and the budget which gives the gap to the zero prefix does not depend on the order, so the
coefficient domains, and with them one ordinary room, are fixed before the orders. The backstep, the join ceilings and
the side weight add no terminal label either. The angular estimates then hold at a working request whose larger box
contains that room, for every request which keeps the labels and changes only the orders, the derivative words, the
backstep, the join ceilings and the side weight. Source: `03-separation.tex:91–98`; `04-calculus.tex:34–77,223–231,494–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A later request keeps the labels: the labels, retained joins, uses, transitions with their budgets,
normalizations, buffers, the room and its requirements are kept; the orders and the derivative words may grow, and
the backstep, the join ceilings and the side weight may change.
Source: `03-separation.tex:91–98`; `04-calculus.tex:34–50,223–231`. -/
def KeepsLabels (R R' : PacketRequest m n k b) : Prop :=
  R'.labels = R.labels ∧ R'.retainedJoins = R.retainedJoins ∧ R'.domainUses = R.domainUses ∧
    R.derivatives ⊆ R'.derivatives ∧ R'.transitions = R.transitions ∧ R'.normalizations = R.normalizations ∧
    R.jetOrder ≤ R'.jetOrder ∧ R.taylorOrder ≤ R'.taylorOrder ∧
    R'.angularBufferPowers = R.angularBufferPowers ∧ R'.safeIntervalLength = R.safeIntervalLength ∧
    R'.collarWindowConstant = R.collarWindowConstant ∧ R'.ordinary = R.ordinary ∧
    R'.ordinaryDomainRequirements = R.ordinaryDomainRequirements

end Hilbert16.CleanRoom
