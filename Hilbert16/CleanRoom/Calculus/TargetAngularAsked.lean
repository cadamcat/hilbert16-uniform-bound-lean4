import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The angular estimates which a request asks, below one ceiling of its retained angles

At a retained join the working angle equals the asked one, so the retained angles are served only below a positive
ceiling, fixed after the labels, uses, transitions and budgets, the room, and the derivative words and orders, and
before the angles, the side weight and the backstep. At every band the request carries a zero-prefix transition for
the gap of the band, among its items. The angular estimates which a request asks hold for its words, at every band, at
the forward targets a lead beyond the backstep of the working request; for every set of controls of the family the lead and the
constants of the estimates are fixed before the family, and only the thresholds from which they hold are chosen with the
family and the response. The finite request comes first: for every finite set of derivative words an order and one room
are fixed, the order asked by the readers of the orders of their words before the first join; for the words and orders
of each request which keeps its labels, asks only these words and has its orders at least this order, a bound of the
orders of the working requests and then one ceiling are fixed, and every request which agrees with it before the ceiling
and has its retained angles below the ceiling is answered at a working request whose orders are at most the bound and
whose larger box contains the room.
Source: `03-separation.tex:91–98,132–141,263–265`; `04-calculus.tex:34–77,128–134,223–231,494–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}

/-- A request asks a zero-prefix transition with a positive budget at every band, for both signs: the gaps of all bands
are among its items, fixed before its room and the ceiling of its angles.
Source: `03-separation.tex:132–141,263–265`; `04-calculus.tex:494–537,571–573`. -/
def GapTransitionsAtBands (R : PacketRequest m n k b) : Prop :=
  ∀ sign (j : Fin m), ∃ t ∈ R.transitions, t.sign = sign ∧ t.band = j ∧ t.prefixValues = 0 ∧ 0 < t.budget

/-- The gaps at every band give the gaps at the retained joins. -/
theorem GapTransitionsAtBands.joins {R : PacketRequest m n k b} (h : GapTransitionsAtBands R) :
    GapTransitionsAtJoins R :=
  fun sign j _ => h sign j

/-- A request with the transitions of one which asks the gaps at every band asks them as well. -/
theorem GapTransitionsAtBands.of_transitions {R R' : PacketRequest m n k b} (h : GapTransitionsAtBands R)
    (same : R'.transitions = R.transitions) : GapTransitionsAtBands R' := by
  intro sign j
  rw [same]
  exact h sign j

/-- A request which agrees before the ceiling with one which keeps the labels of a request asking the gaps at every
band asks them as well. -/
theorem GapTransitionsAtBands.before {R W R' : PacketRequest m n k b} (h : GapTransitionsAtBands R)
    (keeps : KeepsLabels R W) (words : W.SameBeforeCeiling R') : GapTransitionsAtBands R' :=
  h.of_transitions (words.transitions.trans keeps.2.2.2.2.1)

end Hilbert16.CleanRoom
