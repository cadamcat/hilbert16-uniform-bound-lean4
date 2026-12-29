import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.ListedOnAppend
import Hilbert16.CleanRoom.DerivativeRule
/-! # The operations of the calculation with the record

The record of the calculation is a selection of members of one list with the law of a list and the joint law
(`JointGrowth.Recorded`). The law of a list gives the joint law; here that step is the hypothesis `ListedJoint`. With it
the polynomial and the monomial of the members of a recorded list are recorded with the old members recut to the room of
the output (`Calculation.polynomial_recorded`, `Calculation.monomial_recorded`), by the rules of the law of a list
(`ListedLaw.polynomial`, `ListedLaw.monomial`) and the recut of the appended list
(`JointGrowth.listedBy_of_append_selected`). So is the derivative of a recorded operand in a real slot, given the open
leaves of the rule of the law of a list for a derivative (`Calculation.derivative_recorded`, `ListedLaw.derivative`).
No law of the operations on joint laws is read.
Source: `04-calculus.tex:95–109,185–241,245–432,561–586,623–652`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination Hilbert16.EliminationCharts
open Hilbert16.FramePolynomial Hilbert16.PacketCalculus

namespace Calculation

variable {Tag : Type} {m n k s u : ℕ} {F : FlagSignature m k} {b : Space n}

variable {X : Fin (u + 1) → PacketCore Tag F n b} {A : PacketRegimeWitness (X 0)}

private theorem derivative_of_member {K : PacketCore Tag F n b} {L : PacketCore Tag F n b} (same : K = L)
    (datum : ComplexDatumLaw K) (law : ComplexDatumLaw L) (j : Fin (n + k)) :
    (derivativeConstruction K datum (j, false)).core = derivative L law j := by
  subst same
  exact (derivative_captured K datum (j, false)).2.symm

end Calculation

end Hilbert16.CleanRoom
