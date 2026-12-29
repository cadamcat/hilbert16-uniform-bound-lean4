import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOperands
/-! # The recorded operands of an analytic operation

A cofinal product keeps the coefficient and raw determinations of every operand. Their ordinary
zero representatives and the given holomorphic map supply the compiler data on that product.
Source: `04-calculus.tex:197–241,561–586,623–652`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.PositiveAnalytic
open Hilbert16.AnalyticOperations

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A regular analytic step on recut operands uses the central values, raws and coefficients of the original operands. -/
theorem Calculation.analyticStep_of_recut {C K : PacketCore Tag F n b} {Y : Fin s → PacketCore Tag F n b}
    (compatible : Compatible C Y) {U : Set (Space n)} {W : Set (Space k)} (frame : Inside C U W)
    (members : ∀ i, Inside (Y i) U W) {G : ComplexSpace s → ℂ} {D : Set (ComplexSpace s)}
    (step : analyticStep (recut C U W frame) (fun i => recut (Y i) U W (members i)) G D K) :
    analyticStep C Y G D K := by
  obtain ⟨_, opened, analytic, real, operands, limit, point, central, raw, positive, coefficients⟩ := step
  exact ⟨compatible, opened, analytic, real,
    fun i => ⟨(operands i).1, (operands i).2.trans (members i).2.2.2⟩,
    limit, point, central, raw, positive, coefficients⟩

namespace PacketFormula

variable {d : ℕ} {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

end PacketFormula
end Hilbert16.CleanRoom
