import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
/-! # Heights of room points ready at growing levels

At the level `q` every band speed is at least `q` and the logarithm of the smallest node, the exponential of the real
part, is at least `q`. So the real parts of room points ready at growing levels tend to infinity, the angular errors of a
controlled family fall below `1 / 100` by its common modulus, and the heights are at most twice the inverse speed:
at most `2 / q`. Source: `02-flags.tex:352–364,581–619`; `04-calculus.tex:50–54`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- At the level `q` every band speed is at least `q`. -/
theorem rateGapLevelThreshold_speed_ge {P : FreePath F} {u q : ℝ} (ready : (rateGapLevelThreshold m q).Ready P u) (j : Fin m) :
    q ≤ P.rate j u := by
  have h := ready (RateExpression.speed j, q)
    (List.mem_map.mpr ⟨_, mem_allRateGapExpressions (Or.inr (Or.inl ⟨j, rfl⟩)), rfl⟩)
  simpa [RateExpression.eval] using h

end Hilbert16.CleanRoom
