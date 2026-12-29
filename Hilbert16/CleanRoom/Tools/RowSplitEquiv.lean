import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.CleanRoom.Tools.ComposedSquare
/-! # The split of the moving coordinates along a bijection of coordinates

A bijection of the independent coordinates of one chart with the coordinates
of another, which carries the free block into the free block, splits the
moving coordinates into those which go to ordinary coordinates and those which
go to free coordinates. With an exogenous block appended on both sides, the
exogenous coordinates go with the ordinary ones: reading and placing keep them,
and the kept block is that of the moving coordinates which go to free ones.
Source: `05-elimination.tex:84–98,495–526,793–816`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

namespace CoordinateSplit

variable {a b n k e : ℕ} (Q : Fin (a + b) ≃ Fin (n + k))

/-- A moving coordinate which goes to an ordinary coordinate. -/
def Row (i : Fin a) : Prop := (Q (Fin.castAdd b i)).val < n

instance (i : Fin a) : Decidable (Row Q i) := Nat.decLt _ _

variable {Q}

variable (Q e)

variable {Q e} {free : ∀ j : Fin b, n ≤ (Q (Fin.natAdd a j)).val}

variable (Q e free)

end CoordinateSplit

end Hilbert16.CleanRoom
