import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.FringeInner
/-! # The deleted children on the inner vertical part of the fringe

The zero-subtree decay of the deleted children of a zero-prefix transition is asked only on the inner vertical part of
the fringe of a family: where the band phase has cosine at most `θ` over the rate (at least as vertical as a good
contour of angle `θ`), and where the barrier of the band at a side weight `A₁` and the side power `2` is at least `-1`
(below a side of those parameters, up to the error). The source bounds the deleted coefficient "on a sufficiently
vertical collar and the corresponding fringe" and chooses the contour and the final side after that
(`04-calculus.tex:505–509,526–532,578–580`; `03-separation.tex:50–56`).

The constants of one family follow from a form along sequences by contradiction: if along every sequence of members and
points of the fringe past the level `q` at the angle `1 / (q + 1)` and the weight `q + 1`, a subsequence of the deleted
children decays as `K exp (-c V_j)` with some `c > 0`, then one level `q` serves the family with the constant `q + 1`
and the rate `1 / (q + 1)`: otherwise the points where it fails give a sequence along which the values exceed
`(q + 1) exp (-V_j / (q + 1))`, which is above `K exp (-c V_j)` once `q + 1 ≥ K` and `1 / (q + 1) ≤ c`, the join
cost being nonnegative on the rooms. Values only (the empty word); the derivatives come after.
Source: `03-separation.tex:50–56,1335–1354`; `04-calculus.tex:505–532,541–557`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type}

/-- The join cost is nonnegative at the points of a room. -/
theorem joinCost_nonneg_of_mem_room (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) : 0 ≤ T.path.joinCost j z.re := by
  have hrate : 0 < T.path.rate j z.re := T.geometry.rates_positive sign j z.re hz.1
  unfold FreePath.joinCost FreePath.scale
  exact div_nonneg (Real.exp_pos _).le hrate.le

end Hilbert16.CleanRoom.Cleanup
