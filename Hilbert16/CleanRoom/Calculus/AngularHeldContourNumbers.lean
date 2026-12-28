import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedNumericCharges
/-! # The prescribed angular numbers at a continued join

The angle selected for a new join becomes a fixed number on continuations
of that answer. Later germ demands keep that number while paying their own
orders. Source: 03-separation.tex:91–112,142–147,1211–1224;
04-calculus.tex:34–77,417–429.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- An angle below both the original cap and the narrowing factor is
unchanged when the answer receives additional demands at that join. -/
theorem continued_join_angle {W W' : PacketRequest m n k b}
    (later : LaterRequestExtension W W') {j : Fin m} (selected : j ∈ W.retainedJoins)
    {angle oldAngle : ℝ} (bounded : angle ≤ W.maximumJoinEpsilon j) (narrow : angle ≤ oldAngle / 2) :
    min (min (W'.maximumJoinEpsilon j) (oldAngle / 2)) angle = angle := by
  exact min_eq_right (le_min (bounded.trans (later.2.1 j selected)) narrow)

/-- The retained part of the window geometry is independent of the order
of any extra germ demand. At a new join, the prescribed cap remains the
actual contour if the original answer already paid it. -/
theorem continued_child_angles {R W W' : PacketRequest m n k b}
    (later : LaterRequestExtension W W') (oldAngle cap : Fin m → ℝ)
    (j : Fin m) (selected : j ∈ W.retainedJoins)
    (bounded : cap j ≤ W.maximumJoinEpsilon j) (narrow : cap j ≤ oldAngle j / 2) :
    (if j ∈ R.retainedJoins then oldAngle j
      else min (min (W'.maximumJoinEpsilon j) (oldAngle j / 2)) (cap j)) =
    if j ∈ R.retainedJoins then oldAngle j else cap j := by
  by_cases kept : j ∈ R.retainedJoins
  · simp only [kept, if_true]
  · simp only [kept, if_false, continued_join_angle later selected bounded narrow]

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

#print axioms Hilbert16.CleanRoom.JointGrowth.ReserveDraft.continued_child_angles
