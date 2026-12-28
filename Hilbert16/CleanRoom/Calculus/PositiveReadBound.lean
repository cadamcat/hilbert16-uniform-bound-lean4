import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveFreeLeaf
import Hilbert16.CleanRoom.Calculus.PositiveInsidePremise
import Hilbert16.CleanRoom.Calculus.PositiveInsideTerminal
import Hilbert16.CleanRoom.Calculus.PositiveReadPlace
/-! # Bounds read on a terminal family at placed points

At points placed on the isolated tests of a terminal family at the zero leaf, anchored at the points, with the window
and the raw domain of the band, the terminal values are bounded and equal the zero-prefix raws of the band of the
selected tests. So any sequence eventually within a bounded distance of those raws is eventually bounded. No position
of the points against a member's fringe is used: the placement may come from the member's good contour (inside
points) or from the angles of the terminal tests (points of the fringe of the band before).
Source: `03-separation.tex:1128–1147,1335–1354`; `04-calculus.tex:52–54,561–571`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.FlagContours

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A sequence eventually within a bounded distance of the zero-prefix raws of a band of the selected tests of a
terminal family at the zero leaf, at points placed on its isolated tests and anchored at them, is eventually
bounded. -/
theorem bounded_of_placed {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {last : p.val + 1 = m}
    (T : ControlledTerminalFamily V p (0 : Space m) 0 last) (sign : Bool) (j : Fin m) (hj : j ≤ p) (z : ℕ → ℂ)
    (anchor : ∀ q, (z q).re = T.anchor q) (place : ∀ q, TerminalPlace (T.isolated q) sign j (z q))
    (window : ∀ q, (T.isolated q).next.test.InWindow (T.isolated q).next.coupled.bounds.threshold (z q).re)
    (raw : ∀ q, z q ∈ ((T.isolated q).next.evaluation ()).domain sign ⟨j.castSucc, 0⟩)
    (Y : ℕ → ℂ) (ε : ℕ → ℝ) {B : ℝ} (hεB : ∀ᶠ q in atTop, ε q ≤ B)
    (approx : ∀ q, ‖(((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z q) - Y q‖ ≤ ε q) :
    ∃ M : ℝ, ∀ᶠ q in atTop, ‖Y q‖ ≤ M := by
  have domain : ∀ q, z q ∈ T.domain q := fun q => by
    refine ⟨⟨sign, (place q).1⟩, ?_⟩
    show T.left q < (z q).re
    rw [anchor q]
    linarith [T.window_room q]
  obtain ⟨M, hM⟩ := exists_terminal_value_bound T
  refine ⟨M + B, ?_⟩
  filter_upwards [hM, hεB] with q hq hεq
  have hval := norm_terminal_value_sub_raw_le (T.isolated q) sign j hj (le_refl (0 : ℝ)) (place q).2.1
    (place q).2.2.1 (place q).2.2.2.1 (window q) (raw q)
    (fun h collar => absurd collar ((place q).2.2.2.2 h))
  have hTq := hq (z q) (domain q)
  rw [terminal_value_eq_isolated T q sign (place q).1.1] at hTq
  set X := (((T.isolated q).next.evaluation ()).raw sign ⟨j.castSucc, 0⟩).jet [] (z q)
  have hX : ‖X‖ ≤ M := by
    calc ‖X‖ = ‖(T.isolated q).value sign (z q) - ((T.isolated q).value sign (z q) - X)‖ := by
          rw [sub_sub_cancel]
      _ ≤ ‖(T.isolated q).value sign (z q)‖ + ‖(T.isolated q).value sign (z q) - X‖ := norm_sub_le _ _
      _ ≤ M + 0 := add_le_add hTq hval
      _ = M := add_zero M
  calc ‖Y q‖ = ‖X - (X - Y q)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖X‖ + ‖X - Y q‖ := norm_sub_le _ _
    _ ≤ M + B := add_le_add hX ((approx q).trans hεq)

#print axioms bounded_of_placed

end Hilbert16.CleanRoom
