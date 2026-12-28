import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveTerminalShift
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStarts
import Hilbert16.CleanRoom.Calculus.TerminalTrackedRead
import Hilbert16.Separation.SuccessorFamilies
/-! # The angular leaf read from the prescribed terminal comparison -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {D : PacketData C} {ell : Space m}

/-- On the terminal family's tail, the comparison window and raw
coverage give each leaf reading at its original marked point. -/
theorem TerminalReadsOn.leafAt {S : ControlledHistoryFamily D R} {L : ℝ} (sign : Bool) (j : Fin m)
    (z : ℕ → ℂ) (low : Fin m → ℝ)
    (reads : TerminalReadsOn S ell (fun q => (z q).re) (fun l => low l / 2) L) :
    ∃ (N : ℕ) (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) ell
        (ell (packetLastBand C)) (packetLastBand_last C)),
      (∀ l : Fin m, (l = j ∨ l.val + 1 = j.val) → 2 * T.epsilon l ≤ low l) ∧ T.backstep ≤ L ∧
      ∀ q, T.anchor q = (z (q + N)).re ∧
        LeafAt (T.isolated q) (S.family.test (q + N)) (S.evaluation (q + N)).lift sign j (z (q + N)) := by
  obtain ⟨N₀, T₀, hanc, hpath, hlift, hwin, hrooms, heps, hback, hlabels⟩ := reads
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ControlledTerminalFamily.eventually_error T₀)
  refine ⟨N₁ + N₀, ControlledTerminalFamily.shift T₀ N₁, fun l _ => ?_, hback, fun q => ?_⟩
  · have h := heps l
    show 2 * T₀.epsilon l ≤ low l
    linarith
  have e : q + (N₁ + N₀) = q + N₁ + N₀ := (add_assoc q N₁ N₀).symm
  rw [e]
  show T₀.anchor (q + N₁) = (z (q + N₁ + N₀)).re ∧
    LeafAt (T₀.isolated (q + N₁)) (S.family.test (q + N₁ + N₀)) (S.evaluation (q + N₁ + N₀)).lift sign j
      (z (q + N₁ + N₀))
  have herr := hN₁ (q + N₁) (Nat.le_add_left _ _)
  have hA : T₀.anchor (q + N₁) = (z (q + N₁ + N₀)).re := hanc (q + N₁)
  have hstarts := ControlledTerminalFamily.starts_at_anchor T₀ (q + N₁)
  have hleft : (T₀.isolated (q + N₁)).left < T₀.anchor (q + N₁) := by
    linarith [T₀.left_after (q + N₁), T₀.window_room (q + N₁)]
  refine ⟨hA, hpath (q + N₁), hlift (q + N₁), hwin (q + N₁) sign, ⟨fun l _ h hx => ?_, ?_, ?_⟩, ?_,
    fun l _ below => ?_⟩
  · exact hrooms (q + N₁) sign l hx
  · rw [← hA]
    exact hstarts.2
  · rw [← hA]
    exact hstarts.1
  · rw [← hA]
    exact herr
  · have hwinz : (T₀.isolated (q + N₁)).next.test.InWindow (T₀.isolated (q + N₁)).next.coupled.bounds.threshold
        (z (q + N₁ + N₀)).re := by
      have h := hwin (q + N₁) true _ ((T₀.isolated (q + N₁)).ray_covered true (T₀.anchor (q + N₁)) hleft)
      rw [Complex.ofReal_re, hA] at h
      exact h
    exact terminal_raw_of_cover (T₀.isolated (q + N₁)) hwinz
      (hlabels (q + N₁) sign l (Fin.le_def.mpr (by have := l.isLt; show l.val ≤ m - 1; omega))) below

#print axioms TerminalReadsOn.leafAt

end Hilbert16.CleanRoom
