import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveZeroEarlierRooms
import Hilbert16.CleanRoom.Calculus.PreparedLeafFamilies
import Hilbert16.CleanRoom.Calculus.PreparedTerminalLeafCut
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.TerminalTrackedLeaf
import Hilbert16.CleanRoom.Calculus.TerminalTrackedRead
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.FirstLeafItemRoom
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.SuccessorFamilies
/-! # A terminal leaf at marked columns beyond the working cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

theorem PreparedTerminalSuccessors.placedLeafAtWorkingCut
    (ell : Space m) (zero : ∀ (p : Fin m) (c : ℝ), c < ell p →
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (P : PreparedTerminalSuccessors D) (a : P.Answer), (P.request a).retainedJoins = ∅ →
      (P.request a).ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      ∃ L : ℝ, 0 ≤ L ∧
      ∀ (S : ControlledHistoryFamily D (P.request a)), P.admits a S →
        ClockValuesAtMost S.family.threshold 0 →
      ∀ (sign : Bool) (j : Fin m) (z : ℕ → ℂ) (low : Fin m → ℝ), (∀ l, 0 < low l) →
        (∀ᶠ q in atTop, (S.family.test q).workingAnchor - (P.request a).backstep + L ≤ (z q).re) →
        ∃ (N : ℕ) (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) ell
            (ell (packetLastBand C)) (packetLastBand_last C)),
          (∀ l : Fin m, (l = j ∨ l.val + 1 = j.val) → 2 * T.epsilon l ≤ low l) ∧ T.backstep ≤ L ∧
          ∀ q, T.anchor q = (z (q + N)).re ∧
            LeafAt (T.isolated q) (S.family.test (q + N)) (S.evaluation (q + N)).lift sign j (z (q + N)) := by
  let ν := exponentOfCoordinates m ell
  have coordinates : exponentCoordinates m ν = ell := exponentCoordinates_ofCoordinates _ _
  have earlier (p : Fin m) (c : ℝ) (hc : c < exponentCoordinates m ν p) :
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c) := by
    rw [coordinates] at hc ⊢
    exact zero p c hc
  obtain ⟨r, hr, room, items⟩ := exists_zero_earlier_rooms C ν (earlier (packetLastBand C))
  refine ⟨r, hr, fun P a joins inside => ?_⟩
  let K := Metric.closedBall (fun j => (b j : ℂ)) r
  obtain ⟨L, nonneg, read⟩ := P.leafAtWorkingCut ν earlier a joins K (isCompact_closedBall _ _) inside room items
  let lead := L + (P.request a).backstep
  refine ⟨lead, add_nonneg nonneg (P.request a).backstep_nonnegative, ?_⟩
  intro S admitted clock sign j z low low0 past
  have pastAnchor : ∀ᶠ q in atTop, (S.family.test q).workingAnchor + L ≤ (z q).re :=
    past.mono fun q paid => by dsimp [lead] at paid; linarith
  have picked := read S clock admitted (fun l => low l / 2) (fun l => half_pos (low0 l))
    (fun q => (z q).re) pastAnchor
  rw [coordinates] at picked
  obtain ⟨N, T, angle, back, each⟩ := picked.leafAt sign j z low
  exact ⟨N, T, angle, back.trans (le_add_of_nonneg_right (P.request a).backstep_nonnegative), each⟩

#print axioms PreparedTerminalSuccessors.placedLeafAtWorkingCut

end Hilbert16.CleanRoom.JointGrowth
