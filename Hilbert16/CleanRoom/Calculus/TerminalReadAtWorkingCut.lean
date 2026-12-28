import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveTerminalAlong
import Hilbert16.CleanRoom.Calculus.TerminalCappedAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalTrackedRead
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Terminal isolation at the working cut
Source: `03-separation.tex:91–112,435–500,1118–1147,1335–1427`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {D : PacketData C} {ell : Space m}

open private isolation_samePacketPath' isolation_lift' isolation_window' room_domain_of_heq
  from Hilbert16.CleanRoom.Calculus.PositiveTerminalAlong

open private epsilon_eq_of_test_heq from Hilbert16.CleanRoom.Calculus.TerminalTrackedRead

theorem terminalReadsOn_of_workingCutFamily (P : TerminalWorkingPrefix D (packetLastBand C) ell)
    (zero : ∀ q, EarlierTerminalZero (P.member q) (ell (packetLastBand C)))
    (K : Set (ComplexSpace n)) (anchor : ℕ → ℝ) (cap : Fin m → ℝ)
    {L : ℝ} (width : 3 ≤ L)
    (oldAngles : ∀ j, j < packetLastBand C → (P.source.family.test 0).geometry.epsilon j ≤ cap j)
    (terminal : WorkingCutTerminalFamilyOn P zero K (cap (packetLastBand C)) anchor) :
    TerminalReadsOn P.source ell anchor cap L := by
  obtain ⟨N, isolation, T, selected, matched, anchors, _, paths, lifts, _, _, window, _, lastCap,
    ⟨R', S', _, _, _, _, inside, next⟩, labels, backstep⟩ := terminal
  refine ⟨N, T, anchors, fun q => isolation_samePacketPath' (selected q) (matched q) (paths q),
    fun q => (isolation_lift' (selected q) (matched q)).trans (lifts q),
    fun q => isolation_window' (selected q) (matched q) (window q),
    fun q sign j => ?_, fun l => ?_, backstep.trans_le width, labels⟩
  · rw [room_domain_of_heq (next q).1 (next q).2 sign j]
    exact inside (q + N) sign j
  · by_cases eq : l = packetLastBand C
    · simpa only [eq] using lastCap
    · have hlt : l < packetLastBand C := lt_of_le_of_ne (by
        change l.val ≤ m - 1
        have := l.isLt
        omega) eq
      rw [← T.epsilon_fixed 0 l, (T.isolated 0).narrowing.inner_epsilon l hlt,
        ((T.isolated 0).joins true l hlt).1, selected 0]
      rw [epsilon_eq_of_test_heq (P.coupling.selection.request _) (P.coupling.selection.tests _) l,
        P.source.controls.epsilon_fixed _ l, ← P.source.controls.epsilon_fixed 0 l]
      exact oldAngles l hlt

#print axioms terminalReadsOn_of_workingCutFamily

end Hilbert16.CleanRoom
