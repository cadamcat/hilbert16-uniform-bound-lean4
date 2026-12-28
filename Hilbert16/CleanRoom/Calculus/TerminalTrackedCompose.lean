import Hilbert16.Blueprint.Controls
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
import Hilbert16.CleanRoom.Calculus.TerminalTrackedChild
import Hilbert16.CleanRoom.Calculus.TerminalTrackedPlan
import Hilbert16.CleanRoom.Calculus.TerminalTrackedRead
import Hilbert16.Separation.SuccessorFamilies
/-! # Terminal readings along the selected prefix chain

At each finite refinement, the cofinal restriction preserves lifts and
paths. Room inclusions compose along the chain, so the final isolation
can be read at the marks of the first certified family.
Source: `03-separation.tex:91–112,1211–1299,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {D : PacketData C}
  {ell : Space m}

/-- Return a later terminal comparison to the initial marks on the same
paths, adding the two indices at which the tails start. -/
theorem TerminalReadsOn.of_successor {old : ControlledHistoryFamily D R} {next : ControlledHistoryFamily D W}
    {anchor : ℕ → ℝ} {cap : Fin m → ℝ} {L : ℝ} {N : ℕ}
    (paths : ∀ i, SamePacketPath (old.family.test (i + N)) (next.family.test i))
    (lifts : ∀ i, (next.evaluation i).lift = (old.evaluation (i + N)).lift)
    (inside : ∀ i sign j, ((next.family.test i).geometry.room sign j).domain ⊆
      ((old.family.test (i + N)).geometry.room sign j).domain)
    (read : TerminalReadsOn next ell (fun i => anchor (i + N)) cap L) :
    TerminalReadsOn old ell anchor cap L := by
  obtain ⟨J, T, anchors, laterPaths, laterLifts, window, rooms, angles, backstep, labels⟩ := read
  refine ⟨J + N, T, ?_, ?_, ?_, window, ?_, angles, backstep, labels⟩
  · intro i
    rw [← Nat.add_assoc]
    exact anchors i
  · intro i
    rw [← Nat.add_assoc]
    rcases paths (i + J) with ⟨free₁, log₁, bg₁, uncapped₁, base₁, ord₁⟩
    rcases laterPaths i with ⟨free₂, log₂, bg₂, uncapped₂, base₂, ord₂⟩
    exact ⟨free₁.trans free₂, log₁.trans log₂, bg₁.trans bg₂, uncapped₁.trans uncapped₂,
      base₁.trans base₂, ord₁.trans ord₂⟩
  · intro i
    rw [← Nat.add_assoc]
    exact (laterLifts i).trans (lifts (i + J))
  · intro i sign j
    rw [← Nat.add_assoc]
    exact (rooms i sign j).trans (inside (i + J) sign j)

/-- Increasing the available distance leaves a terminal reading valid. -/
theorem TerminalReadsOn.mono_distance {S : ControlledHistoryFamily D R} {anchor : ℕ → ℝ}
    {cap : Fin m → ℝ} {L L' : ℝ} (read : TerminalReadsOn S ell anchor cap L) (le : L ≤ L') :
    TerminalReadsOn S ell anchor cap L' := by
  obtain ⟨J, T, anchors, paths, lifts, window, rooms, angles, backstep, labels⟩ := read
  exact ⟨J, T, anchors, paths, lifts, window, rooms, angles, backstep.trans le, labels⟩

#print axioms TerminalReadsOn.of_successor
#print axioms TerminalReadsOn.mono_distance

end Hilbert16.CleanRoom
