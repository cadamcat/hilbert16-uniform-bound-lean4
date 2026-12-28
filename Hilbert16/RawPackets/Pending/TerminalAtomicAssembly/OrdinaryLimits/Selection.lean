import Mathlib.Topology.Sequences
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.OrdinaryLimits.AtomRooms
/-! # One subsequence for finitely many bounded atom arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.TerminalAtomicAssembly
open Set Filter Hilbert16.Blueprint Hilbert16.RawPacketCovers
open scoped Topology

/-- The finite product of the old closed admitted balls is compact. Thus
one subsequence selects all ordinary argument limits, even when the other
ambient coordinates diverge.
Source: 11-counting.tex:768–789,838–871; 10-terminal.tex:973–987. -/
theorem select_ordinary_arguments {D calls count : ℕ}
    {P : Fin calls → PrimitiveCall D} (atom : Fin count → TerminalAtom P)
    (z : ℕ → Space D) (regular : ∀ q i, (atom i).RegularAt (z q)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ limit : ∀ i, Space (ordinaryArity (atom i)),
        (∀ i, limit i ∈ Metric.closedBall (ordinaryCenter (atom i)) (ordinaryRadius (atom i))) ∧
        ∀ i, Tendsto (fun q => ordinaryArguments (atom i) (z (σ q))) atTop (𝓝 (limit i)) := by
  let box : Set (∀ i, Space (ordinaryArity (atom i))) :=
    {v | ∀ i, v i ∈ Metric.closedBall (ordinaryCenter (atom i)) (ordinaryRadius (atom i))}
  have compact : IsCompact box := isCompact_pi_infinite fun i => isCompact_closedBall _ _
  obtain ⟨limit, hlimit, σ, hσ, hconverges⟩ := compact.tendsto_subseq
    (x := fun q i => ordinaryArguments (atom i) (z q))
    (fun q i => ordinaryArguments_mem (atom i) (regular q i))
  refine ⟨σ, hσ, limit, hlimit, fun i => ?_⟩
  exact ((continuous_apply i).tendsto limit).comp hconverges

end Hilbert16.RawPackets.TerminalAtomicAssembly
