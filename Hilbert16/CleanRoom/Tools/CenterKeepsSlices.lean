import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.HistoryKeepsSlices
import Hilbert16.CleanRoom.Tools.RecursionCenter
/-! # The preserved free slices of a projected center

The axis is formed by a store and an affine change. The center then
adds a scalar, a regular change, an ordinary section and an anchor
selection. These operations keep the slice condition of the active chart.
Source: `05-elimination.tex:710–743`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Y Z : Endpoint source}

theorem axis.cutsKeepSlices {i : Fin (X.d+1)} {r : ℕ} {z : Fin Y.n}
    (h : axis X i r Y z) (cuts : X.history.chain.cutsKeepSlices) :
    Y.history.chain.cutsKeepSlices := by
  obtain ⟨earlier, _, _, _, _, _, _, instr⟩ := h
  apply earlier.cutsKeepSlices_uncut cuts
  rw [instr, List.drop_left]
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> trivial

theorem projected.cutsKeepSlices {i : Fin (X.d+1)} {r : ℕ} {j : Fin (Z.d+1)}
    {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ} (h : projected X i r Z j l s w)
    (cuts : X.history.chain.cutsKeepSlices) : Z.history.chain.cutsKeepSlices := by
  obtain ⟨_, _, _, _, _, _, route⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, HY, next⟩ := route
  obtain ⟨_, _, _, _, _, _, _, _, _, HW, next⟩ := next
  obtain ⟨_, _, _, _, _, _, _, _, _, HJ, data⟩ := next
  obtain ⟨z, j₀, a, b, u, start, step, pick, facts⟩ := data
  have axisH := facts.1
  have regular := facts.2.2.2.2.2.2.1
  have restrictInstr := facts.2.2.2.2.2.2.2.1
  obtain ⟨tail, steps, selects⟩ := facts.2.2.2.2.2.2.2.2.1
  have cutsW := start.cutsKeepSlices_uncut (axisH.cutsKeepSlices cuts) (by
    rw [regular, List.append_assoc, List.drop_left]
    intro q hq
    simp only [Replacement.regular, Replacement.withFresh, List.singleton_append, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)
  have cutsJ := step.cutsKeepSlices_uncut cutsW (by
    rw [restrictInstr, List.drop_left]
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    trivial)
  apply pick.cutsKeepSlices_uncut cutsJ
  rw [steps, List.drop_left]
  intro q hq
  rw [selects q hq]
  trivial

#print axioms axis.cutsKeepSlices
#print axioms projected.cutsKeepSlices

end Hilbert16.CleanRoom.InductionCases
