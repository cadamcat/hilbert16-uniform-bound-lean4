import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.EliminationBounds.TaylorAtoms
/-! # The preserved slots of successive prepared stores -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula.PreparedState.Reading

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {ready : PreparedRawReady LaterWords Y} {v : Space (n + k) → ℝ}
  (read : (PreparedState.initial (A := B) ready).Reading v)

/-- An old slot keeps its actual value on the new product.
Source: `04-calculus.tex:223–241,623–652`; `05-elimination.tex:48–67`. -/
theorem stored_old_value (i : Fin (d + 1)) :
    EqOn (read.stored i.castSucc).value (Y i).value (read.stored 0).core.realDomain := by
  intro x hx
  rw [read.stored_zero] at hx
  simpa only [stored, storedSlot, Fin.snoc_castSucc] using read.next.value i hx

theorem stored_old_tree (i : Fin (d + 1)) :
    (read.stored i.castSucc).core.tree = (Y i).core.tree := by
  obtain ⟨_, eq⟩ := read.next.original_core i
  change (read.next.fields (read.storedSlot i.castSucc)).core.tree = _
  rw [storedSlot, Fin.snoc_castSucc, eq]
  rfl

theorem stored_result_value :
    EqOn (read.stored (Fin.last (d + 1))).value v (read.stored 0).core.realDomain := by
  intro x hx
  rw [read.stored_zero] at hx
  rw [read.stored_last]
  exact read.value hx

/-- Each real ordinary derivative of a preserved slot uses the same
operator along the same inputs of the prepared product.
Source: `04-calculus.tex:223–241,356–402`; `05-elimination.tex:710–748`. -/
theorem stored_old_jet (i : Fin (d + 1)) (word : List (Fin (n + k))) :
    EqOn (ambientJet word (read.stored i.castSucc).value) (ambientJet word (Y i).value)
      (read.stored 0).core.realDomain :=
  fun _ hx => Hilbert16.EliminationBounds.ambientJet_congr_on (read.stored 0).core.realDomain_open word (read.stored_old_value i) hx

/-- The selected even sum of lower derivatives is preserved by a
common prepared store, including when its distinguished input is an
earlier normalized slot. Source: `05-elimination.tex:737–748`. -/
theorem stored_old_even_sum (i : Fin (d + 1)) (z : Fin n) (p l q : ℕ) :
    EqOn (PacketFormula.value read.stored ((PacketFormula.base i.castSucc).centerSum z p l q))
      (PacketFormula.value Y ((PacketFormula.base i).centerSum z p l q)) (read.stored 0).core.realDomain := by
  intro x hx
  simp only [PacketFormula.value, eval_centerSum, eval_iterate_deriv, PacketFormula.eval]
  apply Finset.sum_congr rfl
  intro e _
  rw [read.stored_old_jet i (List.replicate e (Fin.castAdd k z)) hx]

#print axioms stored_old_tree
#print axioms stored_result_value
#print axioms stored_old_jet
#print axioms stored_old_even_sum

end Hilbert16.CleanRoom.PacketFormula.PreparedState.Reading
