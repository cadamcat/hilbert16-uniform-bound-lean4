import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawStack
import Hilbert16.CleanRoom.Calculus.PreparedRouteReplayStoredFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteStoredSlots
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketRestrictionComposition
/-! # Finite formula evaluations on a reached prepared stack -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d s : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {ready : PreparedRawReady LaterWords Y} {fs : Fin (s + 1) → PacketFormula (d + 1) n m k}

/-- Prepend the first actual store to the evaluation on its successor,
keeping the original slots and the literal tail of their regimes.
Source: `04-calculus.tex:197–241,623–652,1068–1087`. -/
def PreparedEvaluation.prepend (read : (PreparedState.initial (A := B) ready).Reading (value Y (fs 0)))
    (tail : PreparedEvaluation LaterWords read.stored read.storedMap.anchors
      (fun i : Fin s => (fs i.succ).map Fin.castSucc id id id)) :
    PreparedEvaluation LaterWords Y B fs := by
  let state := tail.state
  have storedCut : PacketRestriction (Y 0).core (read.stored 0).core :=
    read.stored_zero.symm ▸ read.next.context
  have zero : (0 : Fin (d + 1)).castSucc = 0 := Fin.ext rfl
  have original (i : Fin (d + 1)) :
      ∃ cut : Inside (Y i).core (state.fields (state.original i.castSucc)).core.ordinaryDomain
          (state.fields (state.original i.castSucc)).core.freeDomain,
        (state.fields (state.original i.castSucc)).core = recut (Y i).core _ _ cut := by
    obtain ⟨first, eq₁⟩ := read.next.original_core i
    have stored : (read.stored i.castSucc).core = recut (Y i).core _ _ first := by
      simpa only [PreparedState.Reading.stored, PreparedState.Reading.storedSlot, Fin.snoc_castSucc] using eq₁
    obtain ⟨last, eq₂⟩ := state.original_core i.castSucc
    let smaller := first.of_recut (stored ▸ last)
    exact ⟨smaller, eq₂.trans ((recut_congr stored last).trans (recut_recut_eq first (stored ▸ last)))⟩
  let out : PreparedState LaterWords Y B :=
    { count := state.count
      fields := state.fields
      regime := state.regime
      ready := state.ready
      original := fun i => state.original i.castSucc
      first := by rw [zero, state.first]
      context := packetRestriction_comp storedCut state.context
      original_core := original
      value := fun i _ hx => (state.value i.castSucc hx).trans
        (read.stored_old_value i (state.context.real_subset hx))
      skipped := state.skipped + read.next.skipped
      anchors := fun a => by
        rw [state.anchors]
        exact (read.storedMap.exact_hit (a + state.skipped)).trans (congrArg B.point (Nat.add_assoc _ _ _)) }
  refine ⟨out, Fin.cons (state.original (Fin.last (d + 1))) tail.selected, ?_⟩
  intro i x hx
  induction i using Fin.cases with
  | zero =>
    exact (state.value (Fin.last (d + 1)) hx).trans
      (read.stored_result_value (state.context.real_subset hx))
  | succ i =>
    exact (tail.values i hx).trans
      (read.stored_formula_value (fs i.succ) (state.context.real_subset hx))

/-- The order of the stored slots and formulas after one store is the
original order with that first result moved past the original slots. -/
def PreparedEvaluation.prependIndex (d s : ℕ) : Fin (d + 1 + (s + 1)) → Fin (d + 1 + 1 + s) :=
  Fin.append (fun i => Fin.castAdd s i.castSucc)
    (Fin.cons (Fin.castAdd s (Fin.last (d + 1))) (Fin.natAdd (d + 1 + 1)))

theorem PreparedEvaluation.prependIndex_zero (d s : ℕ) :
    prependIndex d s 0 = 0 := by
  rw [show (0 : Fin (d + 1 + (s + 1))) = Fin.castAdd (s + 1) 0 from Fin.ext rfl]
  rw [prependIndex, Fin.append_left]
  rfl

theorem PreparedEvaluation.prepend_fields
    (read : (PreparedState.initial (A := B) ready).Reading (value Y (fs 0)))
    (tail : PreparedEvaluation LaterWords read.stored read.storedMap.anchors
      (fun i : Fin s => (fs i.succ).map Fin.castSucc id id id)) (i : Fin (d + 1 + (s + 1))) :
    (tail.prepend read).fields i = tail.fields (prependIndex d s i) := by
  induction i using Fin.addCases with
  | left i =>
    simp only [fields, slot, prependIndex, Fin.append_left]
    rfl
  | right i =>
    simp only [fields, slot, prependIndex, Fin.append_right]
    induction i using Fin.cases with
    | zero =>
      change tail.state.fields (tail.state.original (Fin.last (d + 1))) =
        tail.state.fields (Fin.append tail.state.original tail.selected (Fin.castAdd s (Fin.last (d + 1))))
      rw [Fin.append_left]
    | succ i =>
      change tail.state.fields (tail.selected i) =
        tail.state.fields (Fin.append tail.state.original tail.selected (Fin.natAdd (d + 1 + 1) i))
      rw [Fin.append_right]

#print axioms PreparedEvaluation.prepend
#print axioms PreparedEvaluation.prepend_fields

end Hilbert16.CleanRoom.PacketFormula

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ k₀ n₀ m n k d s : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Successive formation reads give a finite evaluation on the last
product, retaining all original slots and the actual anchor tail.
Source: `04-calculus.tex:197–241,623–652,1068–1087`. -/
theorem PreparedFormationOn.evaluateList (formation : PreparedFormationOn later source)
    (H : PreparedRawStack later source free Y B) (fs : Fin s → PacketFormula (d + 1) n m k)
    (valid : ∀ i, Stage.wellFormed Y B (fs i)) :
    Nonempty (PreparedEvaluation (@later m n k b) Y B fs) := by
  induction s generalizing d with
  | zero =>
    exact ⟨⟨PreparedState.initial H.ready, Fin.elim0, fun i => i.elim0⟩⟩
  | succ s ih =>
    obtain ⟨read⟩ := formation H (fs 0) (valid 0)
    let next := H.store H.ready (fs 0) (valid 0) read
    let rest (i : Fin s) := (fs i.succ).map Fin.castSucc id id id
    obtain ⟨tail⟩ := ih next rest (fun i => read.stored_formula_wellFormed _ (valid i.succ))
    exact ⟨tail.prepend read⟩

#print axioms PreparedFormationOn.evaluateList

end Hilbert16.CleanRoom.Route
