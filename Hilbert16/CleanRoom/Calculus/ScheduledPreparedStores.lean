import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchoredMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteAlignedFormation
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # Formula stores and finite evaluations on scheduled products -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {A : PacketRegimeWitness (Y 0).core}

/-- A prefix of the formula calculation retains the original slot values
and the original anchor points on a literal tail. Its visible fields form
a prepared raw library on the actual current product.
Source: `04-calculus.tex:185–241,407–432,623–652,1068–1105`. -/
structure ScheduledPreparedState
    (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core) where
  count : ℕ
  fields : Fin (count + 1) → RealPacketField Tag F n b
  regime : PacketRegimeWitness (fields 0).core
  ready : ScheduledPreparedRawReady fields
  original : Fin (d + 1) → Fin (count + 1)
  first : original 0 = 0
  context : PacketRestriction (Y 0).core (fields 0).core
  original_core : ∀ i,
    ∃ h : Inside (Y i).core (fields (original i)).core.ordinaryDomain (fields (original i)).core.freeDomain,
      (fields (original i)).core = recut (Y i).core _ _ h
  value : ∀ i, EqOn (fields (original i)).value (Y i).value (fields 0).core.realDomain
  skipped : ℕ
  anchors : ∀ a, regime.point a = A.point (a + skipped)

namespace ScheduledPreparedState

/-- An empty sequence of stores keeps the entire scheduled product.
Source: `04-calculus.tex:197–241,623–652`. -/
def initial (ready : ScheduledPreparedRawReady Y) : ScheduledPreparedState Y A :=
  ⟨d, Y, A, ready, id, rfl, ready.2.2.1 0,
    fun _ => ⟨inside_self _, (recut_self _ _).symm⟩, fun _ _ _ => rfl, 0, fun _ => rfl⟩

/-- A formula has a value on a common restriction, retaining all original
slots at the given anchor tail. Source: `04-calculus.tex:191–241,623–652`. -/
structure Reading (Y : Fin (d + 1) → RealPacketField Tag F n b)
    (A : PacketRegimeWitness (Y 0).core) (v : Space (n + k) → ℝ) where
  next : ScheduledPreparedState Y A
  slot : Fin (next.count + 1)
  value : EqOn (next.fields slot).value v (next.fields 0).core.realDomain

namespace Reading

variable {v : Space (n + k) → ℝ} (read : Reading Y A v)

/-- The visible stored list consists of the original slots followed by
the actual result, all taken from the same prepared computation.
Source: `04-calculus.tex:197–241,623–652`; `05-elimination.tex:48–67`. -/
def storedSlot : Fin (d + 1 + 1) → Fin (read.next.count + 1) :=
  Fin.snoc read.next.original read.slot

def stored (i : Fin (d + 1 + 1)) : RealPacketField Tag F n b :=
  read.next.fields (read.storedSlot i)

theorem stored_zero : read.stored 0 = read.next.fields 0 := by
  rw [stored, storedSlot, show (0 : Fin (d + 1 + 1)) = (0 : Fin (d + 1)).castSucc from Fin.ext rfl,
    Fin.snoc_castSucc, read.next.first]

theorem stored_last : read.stored (Fin.last (d + 1)) = read.next.fields read.slot := by
  rw [stored, storedSlot, Fin.snoc_last]

/-- Every stored member retains the prepared joint record and the common
frame. If both the old members and the actual result are positive, all
the stored members can serve as equations. Source: `04-calculus.tex:197–241,210–217,943–953`. -/
theorem stored_ready (oldPositive : ∀ i, (Y i).Positive)
    (positive : (read.next.fields read.slot).Positive) :
    ScheduledPreparedRawReady read.stored ∧ Stage.SolverReady read.stored := by
  have recorded : ScheduledPreparedRecorded (read.stored 0).core (fun i => (read.stored i).core) := by
    rw [read.stored_zero]
    exact read.next.ready.1.select read.storedSlot
  have compatible : Compatible (read.stored 0).core (fun i => (read.stored i).core) := by
    rw [read.stored_zero]
    exact fun i => read.next.ready.2.2.1 (read.storedSlot i)
  have domain (i) : (read.stored i).core.realDomain = (read.stored 0).core.realDomain := by
    rw [read.stored_zero]
    exact read.next.ready.2.2.2 (read.storedSlot i)
  have all (i) : (read.stored i).Positive := by
    induction i using Fin.lastCases with
    | last => rwa [read.stored_last]
    | cast j =>
      obtain ⟨inside, core⟩ := read.next.original_core j
      change ((read.next.fields (read.storedSlot j.castSucc)).core.tree.array).IsPositive
      rw [storedSlot, Fin.snoc_castSucc, core]
      exact oldPositive j
  exact ⟨⟨recorded, all 0, compatible, domain⟩, ⟨recorded.complex, all, compatible, domain⟩⟩

/-- Storage keeps the actual old scalar, scales and independent inputs on
the selected product, and restricts the old anchors to the selected tail.
Source: `04-calculus.tex:223–241,623–652`; `05-elimination.tex:35–58,1098–1125`. -/
noncomputable def storedMap : AnchoredPacketMap (Y 0) A (read.stored 0) := by
  have cut : PacketRestriction (Y 0).core (read.stored 0).core := read.stored_zero.symm ▸ read.next.context
  refine {
    map := id
    analytic := fun x _ => analyticAt_id
    admissible := fun _ hx => cut.real_subset hx
    actual_pullback := ?_
    oldNode := (OrderIso.refl _).toOrderEmbedding
    oldFree := Function.Embedding.refl _
    free_node := fun _ => rfl
    free_input := fun _ _ _ => rfl
    current_scale := fun x hx i => congrFun (scale_on_cut cut hx) i
    anchors := read.stored_zero.symm ▸ read.next.regime
    subsequence := fun a => a + read.next.skipped
    strictMono := fun _ _ hab => Nat.add_lt_add_right hab _
    exact_hit := ?_
  }
  · rw [read.stored_zero]
    have kept := read.next.value 0
    rw [read.next.first] at kept
    exact fun _ hx => kept hx
  · intro a
    have same {X Z : RealPacketField Tag F n b} (eq : X = Z) (regime : PacketRegimeWitness X.core) :
        (eq ▸ regime : PacketRegimeWitness Z.core).point a = regime.point a := by
      subst Z
      rfl
    rw [id_eq, same]
    exact read.next.anchors a

/-- A raw store only requires positivity at the original first slot.
Source: `04-calculus.tex:191–209,1068–1087`. -/
theorem stored_rawReady : ScheduledPreparedRawReady read.stored := by
  apply read.next.ready.select_head read.storedSlot
  rw [storedSlot, show (0 : Fin (d + 1 + 1)) = (0 : Fin (d + 1)).castSucc from Fin.ext rfl,
    Fin.snoc_castSucc, read.next.first]

theorem storedContext : PacketRestriction (Y 0).core (read.stored 0).core :=
  read.stored_zero.symm ▸ read.next.context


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

#print axioms storedMap
#print axioms stored_rawReady
#print axioms stored_ready

end Reading
end ScheduledPreparedState

/-- A successful finite evaluation reads the original slots followed by
the selected formula results, all on the last prepared product.
Source: `04-calculus.tex:210–241,623–652,1068–1087`. -/
structure ScheduledPreparedEvaluation
    (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core)
    {s : ℕ} (formulas : Fin s → PacketFormula (d + 1) n m k) where
  state : ScheduledPreparedState Y A
  selected : Fin s → Fin (state.count + 1)
  values : ∀ i, EqOn (state.fields (selected i)).value (value Y (formulas i)) (state.fields 0).core.realDomain

namespace ScheduledPreparedEvaluation

variable {s : ℕ} {formulas : Fin s → PacketFormula (d + 1) n m k}
  (evaluation : ScheduledPreparedEvaluation Y A formulas)

def slot : Fin (d + 1 + s) → Fin (evaluation.state.count + 1) :=
  Fin.append evaluation.state.original evaluation.selected

def fields (i : Fin (d + 1 + s)) : RealPacketField Tag F n b :=
  evaluation.state.fields (evaluation.slot i)

theorem slot_zero : evaluation.slot 0 = 0 := by
  rw [show (0 : Fin (d + 1 + s)) = Fin.castAdd s 0 from Fin.ext rfl, slot, Fin.append_left]
  exact evaluation.state.first

/-- The first evaluated field restricts the actual old frame. -/
theorem context : PacketRestriction (Y 0).core (evaluation.fields 0).core := by
  unfold fields
  rw [evaluation.slot_zero]
  exact evaluation.state.context

/-- A stored equation still has its original core on the common recut. -/
theorem stored_core (i : Fin (d + 1)) :
    ∃ h : Inside (Y i).core (evaluation.fields (Fin.castAdd s i)).core.ordinaryDomain
      (evaluation.fields (Fin.castAdd s i)).core.freeDomain,
      (evaluation.fields (Fin.castAdd s i)).core = recut (Y i).core _ _ h := by
  unfold fields slot
  rw [Fin.append_left]
  exact evaluation.state.original_core i

/-- The evaluated slot keeps its original index and its value throughout
the final product. -/
theorem result_value (i : Fin s) :
    EqOn (evaluation.fields (Fin.natAdd (d + 1) i)).value (value Y (formulas i))
      (evaluation.fields 0).core.realDomain := by
  unfold fields
  rw [evaluation.slot_zero]
  unfold slot
  rw [Fin.append_right]
  exact evaluation.values i

/-- The numerical square may read the entire evaluated list, including
repeated slots, from the exact selected prepared record. -/
theorem ready :
    ScheduledPreparedRecorded (evaluation.fields 0).core (fun i => (evaluation.fields i).core) ∧
      (evaluation.fields 0).Positive ∧
      Compatible (evaluation.fields 0).core (fun i => (evaluation.fields i).core) ∧
      ∀ i, (evaluation.fields i).core.realDomain = (evaluation.fields 0).core.realDomain := by
  have head : evaluation.fields 0 = evaluation.state.fields 0 := by rw [fields, evaluation.slot_zero]
  have ready := evaluation.state.ready
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [head]
    exact ready.1.select evaluation.slot
  · rw [head]
    exact ready.2.1
  · rw [head]
    exact fun i => ready.2.2.1 (evaluation.slot i)
  · intro i
    rw [head]
    exact ready.2.2.2 (evaluation.slot i)

end ScheduledPreparedEvaluation

#print axioms ScheduledPreparedEvaluation.ready
#print axioms ScheduledPreparedEvaluation.context
#print axioms ScheduledPreparedEvaluation.result_value

end Hilbert16.CleanRoom.PacketFormula
