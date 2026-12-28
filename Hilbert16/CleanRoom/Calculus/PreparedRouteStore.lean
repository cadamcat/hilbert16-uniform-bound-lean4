import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchoredMap
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
/-! # Storing a positive formula on its prepared product -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.PacketFormula.PreparedState.Reading

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {A : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {S : PreparedState LaterWords Y A} {v : Space (n + k) → ℝ}
  (read : S.Reading v)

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
    PreparedRawReady LaterWords read.stored ∧ Stage.SolverReady read.stored := by
  have recorded : PreparedRecorded LaterWords (read.stored 0).core (fun i => (read.stored i).core) := by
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

#print axioms stored_ready
#print axioms storedMap

end Hilbert16.CleanRoom.PacketFormula.PreparedState.Reading
