import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RetestsStagesFull
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # A retest with quiet selections and cuts stores only old names

Every new position of a pairing is the partner of an old position or quiet.
In a retest of the stages with quiet selections and cuts, a store of the start
is therefore no position of the front run and no quiet position, since those
are selections and cuts; it is the replay of an old store, at the name of that
store. So the start stores no new name.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–48,233–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A new position of a pairing is the partner of an old position, or quiet. -/
theorem Retention.PairedPaths.mem_right {α β : Type*} {R : α → β → Prop} {Q : β → Prop} :
    ∀ {xs : List α} {ys : List β}, Retention.PairedPaths R Q xs ys →
      ∀ y ∈ ys, (∃ x ∈ xs, R x y) ∨ Q y
  | _, _, .nil, _, h => by simp at h
  | _, _, .pair r rest, y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl ⟨_, List.mem_cons_self, r⟩
    · rcases Retention.PairedPaths.mem_right rest y h with ⟨x, hx, r'⟩ | q
      · exact .inl ⟨x, List.mem_cons_of_mem _ hx, r'⟩
      · exact .inr q
  | _, _, .quiet q rest, y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr q
    · exact Retention.PairedPaths.mem_right rest y h

/-- A retest of the stages with quiet selections and cuts stores only names of
the old chart: every store of its start is the replay of an old store at the
name of that store. -/
theorem Segment.RetestsStagesFull.noQuietStores {Z I V : Endpoint source} {B : Segment Z I V}
    (stages : B.RetestsStagesFull) : B.retention.NoQuietStores := by
  intro y hy quiet
  obtain ⟨_, named⟩ := quiet
  revert named
  cases hi : y.instruction with
  | @absorb d N M K f =>
    intro named
    exfalso
    apply named
    have arity := I.store_arity_at hy hi
    rcases stages with ⟨eq, hid, _⟩ | ⟨skip, front, pairs, _, _⟩
    · subst eq
      have hB : B.retention = Retention.identity Z := eq_of_heq hid
      have le := Z.store_arity_le hy hi
      refine ⟨⟨d, by omega⟩, ?_⟩
      rw [hB]
      rfl
    · rw [← List.take_append_drop skip I.path] at hy
      rcases List.mem_append.mp hy with early | late
      · have fr := front y early
        rw [hi] at fr
        exact (fr : False).elim
      · rcases pairs.mem_right y late with ⟨x, _, step⟩ | fr
        · obtain ⟨_, _, _, _, stp, _, stored, _⟩ := step
          obtain ⟨_, _, _, _, f', hx⟩ := Retention.step_absorb_of_new stp hi
          rw [hx] at stored
          obtain ⟨j, _, hj⟩ := stored
          exact ⟨j, hj.trans arity.symm⟩
        · change y.instruction.Front at fr
          rw [hi] at fr
          exact (fr : False).elim
  | affine => intro _; rfl
  | passive => intro _; rfl
  | restrict => intro _; rfl
  | solve => intro _; rfl
  | narrow => intro _; rfl
  | select => intro _; rfl
  | adjust => intro _; rfl

#print axioms Retention.PairedPaths.mem_right
#print axioms Segment.RetestsStagesFull.noQuietStores

end Hilbert16.CleanRoom
