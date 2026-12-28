import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.Retest.PrefixSupport
/-! # Replaying the changes of a completed calculation with quiet changes between

The operations of the retest pair the old operations of every change in their
order, and quiet operations (selections, cuts and stores of new names) may
stand between two changes. Every old change is then replayed as a change of
the retest with the same literal operations, and every quiet operation is a
change of its own.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A selection, a cut or a store: a change which adds no operation of the
old calculation. -/
def Change.Quiet {m k : ℕ} : Change m k → Prop
  | .select | .narrow .. | .store _ => True
  | _ => False

/-- An instruction which is executed by a quiet change of the given frame. -/
def Instruction.QuietIn (M K : ℕ) (j : Instruction) : Prop :=
  ∃ c : Change M K, c.instructions = [j] ∧ c.Quiet

/-- The operations of a list of changes paired with a list of operations:
each change pairs its operations, in order and consecutively, and single
quiet operations may stand between two changes. -/
inductive ChangeAligned {m k : ℕ} (R : Instruction → Instruction → Prop) (Q : Instruction → Prop) :
    List (Change m k) → List Instruction → Prop
  | nil : ChangeAligned R Q [] []
  | quiet {cs : List (Change m k)} {j : Instruction} {js : List Instruction} :
      Q j → ChangeAligned R Q cs js → ChangeAligned R Q cs (j :: js)
  | change {c : Change m k} {cs : List (Change m k)} {js₁ js₂ : List Instruction} :
      List.Forall₂ R c.instructions js₁ → ChangeAligned R Q cs js₂ →
      ChangeAligned R Q (c :: cs) (js₁ ++ js₂)

/-- An ordered correspondence of all operations is aligned with the changes. -/
theorem ChangeAligned.of_forall₂ {m k : ℕ} {R : Instruction → Instruction → Prop}
    {Q : Instruction → Prop} : ∀ (cs : List (Change m k)) {js : List Instruction},
    List.Forall₂ R (cs.flatMap Change.instructions) js → ChangeAligned R Q cs js
  | [], _, h => by
    rw [List.flatMap_nil, List.forall₂_nil_left_iff] at h
    subst h
    exact .nil
  | c :: cs, js, h => by
    rw [List.flatMap_cons] at h
    have head := List.forall₂_take c.instructions.length h
    have tail := List.forall₂_drop c.instructions.length h
    rw [List.take_append_of_le_length (by rfl), List.take_of_length_le (by rfl)] at head
    rw [List.drop_append_of_le_length (by rfl), List.drop_of_length_le (by rfl), List.nil_append] at tail
    have whole := ChangeAligned.change (Q := Q) head (ChangeAligned.of_forall₂ cs tail)
    rwa [List.take_append_drop] at whole

/-- Every change of a completed list is replayed as a change of the retest
with the same literal operations, and every quiet operation between them is a
quiet change. Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269`. -/
theorem Change.replay_aligned_list {m k e M K : ℕ} (f : Fin k ↪o Fin K) {cs : List (Change m k)}
    {js : List Instruction}
    (aligned : ChangeAligned (LiftedInstruction source e M K) (Instruction.QuietIn M K) cs js) :
    ∃ ds : List (Change M K), ds.flatMap Change.instructions = js ∧
      Retention.PairedPaths (fun c d => LiftedRetestedChange source e c d ∧ LiftedResidual e f c d ∧
        LiftedPromotion f c d) Change.Quiet cs ds := by
  induction aligned with
  | nil => exact ⟨[], rfl, .nil⟩
  | quiet h _ ih =>
    obtain ⟨c, hc, quiet⟩ := h
    obtain ⟨ds, hds, pairs⟩ := ih
    refine ⟨c :: ds, ?_, .quiet quiet pairs⟩
    rw [List.flatMap_cons, hc, hds]
    rfl
  | @change c _ js₁ _ head _ ih =>
    obtain ⟨d, hd, pair⟩ := c.replay_lifted_change f js₁ head
    obtain ⟨ds, hds, pairs⟩ := ih
    refine ⟨d :: ds, ?_, .pair pair pairs⟩
    rw [List.flatMap_cons, hd, hds]

namespace Retention

variable {X I E J K : Endpoint source} {p : Retention E K}

/-- The completed changes of `B`, replayed on a retest of its end whose later
operations are aligned with them, are changes of the retest of its start with
the same literal operations, with quiet changes between.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,793–816`. -/
theorem replayed_aligned_segment (B : Segment X I E) (later : J.Earlier K) (q : Retention I J)
    {u : ℕ → ℕ} (start : (B.retention.compose q).Starts (B.clock ∘ u))
    (aligned : ChangeAligned (LiftedInstruction source (K.n-E.n) J.m J.k) (Instruction.QuietIn J.m J.k)
      B.changes (K.instructions.drop J.path.length)) :
    ∃ C : Segment X J K, C.retention = B.retention.compose q ∧ C.clock = B.clock ∘ u ∧
      C.earlier = later ∧
      PairedPaths (fun c d => LiftedRetestedChange source (K.n-E.n) c d ∧ LiftedResidual (K.n-E.n) q.free c d ∧
        LiftedPromotion q.free c d) Change.Quiet B.changes C.changes := by
  let flags : K.m = J.m := later.current.choose
  let free : J.k = K.k := (Endpoint.inputAt_free later).choose
  obtain ⟨cs, build, paired⟩ := Change.replay_aligned_list q.free aligned
  have expands : J.instructions ++ cs.flatMap Change.instructions = K.instructions := by
    rw [build, ← later.instructions_eq, List.take_append_drop]
  exact ⟨{ retention := B.retention.compose q
           clock := B.clock ∘ u
           initial := start
           earlier := later
           sameFlag := flags.symm
           sameFree := free
           changes := cs
           expands := expands }, rfl, rfl, rfl, paired⟩

/-- Paired operations store the same number of names, so two paired lists
store the same number when no quiet operation between them stores one. -/
theorem PairedPaths.scalarStores_eq {N N' : ℕ} {R : Position source N → Position source N' → Prop}
    {Q : Position source N' → Prop} {xs : List (Position source N)} {ys : List (Position source N')}
    (h : PairedPaths R Q xs ys)
    (same : ∀ x y, R x y → x.instruction.scalarStores = y.instruction.scalarStores) :
    (∀ y ∈ ys, Q y → y.instruction.scalarStores = 0) →
      Position.scalarStores xs = Position.scalarStores ys := by
  induction h with
  | nil => intro _; rfl
  | @pair x y xs ys r _ ih =>
    intro none
    have rest := ih (fun z hz q => none z (List.mem_cons_of_mem _ hz) q)
    simp only [Position.scalarStores, List.map_cons, List.sum_cons] at rest ⊢
    rw [same x y r, rest]
  | @quiet y xs ys q _ ih =>
    intro none
    have rest := ih (fun z hz q => none z (List.mem_cons_of_mem _ hz) q)
    simp only [Position.scalarStores, List.map_cons, List.sum_cons] at rest ⊢
    rw [none y (List.mem_cons_self ..) q, rest, zero_add]


end Retention

#print axioms ChangeAligned.of_forall₂
#print axioms Change.replay_aligned_list
#print axioms Retention.replayed_aligned_segment
#print axioms Retention.PairedPaths.scalarStores_eq

end Hilbert16.CleanRoom
