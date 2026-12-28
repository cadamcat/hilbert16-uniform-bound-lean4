import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.BlockSelections
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.PairedCorrections
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.UnboundedAnchorRead
import Hilbert16.Retest.PrefixSupport
/-! # Free inputs of the anchors without corrections

Every operation keeps each free input in its place, and only a correction moves
the anchors off the readings of the earlier anchors. So without corrections the
free inputs of the final anchors are those of the earlier anchors at the mapped
indices. A closed pairing pairs corrections with corrections and lets through
only selections, cuts and stores, so it keeps the absence of corrections.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–48,383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Every operation keeps each free input in its place. -/
theorem Instruction.follows_free (xs : List Instruction) (l : ℕ) :
    Follows Instruction.keeps xs (.free l) (.free l) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    refine ⟨.free l, ?_, ih⟩
    cases x
    case affine => exact .inl ⟨l, rfl, rfl⟩
    case solve => exact ⟨trivial, rfl⟩
    case restrict => exact ⟨trivial, rfl⟩
    all_goals rfl

/-- Without corrections the free inputs of the anchors are carried exactly. -/
theorem Endpoint.Earlier.free_anchors_of_uncorrected {U E : Endpoint source} (h : U.Earlier E)
    (no : ∀ i ∈ E.instructions.drop U.instructions.length, i ≠ .adjust) (hk : U.k = E.k) :
    ∀ (a : ℕ) (j : Fin U.k), U.anchors.point (U.indexAt E h a) (Fin.natAdd U.n j) =
      E.anchors.point a (Fin.natAdd E.n (Fin.cast hk j)) := by
  obtain ⟨_, read⟩ := E.retained_anchor_suffixes U h no
  intro a j
  have lt : j.val < E.k := hk ▸ j.isLt
  obtain ⟨_, eq⟩ := read (.free j.val) (.free j.val) (Instruction.follows_free _ _) j.isLt
  have e := eq a
  simp only [InputPlace.read, j.isLt, lt, dite_true] at e
  exact e

/-- A closed pairing after its front run keeps the absence of corrections:
paired operations are of the same kind, and the quiet ones are selections, cuts
and stores. -/
theorem Retention.ClosedPairs.no_adjust {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
    (h : Retention.ClosedPairs p s front last xs ys strict) (late : front = false)
    (no : ∀ x ∈ xs, x.instruction ≠ .adjust) : ∀ y ∈ ys, y.instruction ≠ .adjust :=
  match h with
  | .nil => fun _ hy => absurd hy List.not_mem_nil
  | .pair _ _ _ _ _ _ step _ rest => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · intro eq
      exact no _ List.mem_cons_self ((Retention.step_kinds step.2.2.1).1.mpr eq)
    · exact Retention.ClosedPairs.no_adjust rest rfl (fun x hx => no x (List.mem_cons_of_mem _ hx)) y hy
  | .quiet extra _ rest => by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · intro eq
      have q := extra.1
      rw [eq] at q
      exact q
    · exact Retention.ClosedPairs.no_adjust rest late no y hy
  | .frontAdjust _ _ => absurd late (by decide)
  termination_by structural h

/-- Lists paired by a relation of the same kind of correction: a correction of
the second list comes from one of the first. -/
theorem List.Forall₂.adjust_mem {R : Instruction → Instruction → Prop}
    (kinds : ∀ i j, R i j → (i = .adjust ↔ j = .adjust)) {l r : List Instruction}
    (pairs : List.Forall₂ R l r) (mem : Instruction.adjust ∈ r) : Instruction.adjust ∈ l := by
  induction pairs with
  | nil => exact absurd mem List.not_mem_nil
  | @cons i j l r h _ ih =>
    rcases List.mem_cons.mp mem with eq | mem
    · rw [(kinds i j h).mpr eq.symm]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih mem)

/-- A quiet change holds no correction. -/
theorem Change.Quiet.no_adjust {M K : ℕ} {c : Change M K} (h : c.Quiet) :
    Instruction.adjust ∉ c.instructions := by
  cases c <;> simp_all [Change.Quiet, Change.instructions]

/-- A replay, one change for each old change with quiet changes between, keeps
the absence of corrections. -/
theorem Retention.PairedPaths.no_adjust_lifted {e M K M' K' : ℕ} {f : Fin K ↪o Fin K'}
    {cs : List (Change M K)} {ds : List (Change M' K')}
    (h : Retention.PairedPaths (LiftedReplay source e f) Change.Quiet cs ds)
    (no : Instruction.adjust ∉ cs.flatMap Change.instructions) :
    Instruction.adjust ∉ ds.flatMap Change.instructions := by
  induction h with
  | nil => simp
  | @pair x y xs ys r _ ih =>
    rw [List.flatMap_cons, List.mem_append, not_or]
    rw [List.flatMap_cons, List.mem_append, not_or] at no
    exact ⟨fun mem => no.1 (List.Forall₂.adjust_mem (fun _ _ l => l.kinds.1) r.1.1 mem), ih no.2⟩
  | @quiet y xs ys q _ ih =>
    rw [List.flatMap_cons, List.mem_append, not_or]
    exact ⟨q.no_adjust, ih no⟩

#print axioms Instruction.follows_free
#print axioms Endpoint.Earlier.free_anchors_of_uncorrected
#print axioms Retention.ClosedPairs.no_adjust
#print axioms Retention.PairedPaths.no_adjust_lifted

end Hilbert16.CleanRoom
