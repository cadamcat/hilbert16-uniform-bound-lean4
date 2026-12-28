import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedPositions
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.AnchorTests
import Hilbert16.CleanRoom.Tools.Sel.CompareAdmit
import Hilbert16.CleanRoom.Tools.Sel.HitRoom
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.Sel.StableComparison
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # Comparisons along the initial part of a chronological list, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–269,319–332,425–435,528–573,653–673`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ}
  {Z : Endpoint source} {i j t : ℕ}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

def pairedAtSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (V : Segment X I E) (O : Endpoint source)
    (ρ : ℕ → ℝ) (pw order accuracy i j : ℕ) : Prop :=
      (∃ h, V.changes[j]? = some h ∧ h.shape.isSome) ∧
      O.Earlier (V.stage j) ∧ O.Earlier (V.stage (j + 1)) ∧
      R.inputsAtAnchorSel fr V (C.stage i) (V.stage j) ρ pw order accuracy ∧
      R.inputsAtAnchorSel fr V (C.stage (i + 1)) (V.stage (j + 1)) ρ pw order accuracy ∧
      ∀ (l q d : ℕ) (b : Space l) (v : Space q) (idx : Fin q → Fin (d + 1)),
        D.instructions[C.boundary (i + 1) - 1]? = some (.solve b v idx) →
        ∃ (l' d' : ℕ) (b' : Space l') (idx' : Fin q → Fin (d' + 1)),
          E.instructions[V.boundary (j + 1) - 1]? = some (.solve b' v idx') ∧
          O.Earlier (E.atStep (V.boundary (j + 1) - 1)) ∧
          R.trialAtAnchorSel fr V (D.atStep (C.boundary (i + 1) - 1))
            (E.atStep (V.boundary (j + 1) - 1)) ρ pw order accuracy l l' idx idx' ∧
          R.tubeAtAnchorSel fr V (D.atStep (C.boundary (i + 1) - 1)) (C.stage (i + 1))
            (E.atStep (V.boundary (j + 1) - 1)) (V.stage (j + 1)) ρ pw pw order accuracy l l' idx idx'

def pairedThroughSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (V : Segment X I E) (O : Endpoint source)
    (ρ : ℕ → ℝ) (pw order accuracy t : ℕ) : Prop :=
  ∀ i < t, ∀ c, C.changes[i]? = some c → c.shape.isSome →
    ∃ j < V.changes.length,
      V.structuralIndex j + C.structuralIndex t = C.structuralIndex i + V.shape.length ∧
      R.pairedAtSel fr V O ρ pw order accuracy i j

theorem pairedAtSel.extend (old : R.pairedAtSel fr V O ρ pw order accuracy i j)
    (lt : j < V.changes.length) (S : Segment E E Z) :
    R.pairedAtSel fr (V.extend S) O ρ pw order accuracy i j := by
  obtain ⟨letter, start, finish, pre, post, solve⟩ := old
  obtain ⟨_, _, before, after, atIndex⟩ := Segment.selected_position lt S
  unfold pairedAtSel
  rw [atIndex, before, after]
  refine ⟨letter, start, finish, pre, post, ?_⟩
  intro l q d b v idx here
  obtain ⟨l', d', b', idx', there, prior, trial, tube⟩ := solve l q d b v idx here
  obtain ⟨mem, eq⟩ := Segment.selected_instruction S lt there
  refine ⟨l', d', b', idx', mem, ?_⟩
  rw [eq]
  exact ⟨prior, trial, tube⟩

theorem pairedThroughSel.start (R : LiftRequest X I L) (V : Segment X I E) (O : Endpoint source)
    (ρ : ℕ → ℝ) (pw order accuracy : ℕ) : R.pairedThroughSel fr V O ρ pw order accuracy 0 :=
  fun i hi => (Nat.not_lt_zero i hi).elim

theorem pairedThroughSel.skip (prev : R.pairedThroughSel fr V O ρ pw order accuracy t)
    {c : Change J.m J.k} (hc : C.changes[t]? = some c) (inactive : c.shape = none) :
    R.pairedThroughSel fr V O ρ pw order accuracy (t + 1) := by
  intro i hi d hd active
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
  · rw [C.structuralIndex_unchanged hc inactive]
    exact prev i lt d hd active
  · obtain rfl := Option.some.inj (hc.symm.trans hd)
    simp [inactive] at active

theorem pairedThroughSel.next (prev : R.pairedThroughSel fr V O ρ pw order accuracy t)
    {c : Change J.m J.k} (hc : C.changes[t]? = some c) (active : c.shape.isSome)
    (S : Segment E E Z) (size : (V.extend S).shape.length = V.shape.length + 1)
    (lt : j < (V.extend S).changes.length) (offset : (V.extend S).structuralIndex j = V.shape.length)
    (added : R.pairedAtSel fr (V.extend S) O ρ pw order accuracy t j) :
    R.pairedThroughSel fr (V.extend S) O ρ pw order accuracy (t + 1) := by
  intro i hi d hd shape
  rw [C.structuralIndex_succ hc active, size]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with earlier | rfl
  · obtain ⟨k, hk, count, pair⟩ := prev i earlier d hd shape
    obtain ⟨length, index, _⟩ := Segment.selected_position hk S
    refine ⟨k, length, ?_, pair.extend hk S⟩
    rw [index, ← Nat.add_assoc, count, Nat.add_assoc]
  · refine ⟨j, lt, ?_, added⟩
    rw [offset, ← Nat.add_assoc, Nat.add_comm V.shape.length, Nat.add_assoc]

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.pairedAtSel.extend
#print axioms Hilbert16.CleanRoom.LiftRequest.pairedThroughSel.start
#print axioms Hilbert16.CleanRoom.LiftRequest.pairedThroughSel.skip
#print axioms Hilbert16.CleanRoom.LiftRequest.pairedThroughSel.next
