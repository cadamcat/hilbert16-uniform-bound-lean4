import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessLayout
import Hilbert16.CleanRoom.ThicknessPermutation
/-! # The common center coordinates of an assembled thickness input

The center projection of the assembled point is independent of the
fresh coordinate. Its old free block is the one at the selected center
index, by the actual clock of the two zero sections.
Source: `05-elimination.tex:233–245,319–352,389–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e r} {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ}

theorem thickness_assemble (thick : R.mode.fresh = 1) (keep : p.retains)
    (perm : M.perm = thicknessOrder thick p)
    (clock : V.clock = R.clock)
    (idx : ∀ i, I.indexAt E V.earlier i = R.referenceIndex (time i))
    (i : ℕ) (y : Space Y.n) (u : ℝ) (z : Space e) :
    p.project (M.assemble i (R.withParameter y u z)) =
      L.assemble (time i) (Fin.append y z) := by
  funext j
  obtain ⟨j, rfl⟩ := L.perm.surjective j
  rw [p.project_position]
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left j =>
      rw [← thicknessOrder_lower p thick keep j, ← perm]
      simp only [Layout.assemble, Equiv.symm_apply_apply, Fin.append_left, withParameter,
        Fin.cast_cast, Fin.cast_eq_self, Fin.snoc_castSucc]
    | right j =>
      rw [← thicknessOrder_extra p thick keep j, ← perm]
      simp only [Layout.assemble, Equiv.symm_apply_apply, Fin.append_left, withParameter,
        Fin.append_right]
  | right j =>
    rw [← thicknessOrder_free p thick keep j, ← perm]
    simp only [Layout.assemble, Equiv.symm_apply_apply, Fin.append_right]
    have index : V.index i = X.indexAt Y R.center.2.2.2.1 (C.index (time i)) := by
      rw [Segment.index, clock, idx]
      exact R.aligned _
    rw [index]
    exact Endpoint.restrict_anchors R.center.2.2.2.1 R.center.2.2.2.2 (C.index (time i))
      (Fin.natAdd X.n (Fin.cast R.center.2.1.symm j)) (Fin.natAdd Y.n j)
      (.inr (by
        have dim := R.center.1
        simp only [Fin.val_natAdd, Fin.val_cast]
        omega))

theorem thickness_assemble_parameter (thick : R.mode.fresh = 1)
    (perm : M.perm = thicknessOrder thick p) {fresh : Fin E.n} (hf : fresh.val = 0)
    (i : ℕ) (y : Space Y.n) (u : ℝ) (z : Space e) :
    M.assemble i (R.withParameter y u z) (Fin.castAdd E.k fresh) = u := by
  have pos : M.perm
      (Fin.castAdd X.k (Fin.castAdd e (Fin.cast R.center.1.symm (Fin.last Y.n)))) =
      Fin.castAdd E.k fresh := by
    rw [perm]
    exact Fin.ext ((thicknessOrder_parameter p thick).trans hf.symm)
  rw [← pos]
  simp only [Layout.assemble, Equiv.symm_apply_apply, Fin.append_left, withParameter,
    Fin.cast_cast, Fin.cast_eq_self, Fin.snoc_last]

#print axioms thickness_assemble
#print axioms thickness_assemble_parameter

end Hilbert16.CleanRoom.LiftRequest
