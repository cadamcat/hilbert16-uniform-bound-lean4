import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrontInstruction
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
/-! # The structural step of a thickness replay

An affine extension fixes the first input. For every other
structural change the actual last solve fixes the base
of the next independent chart and the size of its system.
Source: `05-elimination.tex:254–269,319–332,408–418,970–978`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E U Y J D : Endpoint source}
  {V : Segment X I E} {C : Segment Y J D} {i j : ℕ} {c : Change J.m J.k} {d : Change I.m I.k}
  {u : ℝ}

theorem Change.written_cast {m' k' : ℕ} (hm : m = m') (hk : k = k') {x : Change m k}
    (used : ∀ t, x.shape = some t → t.written) :
    ∀ t, (x.cast hm hk).shape = some t → t.written := by
  subst m' k'
  exact used

theorem Segment.replayed_solve {l l' q r r' : ℕ} {a : Space l} {a' : Space l'} {v : Space q}
    {idx : Fin q → Fin (r + 1)} {idx' : Fin q → Fin (r' + 1)}
    (hc : C.changes[i]? = some c) (hd : V.changes[j]? = some d) (active : c.shape.isSome)
    (pair : List.Forall₂ Shape.lifted c.shape.toList d.shape.toList)
    (written : ∀ t, d.shape = some t → t.written)
    (old : D.instructions[C.boundary (i + 1) - 1]? = some (.solve a v idx))
    (new : E.instructions[V.boundary (j + 1) - 1]? = some (.solve a' v idx'))
    (front : (V.stage (j + 1)).ordinaryBase = OrdinaryBase.front u (C.stage (i + 1)).ordinaryBase) :
    List.Forall₂ (Shape.replayed u) c.shape.toList d.shape.toList := by
  obtain ⟨x, cx⟩ := Option.isSome_iff_exists.mp active
  rw [cx] at pair ⊢
  cases dy : d.shape with
  | none => rw [dy] at pair; cases pair
  | some y =>
    rw [dy] at pair
    cases pair with
    | cons h _ =>
      refine .cons ⟨h, written _ dy, ?_⟩ .nil
      rw [Segment.solve_output hc cx old, Segment.solve_output hd dy new, front]
      rfl

theorem CommonInputs.replayed_affine {p : CommonInputs U E s}
    (keep : p.retains) (thick : s = 1) (first : ∃ j : Fin E.n, j.val = 0 ∧ E.b j = u)
    {a : Space U.n} {a' : Space E.n}
    {L : Space U.n ≃L[ℝ] Space U.n} {M : Space E.n ≃L[ℝ] Space E.n}
    (retained : RetainedAffine p.ordinary U.b a L E.b a' M) :
    Shape.replayed u (Shape.affine (m := m) (k := k) U.b a L)
      (Shape.affine (m := e) (k := r) E.b a' M) := by
  obtain ⟨j, zero, eq⟩ := first
  have added : j ∉ range p.ordinary := by
    rintro ⟨i, rfl⟩
    rw [keep i, thick] at zero
    omega
  have head : a' j = u := (retained.2.2 _ added).1.symm.trans eq
  have place : (⟨E.n, a'⟩ : OrdinaryBase) = OrdinaryBase.front u ⟨U.n, a⟩ := by
    apply OrdinaryBase.insert a a' p.ordinary (p.count.trans (congrArg (U.n + ·) thick))
      (fun i => (keep i).trans (congrArg (· + i.val) thick)) (fun i => (retained.1 i).2)
    exact ⟨j, zero, head⟩
  refine ⟨⟨p.ordinary, ?_, retained⟩, trivial, ?_⟩
  · intro i
    rw [keep i, p.count, Nat.add_sub_cancel_left]
  · simp only [Shape.outputBase, place, Option.map_some]

#print axioms Segment.replayed_solve
#print axioms CommonInputs.replayed_affine

end Hilbert16.CleanRoom
