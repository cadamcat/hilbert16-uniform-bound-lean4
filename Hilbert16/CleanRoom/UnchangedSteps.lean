import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-! # The common inputs between coordinate replacements

Storage, selection, restriction of a domain and adjustment of anchors
preserve the input map. Their number can depend on the Taylor depth.
Read the equality of input maps from each instruction of the actual
history, independently of the chosen subsequences.
Source: `05-elimination.tex:48–58,254–269,408–418,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

def Instruction.keepsInputs : Instruction → Prop
  | .absorb .. | .select | .narrow .. | .adjust => True
  | _ => False

namespace Endpoint

variable {U V E : Endpoint source}

def SameInputs (U V : Endpoint source) : Prop :=
  ∃ (h : U.Earlier V) (dim : U.n + U.k = V.n + V.k),
    ∀ x j, U.inputAt V h x j = x (Fin.cast dim j)

theorem SameInputs.refl (U : Endpoint source) : U.SameInputs U := by
  have self : U.Earlier U := Or.inl rfl
  refine ⟨self, rfl, ?_⟩
  rw [U.inputAt_self self]
  exact fun _ _ => rfl

theorem SameInputs.trans (uv : U.SameInputs V) (ve : V.SameInputs E) : U.SameInputs E := by
  obtain ⟨h, d, left⟩ := uv
  obtain ⟨g, e, right⟩ := ve
  refine ⟨h.trans g, d.trans e, fun x j => ?_⟩
  rw [inputAt_trans h g, Function.comp_apply, left, right, Fin.cast_cast]

theorem SameInputs.last (h : U.Earlier V) (i : Instruction) (s : ℕ → ℕ)
    (dim : U.n + U.k = V.n + V.k)
    (path : V.path = Position.append U U.path i (fun x j => x (Fin.cast dim j)) s) :
    U.SameInputs V := by
  refine ⟨h, dim, ?_⟩
  rw [(at_last_step path).choose_spec.1]
  exact fun _ _ => rfl

theorem each_unchanged (E : Endpoint source) :
    E.EachStep (fun U V i => i.keepsInputs → U.SameInputs V) := by
  rcases E with ⟨Tag, m, k, n, d, G, c, Y, B, ⟨free, H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    exact ih.append (.absorb f) id s rfl fun h _ => SameInputs.last h (.absorb f) s rfl rfl
  | move H M _ _ ih =>
    refine ih.append M.instruction (M.input k) id rfl ?_
    intro _ keep
    cases M <;> exact False.elim keep
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    exact ih.append (.solve b u idx) J.input s rfl fun _ keep => False.elim keep
  | adjust H _ _ _ _ ih =>
    exact ih.append .adjust id id rfl fun h _ => SameInputs.last h .adjust id rfl rfl
  | narrow H U W _ _ ih =>
    exact ih.append (.narrow U W) id id rfl fun h _ => SameInputs.last h (.narrow U W) id rfl rfl
  | subsequence H s _ ih =>
    exact ih.append .select id s rfl fun h _ => SameInputs.last h .select s rfl rfl

end Endpoint

namespace Segment

variable {X I E : Endpoint source} (C : Segment X I E)

theorem sameInputs_step {j : ℕ} {c : Change I.m I.k} (hc : C.changes[j]? = some c)
    (no : c.shape = none) : (C.stage j).SameInputs (C.stage (j + 1)) := by
  obtain ⟨i, step, keep⟩ : ∃ i, c.instructions = [i] ∧ i.keepsInputs := by
    cases c <;> simp [Change.shape] at no <;> exact ⟨_, rfl, trivial⟩
  have far := C.boundary_succ hc
  rw [step, List.length_singleton] at far
  have ins := C.instruction_inside hc le_rfl (by omega : C.boundary j < C.boundary (j + 1))
  rw [step, Nat.sub_self] at ins
  unfold stage
  rw [far]
  exact E.each_unchanged _ i ins keep

theorem sameInputs_initial {j : ℕ} (hj : j ≤ C.changes.length) (zero : C.structuralIndex j = 0) :
    I.SameInputs (C.stage j) := by
  induction j with
  | zero => rw [stage_zero]; exact Endpoint.SameInputs.refl _
  | succ j ih =>
    have step := List.getElem?_eq_getElem (show j < C.changes.length from hj)
    have no : C.changes[j].shape = none := by
      cases eq : C.changes[j].shape with
      | none => rfl
      | some a =>
        have e := C.structuralIndex_succ step (by rw [eq]; exact rfl)
        omega
    have prev : C.structuralIndex j = 0 := by
      have empty : [C.changes[j]].filterMap Change.shape = [] := by simp [no]
      rw [structuralIndex, List.take_add_one, step, Option.toList_some, List.filterMap_append,
        empty, List.append_nil] at zero
      exact zero
    exact (ih (Nat.le_of_succ_le hj) prev).trans (C.sameInputs_step step no)

end Segment

#print axioms Endpoint.each_unchanged
#print axioms Segment.sameInputs_step
#print axioms Segment.sameInputs_initial

end Hilbert16.CleanRoom
