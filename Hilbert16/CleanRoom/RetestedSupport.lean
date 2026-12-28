import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.UnusedMonomials
import Hilbert16.FlagSequences.ExponentTransport
/-! # Support of every stored exponent in a chronological retest

The embedding used at a store is the same one as at the completed
stage. A possible unmatched initial selection stores nothing.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–48,254–269`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I : Endpoint source}
  {p : Retention X I} {s : ℕ → ℕ}

def Instruction.supportedBy (S : Set ℕ) : Instruction → Prop
  | .absorb f => f.supportedBy S
  | _ => True

theorem Retention.step.supported {i j : Instruction} (h : p.step i j) :
    j.supportedBy (retainedNodes p.node) := by
  rcases h with ⟨f, _, rfl⟩ | ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
    ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact PacketFormula.extended_support _ _ _ _ _
  all_goals trivial

theorem retainedNodes_eq {m M n N : ℕ} {e : Fin m ↪o Fin n} {g : Fin M ↪o Fin N}
    (dom : m = M) (cod : n = N) (eq : HEq e g) : retainedNodes e = retainedNodes g := by
  subst M N
  rw [eq_of_heq eq]

private theorem paired {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at hy
  | @cons a b xs ys hab _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hab⟩
    obtain ⟨x, hx, rel⟩ := ih hy
    exact ⟨x, List.mem_cons_of_mem _ hx, rel⟩

theorem Retention.chronological.supported (h : p.chronological s) :
    ∀ z ∈ I.path, z.instruction.supportedBy (retainedNodes p.node) := by
  obtain ⟨_, _, skip, bound, select, steps⟩ := h
  intro z hz
  have split : z.instruction = .select ∨ z ∈ I.path.drop skip := by
    rcases Nat.eq_zero_or_pos skip with rfl | pos
    · exact Or.inr hz
    have one : skip = 1 := by omega
    rw [one]
    have first := select one
    unfold Endpoint.instructions at first
    cases e : I.path with
    | nil => simp [e] at hz
    | cons a rest =>
      rw [e] at hz first
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at first
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inl first
      exact Or.inr hz
  rcases split with eq | mem
  · rw [eq]; trivial
  obtain ⟨old, ho, g, t, _, same, step, _⟩ := paired steps mem
  have nodes := retainedNodes_eq (Endpoint.before_earlier ho).current.choose.symm
    (Endpoint.before_earlier hz).current.choose.symm same.1
  rw [← nodes]
  exact step.supported

/-- The selected image of the old scalar names in a newer tuple. -/
def retainedNames {a b : ℕ} (e : Fin a ↪o Fin b) : Set ℕ := range (fun i => (e i).val)

/-- A retained store uses retained scalar operands and supported monomials.
Every implicit equation reads a retained scalar. Other stored expressions
are allowed to read any new free input. -/
def Instruction.retainedUse (names nodes : Set ℕ) : Instruction → Prop
  | .absorb (count := d) f => d ∈ names → f.supportedBy nodes ∧ ∀ j, f.readsSlot j → j ∈ names
  | .solve _ _ idx => ∀ j, (idx j).val ∈ names
  | _ => True

/-- The embedding at a matched position agrees with the final image on
all its old slots, so its retained operands belong to that image. -/
theorem Retention.step.retainedUse {U V : Endpoint source} {g : Retention U V}
    {i j : Instruction} (step : g.step i j)
    (nodes : retainedNodes g.node = retainedNodes p.node)
    (slots : ∀ i : Fin (U.d+1), (g.slot i).val ∈ retainedNames p.slot) :
    j.retainedUse (retainedNames p.slot) (retainedNodes p.node) := by
  rcases step with ⟨f,_,rfl⟩ | ⟨_,_,_,_,_,rfl,_⟩ | ⟨_,_,_,rfl⟩ |
    ⟨_,_,_,_,_,rfl,_⟩ | ⟨_,_,_,_,_,_,idx,_,_,_,rfl,_⟩ |
    ⟨_,_,_,_,_,rfl,_,_⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
  · intro _
    refine ⟨?_,?_⟩
    · rw [← nodes]
      exact PacketFormula.extended_support _ _ _ _ _
    · intro a read
      obtain ⟨i,eq⟩ := f.readsSlot_map g.slot g.ordinary g.free (extendScaleCoefficient g.node) a read
      rw [← eq]
      exact slots i
  · trivial
  · trivial
  · trivial
  · intro j
    exact slots (idx j)
  all_goals trivial

/-- Each extra stored name is outside the retained image, so no support
restriction is imposed on that new scalar's defining expression. -/
theorem Retention.quietWithNames.retainedUse {i : Instruction} (q : p.quietWithNames i) :
    i.retainedUse (retainedNames p.slot) (retainedNodes p.node) := by
  cases i <;> simp [quietWithNames,quiet,Instruction.retainedUse,retainedNames] at q ⊢
  exact fun h => (q h).elim

/-- All instructions on an embedded chronological replay preserve the
retained scalar support. -/
theorem Retention.EmbeddedSteps.retainedUse (h : p.EmbeddedSteps s) :
    ∀ z ∈ I.path, z.instruction.retainedUse (retainedNames p.slot) (retainedNodes p.node) := by
  intro z hz
  rcases h.target_mem z hz with quiet | ⟨old,ho,g,t,stage,ins,step,slots,_,_,_⟩
  · rcases quiet with quiet | adj
    · exact quiet.retainedUse
    · rw [adj]
      trivial
  · have nodes := retainedNodes_eq (Endpoint.before_earlier ho).current.choose.symm
      (Endpoint.before_earlier hz).current.choose.symm ins.1
    exact step.retainedUse nodes fun i => by
      obtain ⟨j,_,eq⟩ := slots i
      exact ⟨j,eq⟩

/-- Every read in an old store or in a regular solve belongs to the
retained tuple. New stores have their own distinct names. -/
theorem Instruction.retainedUse.reads {i : Instruction} {names nodes : Set ℕ} {j : ℕ}
    (h : i.retainedUse names nodes) (read : i.readsSlot j)
    (retained : ∀ a, i.writesSlot = some a → a ∈ names) : j ∈ names := by
  cases i with
  | absorb f => exact (h (retained _ rfl)).2 _ read
  | solve c r idx =>
    obtain ⟨l,rfl⟩ := read
    exact h l
  | affine => exact False.elim read
  | passive => exact False.elim read
  | restrict => exact False.elim read
  | narrow => exact False.elim read
  | select => exact False.elim read
  | adjust => exact False.elim read

/-- The synchronized and enlarged recipes satisfy the same named-read
condition, including the equations of every regular solve. -/
theorem Retention.Chronological.retainedUse (h : p.Chronological s) :
    ∀ z ∈ I.path, z.instruction.retainedUse (retainedNames p.slot) (retainedNodes p.node) := by
  rcases h.2.2 with plain | extended
  · exact (show p.chronological s from ⟨h.1,h.2.1,plain⟩).embedded.retainedUse
  · exact extended.retainedUse

/-- An instruction of the retained recipe cannot read an extra scalar. -/
theorem Retention.Chronological.reads_retained (h : p.Chronological s)
    {z : Position source (I.n+I.k)} (mem : z ∈ I.path) {j : ℕ}
    (read : z.instruction.readsSlot j)
    (retained : ∀ a, z.instruction.writesSlot = some a → a ∈ retainedNames p.slot) :
    j ∈ retainedNames p.slot :=
  (h.retainedUse z mem).reads read retained

#print axioms Instruction.retainedUse.reads
#print axioms Retention.Chronological.retainedUse
#print axioms Retention.Chronological.reads_retained

#print axioms Retention.step.retainedUse
#print axioms Retention.quietWithNames.retainedUse
#print axioms Retention.EmbeddedSteps.retainedUse

#print axioms Retention.step.supported
#print axioms Retention.chronological.supported

end Hilbert16.CleanRoom
