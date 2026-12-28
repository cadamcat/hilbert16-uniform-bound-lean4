import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedLiftParent
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedSectionParent
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The parents before the center sections along a member

A member of the coarse family starts with the block, which retests the stages
of the center, followed by the start of its realization. When the realization
is a strict closed start whose chart ends with a restriction followed only by
selections whenever the block start does, the composite start pairs the parent
before every center section with the parent before a zero section of the
member chart, by a strict closed comparison, and the member chart is that
section followed by selections.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:233–245,383–401,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem prefix_eq {A C B D : List Instruction} {x y : Instruction}
    (hA : ∀ i ∈ A, ∀ l, i ≠ .restrict l) (hC : ∀ i ∈ C, ∀ l, i ≠ .restrict l)
    (hx : ∃ l, x = .restrict l) (hy : ∃ l, y = .restrict l)
    (eq : A ++ x :: B = C ++ y :: D) : A = C := by
  induction A generalizing C with
  | nil =>
    cases C with
    | nil => rfl
    | cons c C' =>
      obtain ⟨l, rfl⟩ := hx
      simp only [List.nil_append, List.cons_append] at eq
      have head := (List.cons.inj eq).1
      exact (hC c (by simp) l head.symm).elim
  | cons a A' ih =>
    cases C with
    | nil =>
      obtain ⟨l, rfl⟩ := hy
      simp only [List.nil_append, List.cons_append] at eq
      have head := (List.cons.inj eq).1
      exact (hA a (by simp) l head).elim
    | cons c C' =>
      simp only [List.cons_append] at eq
      obtain ⟨head, tail⟩ := List.cons.inj eq
      rw [head, ih (fun i hi => hA i (List.mem_cons_of_mem _ hi)) (fun i hi => hC i (List.mem_cons_of_mem _ hi)) tail]

/-- A list which ends with a restriction followed only by selections, read as
a list ending with a restriction followed by a front run, has only selections
in that run. -/
theorem Instruction.SelectTail.rest_selects {L pre rest : List Instruction} {l : ℕ}
    (tail : Instruction.SelectTail L) (eq : L = pre ++ [.restrict l] ++ rest)
    (front : ∀ i ∈ rest, i.Front) : ∀ i ∈ rest, i = .select := by
  obtain ⟨K, R, l', hK, only⟩ := tail
  have e1 : L.reverse = R.reverse ++ Instruction.restrict l' :: K.reverse := by rw [hK]; simp
  have e2 : L.reverse = rest.reverse ++ Instruction.restrict l :: pre.reverse := by rw [eq]; simp
  have same : R.reverse = rest.reverse :=
    prefix_eq (fun i hi l₀ e => by rw [only i (List.mem_reverse.mp hi)] at e; cases e)
      (fun i hi l₀ e => by have h := front i (List.mem_reverse.mp hi); rw [e] at h; exact h)
      ⟨l', rfl⟩ ⟨l, rfl⟩ (e1.symm.trans e2)
  have same' : R = rest := List.reverse_injective same
  rw [← same']
  exact only

/-- Two starts with the same retained maps are equal. -/
theorem Retention.ext_maps {E D : Endpoint source} {p q : Retention E D}
    (node : ∀ i, p.node i = q.node i) (free : ∀ i, p.free i = q.free i)
    (ordinary : ∀ i, p.ordinary i = q.ordinary i) (slot : ∀ i, p.slot i = q.slot i) : p = q := by
  have hn : p.node = q.node := by
    ext i
    exact congrArg Fin.val (node i)
  have hf : p.free = q.free := by
    ext i
    exact congrArg Fin.val (free i)
  have ho : p.ordinary = q.ordinary := by
    ext i
    exact congrArg Fin.val (ordinary i)
  have hs : p.slot = q.slot := by
    ext i
    exact congrArg Fin.val (slot i)
  cases p
  cases q
  cases hn
  cases hf
  cases ho
  cases hs
  rfl

/-- A member keeping the active part starts with the block followed by the
start of its realization. -/
theorem KeepsActive.retention_eq {X I V J E : Endpoint source} {B : Segment X I V}
    {plan : List (PendingStep I.m I.k)} {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J}
    {C : Segment X J E} {st : ℕ} (keeps : KeepsActive B plan p s w C st) :
    C.retention = B.retention.compose p := by
  obtain ⟨_, node, free, ordinary, slot, _⟩ := keeps
  exact Retention.ext_maps node free ordinary slot

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The block of a coarse family followed by a strict closed realization whose
chart ends with selections after its last restriction whenever the block start
does pairs the parents before the center sections. -/
theorem Segment.RetestsStagesPlain.compose_sectionParents (solved : SolvedRoomCofinal source)
    {Z I V J : Endpoint source} {B : Segment Z I V} (stages : B.RetestsStagesPlain)
    (closed : B.retention.Closed B.clock) (quiet : B.retention.NoQuietStores)
    (p : Retention I J) {c : ℕ → ℕ} (through : p.ClosedThrough c true)
    (tailJ : Instruction.SelectTail I.instructions → Instruction.SelectTail J.instructions) :
    (B.retention.compose p).SectionParents (B.clock ∘ c) := by
  intro W J₀ sect pick tail steps only
  have pclosed : p.Closed c := through.closed
  have count : I.d = J.d := through.2.2 rfl
  have comp : (B.retention.compose p).Closed (B.clock ∘ c) :=
    Retention.Closed.compose_closed solved closed pclosed
  have compQuiet : (B.retention.compose p).NoQuietStores :=
    Retention.NoQuietStores.compose quiet (p.noQuietStores_of_count count) pclosed
  obtain ⟨U,K,before,q,t,sec,qclosed,ins,_,names,pos,clock,_,rest,restSteps,restFront⟩ :=
    comp.parent_before_section compQuiet sect pick tail steps only
  obtain ⟨U₁,K₁,_,_,_,sec₁,_,_,_,_,_,_,rest₁,steps₁,only₁⟩ :=
    stages.section_parent closed sect pick tail steps only
  have tailI : Instruction.SelectTail I.instructions :=
    ⟨U₁.instructions, rest₁, K₁.n, by rw [steps₁, sec₁.2.2.2.2], only₁⟩
  have restSel : ∀ i ∈ rest, i = .select :=
    (tailJ tailI).rest_selects (pre := U.instructions) (l := K.n) (by rw [restSteps, sec.2.2.2.2]) restFront
  exact ⟨U,K,before,q,t,sec,qclosed.sameStage,qclosed,names,ins,pos,clock,rest,restSteps,restSel⟩

#print axioms Instruction.SelectTail.rest_selects
#print axioms Retention.ext_maps
#print axioms KeepsActive.retention_eq
#print axioms Segment.RetestsStagesPlain.compose_sectionParents

end Hilbert16.CleanRoom
