import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawFreeRecut
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.LocalElimination.TestLaws
/-! # The record of the calculus

The operations of the calculus act on the members of one list over one chart (`04-calculus.tex:223–241,407–432`). The
record which the calculation keeps is a selection of members of one list which has the law of a list (`ListedLaw`),
together with the joint law of that list. The law of a list gives the joint law (`ListedLaw.jointLaw`); the joint law is
kept in the record because the readers of the record, which only read the laws of its members, come before that theorem.
Every member of the list is defined on the room of the frame, including the members outside the selection.

An operation of the calculus appends its output to the list of its operands, recut to the rooms of the output
(`RecordedAppend`): the recut operands and the output are recorded, and the operation keeps the chart of the frame:
over every served chart over which the operands are distinct members of a list with the law of a finite list
(`ListedOn`), so are the recut operands and the output, over the recut chart with the same neighbourhood and order.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,223–241,407–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The law of a list holds for every recut of the list to smaller rooms with a nonempty free room and a regime of the
recut frame. Source: `04-calculus.tex:223–241,623–652`. -/
def RecutsListed (C : PacketCore Tag F n b) (Y : Fin t → FrameAtom C) : Prop :=
  ∀ (U : Set (Space n)) (W : Set (Space k)) (context : Inside C U W) (inside : ∀ e, Inside (Y e).core U W),
    W.Nonempty → Nonempty (PacketRegimeWitness (recut C U W context)) →
      ListedLaw (recut C U W context) fun e => recutAtom (Y e) context (inside e)

/-- The visible cores select members of one list which has the law of a list, also after every recut, and the joint
law. Every member of the list is defined on the room of the frame. Source: `04-calculus.tex:223–241,407–432`. -/
def Recorded (C : PacketCore Tag F n b) (X : Fin s → PacketCore Tag F n b) : Prop :=
  ∃ (t : ℕ) (Y : Fin t → FrameAtom C) (index : Fin s → Fin t),
    (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ ListedLaw C Y ∧
      RecutsListed C Y ∧ JointLaw C Y

/-- A list with the law of a list after every recut and the joint law records all its members. -/
theorem Recorded.of_law (Y : Fin s → FrameAtom C) (room : ∀ e, C.realDomain ⊆ (Y e).core.realDomain)
    (law : ListedLaw C Y) (recuts : RecutsListed C Y) (joint : JointLaw C Y) : Recorded C (fun e => (Y e).core) :=
  ⟨s, Y, id, fun _ => rfl, room, law, recuts, joint⟩

/-- The recorded members are listed with a joint law. -/
theorem Recorded.listed {X : Fin s → PacketCore Tag F n b} (h : Recorded C X) : Listed C X := by
  obtain ⟨t, Y, index, same, room, -, -, joint⟩ := h
  exact ⟨t, Y, index, same, room, joint⟩

/-- The recorded members are selected from a list with the law of a list. -/
theorem Recorded.law {X : Fin s → PacketCore Tag F n b} (h : Recorded C X) :
    ∃ (t : ℕ) (Y : Fin t → FrameAtom C) (index : Fin s → Fin t),
      (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ ListedLaw C Y := by
  obtain ⟨t, Y, index, same, room, law, -⟩ := h
  exact ⟨t, Y, index, same, room, law⟩

/-- Every selection of the recorded members is recorded by the same list. -/
theorem Recorded.select {X : Fin s → PacketCore Tag F n b} (h : Recorded C X) (index : Fin t → Fin s) :
    Recorded C (X ∘ index) := by
  obtain ⟨u, Y, old, same, room, law, recuts, joint⟩ := h
  exact ⟨u, Y, old ∘ index, fun e => same (index e), room, law, recuts, joint⟩

/-- The recorded members recut to smaller rooms with a nonempty free room and a regime of the recut frame are recorded.
Source: `04-calculus.tex:223–241,623–652`. -/
theorem Recorded.recut_all {X : Fin s → PacketCore Tag F n b} (h : Recorded C X) {U : Set (Space n)}
    {W : Set (Space k)} (context : Inside C U W) (inside : ∀ i, Inside (X i) U W) (nonempty : W.Nonempty)
    (regime : PacketRegimeWitness (recut C U W context)) :
    Recorded (recut C U W context) (fun i => recut (X i) U W (inside i)) := by
  obtain ⟨t, Y, index, same, room, -, recuts, joint⟩ := h
  have atMember (i) : Inside (Y i).core U W :=
    ⟨context.1, context.2.1, context.2.2.1, context.2.2.2.trans (room i)⟩
  refine ⟨t, _, index, fun i => recut_congr (same i) (atMember (index i)), fun _ => Subset.rfl,
    recuts U W context atMember nonempty ⟨regime⟩, ?_, jointLaw_recut_all context atMember regime joint⟩
  intro U' W' context' inside' nonempty' regime'
  have context₀ : Inside C U' W' := ⟨context'.1, context'.2.1, context'.2.2.1, context'.2.2.2.trans context.2.2.2⟩
  have inside₀ (e : Fin t) : Inside (Y e).core U' W' :=
    ⟨context'.1, context'.2.1, context'.2.2.1, (inside' e).2.2.2.trans (atMember e).2.2.2⟩
  exact recuts U' W' context₀ inside₀ nonempty' regime'

/-- A recorded member may be shown again after the recorded members. -/
theorem Recorded.snoc_member {X : Fin s → PacketCore Tag F n b} (h : Recorded C X) (e : Fin s) :
    Recorded C (Fin.snoc X (X e)) := by
  have same : X ∘ Fin.snoc id e = Fin.snoc X (X e) := by
    funext j
    induction j using Fin.lastCases with
    | last => simp only [Function.comp_apply, Fin.snoc_last]
    | cast j => simp only [Function.comp_apply, Fin.snoc_castSucc, id_eq]
  exact same ▸ h.select (Fin.snoc id e)

/-- Every recorded member is defined on the room of the frame. -/
theorem Recorded.domain {X : Fin s → PacketCore Tag F n b} (h : Recorded C X) (e : Fin s) :
    C.realDomain ⊆ (X e).realDomain :=
  h.listed.domain e

/-- Every recorded member has the uniform test laws on one datum. -/
theorem Recorded.uniform {X : Fin s → PacketCore Tag F n b} (h : Recorded C X) (e : Fin s) :
    UniformDatumLaw (X e) :=
  h.listed.uniform e

/-- Every recorded member has the complex test laws on one datum. -/
theorem Recorded.complex {X : Fin s → PacketCore Tag F n b} (h : Recorded C X) (e : Fin s) :
    Hilbert16.LocalElimination.ComplexDatumLaw (X e) :=
  h.listed.complex e

/-- The served chart of a frame serves the frame over a smaller real room.
Source: `04-calculus.tex:36–77,223–241,623–652,663–694`. -/
def _root_.Hilbert16.CleanRoom.ServedChart.recut (V : ServedChart C) {U : Set (Space n)} {X : Set (Space k)}
    (context : Inside C U X) : ServedChart (recut C U X context) where
  chart := V.chart
  background := V.background
  logarithm := V.logarithm
  lift x here := V.lift x (context.2.2.2 here)
  level := V.level
  level_nonneg := V.level_nonneg
  region := V.region
  slow := V.slow
  served := V.served
  mark := V.mark
  order := V.order
  power := V.power
  room := V.room
  serves_at_power := V.serves_at_power
  first_mark := V.first_mark

/-- The visible cores are distinct members of one list with the law of a finite list over a given served chart of the
frame, with its neighbourhood and its coherence order. Source: `04-calculus.tex:34–77,210–241`. -/
def ListedOn {C : PacketCore Tag F n b} (V : ServedChart C) (near : Set (ComplexSpace n)) (order : ℕ)
    (X : Fin s → PacketCore Tag F n b) : Prop :=
  ∃ (t : ℕ) (Y : Fin t → FrameAtom C) (index : Fin s ↪ Fin t),
    (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ FiniteListLaw V near order Y

/-- Restrictions of one served chart to equal cores are equal. -/
theorem _root_.Hilbert16.CleanRoom.ServedChart.restrict_heq (V : ServedChart C) {D D' : PacketCore Tag F n b}
    (same : D = D') (cut : PacketRestriction C D) (cut' : PacketRestriction C D') : HEq (V.restrict cut) (V.restrict cut') := by
  subst same
  rfl

/-- Members listed over a chart are listed over an equal chart of an equal frame. -/
theorem ListedOn.congr_frame {D D' : PacketCore Tag F n b} (same : D = D') {V : ServedChart D} {V' : ServedChart D'}
    (chart : HEq V V') {near : Set (ComplexSpace n)} {order : ℕ} {X X' : Fin s → PacketCore Tag F n b} (members : X = X')
    (h : ListedOn V near order X) : ListedOn V' near order X' := by
  subst same members
  cases chart
  exact h

/-- The record of an operation with the operands `X` and the output `K`, recut to the rooms of `K`: the recut operands
followed by the output are recorded, and over every served chart of the frame over which the operands are listed, they
are listed over the recut chart with the same neighbourhood and order.
Source: `04-calculus.tex:223–241,407–432,623–652`. -/
def RecordedAppend (X : Fin (s + 1) → PacketCore Tag F n b) (K : PacketCore Tag F n b)
    (inside : ∀ i, Inside (X i) K.ordinaryDomain K.freeDomain) : Prop :=
  Recorded (recut (X 0) K.ordinaryDomain K.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (X i) K.ordinaryDomain K.freeDomain (inside i)) K :
        Fin (s + 1 + 1) → PacketCore Tag F n b) ∧
    ∀ (V : ServedChart (X 0)) (near : Set (ComplexSpace n)) (order : ℕ), ListedOn V near order X →
      ListedOn (V.recut (inside 0)) near order
        (Fin.snoc (fun i => recut (X i) K.ordinaryDomain K.freeDomain (inside i)) K :
          Fin (s + 1 + 1) → PacketCore Tag F n b)

#print axioms Recorded.of_law
#print axioms Recorded.listed
#print axioms Recorded.law
#print axioms Recorded.select
#print axioms Recorded.recut_all
#print axioms Recorded.snoc_member
#print axioms Recorded.domain
#print axioms Recorded.uniform
#print axioms Recorded.complex
#print axioms ServedChart.recut
#print axioms ListedOn
#print axioms RecordedAppend
#print axioms ServedChart.restrict_heq
#print axioms ListedOn.congr_frame

end Hilbert16.CleanRoom.JointGrowth
