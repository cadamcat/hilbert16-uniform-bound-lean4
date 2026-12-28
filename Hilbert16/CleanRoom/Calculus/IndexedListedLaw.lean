import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListCopies
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Finite lists served in order-indexed rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.Indexed

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s v u : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {order : ℕ}
  {Y : Fin v → FrameAtom C} {L : Fin s → PacketCore Tag F n b}
  {near : ℕ → Set (ComplexSpace n)} {ordinary : Set (ComplexSpace n)}

/-- The law of a finite list over a served chart of its frame. The frame serves each bound on the orders in
one neighbourhood of the ordinary point, with one ceiling of the angles fixed before that bound. The terminal raw
functions of the backgrounds and of the members are ordinary coefficients, which are read at any mark. In the bands the frame and every member are read at the marks of the free
paths, whatever the marks of an evaluation are. The answers of the list read the chart alone. The germs of every member are
determined by one finite number of real jets, which is fixed with the chart. The chart, its neighbourhoods indexed by the order bound, and the number
of real jets belong to the frame and are shared by all lists over it. The real room of every member lies in
that of the frame.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`;
`04-calculus.tex:34–77,90–158,223–241,407–429,663–713,1068–1105`. -/
structure FiniteListLaw (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ) (L : Fin v → FrameAtom C) :
    Prop where
  service : RoomServices V near
  background_marks : ∀ l, TerminalMarksFree (C.backgroundAtlas l)
  marks : ∀ e, TerminalMarksFree (L e).core.toPacketAtlas
  reads : ReadsAtMarks V.carrier V.mark C ∧ ∀ e, ReadsAtMarks V.carrier V.mark (L e).core
  coherent : ∀ e, ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (L e).core R,
    PacketCoherence (L e).core order plan
  answered : ∃ G : Fin v → PacketRequest m n k b → ℝ,
    (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) ∧ Nonempty (ListAnswers V L G)
  inside : ∀ e, (L e).core.realDomain ⊆ C.realDomain
  /-- The tree of every member is pruned at its zero prefixes: a zero prefix with a child is reachable, so the inserted
  zero packets are the member's own raws. Source: `04-calculus.tex:494–499,571–573`. -/
  zero_pruned : ∀ e, ZeroPrefixPruned (L e).core

/-- The law of a list over a served chart whose rooms are served below one ceiling of the angles, with a regime of the
frame and the frame among the members. -/
def ListedLaw (C : PacketCore Tag F n b) (Y : Fin v → FrameAtom C) : Prop :=
  ∃ (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ), FiniteListLaw V near order Y ∧
    Nonempty (PacketRegimeWitness C) ∧ ∃ c₀ : Fin v, (Y c₀).core = C

/-- The visible cores are distinct members of one list with the law of a finite list over a given served chart of the
frame, with its neighbourhood and its coherence order. Source: `04-calculus.tex:34–77,210–241`. -/
def ListedOn {C : PacketCore Tag F n b} (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ)
    (X : Fin s → PacketCore Tag F n b) : Prop :=
  ∃ (t : ℕ) (Y : Fin t → FrameAtom C) (index : Fin s ↪ Fin t),
    (∀ e, (Y (index e)).core = X e) ∧ (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ FiniteListLaw V near order Y

/-- The selected cores are listed at one side power of the ambient frame.
Source: `03-separation.tex:43–54,91–112`; `04-calculus.tex:128–134,223–241`. -/
def ListedBelow {C : PacketCore Tag F n b} (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ)
    (X : Fin s → PacketCore Tag F n b) : Prop :=
  ∃ (p : ℝ) (low : 2 < p) (high : p ≤ V.power), ListedOn (V.atPower p low high) near order X

/-- The law of a finite list passes to every list of its members, also with repetitions. -/
theorem FiniteListLaw.comap {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ} {L : Fin v → FrameAtom C}
    (law : FiniteListLaw V near order L) (index : Fin u → Fin v) :
    FiniteListLaw V near order fun e => L (index e) := by
  obtain ⟨G, shape, ⟨S⟩⟩ := law.answered
  exact ⟨law.service, law.background_marks, fun e => law.marks (index e), ⟨law.reads.1, fun e => law.reads.2 (index e)⟩,
    fun e => law.coherent (index e),
    ⟨fun e => G (index e), fun e => shape (index e), ⟨S.comap index⟩⟩, fun e => law.inside (index e),
    fun e => law.zero_pruned (index e)⟩

/-- A finite list law is also a law of the restricted chart. -/
theorem FiniteListLaw.atPower {p : ℝ} (low : 2 < p) (high : p ≤ V.power) {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
    {L : Fin v → FrameAtom C} (h : FiniteListLaw V near order L) :
    FiniteListLaw (V.atPower p low high) near order L where
  service := h.service.atPower low high
  background_marks := h.background_marks
  marks := h.marks
  reads := ⟨ReadsAtMarks.atPower low high h.reads.1, fun e => ReadsAtMarks.atPower low high (h.reads.2 e)⟩
  coherent := h.coherent
  answered := by
    obtain ⟨G, same, ⟨S⟩⟩ := h.answered
    exact ⟨G, same, ⟨S.atPower low high⟩⟩
  inside := h.inside
  zero_pruned := h.zero_pruned

/-- A common service gives the constant schedule of the same finite list. -/
theorem FiniteListLaw.of_fixed (law : JointGrowth.FiniteListLaw V ordinary order Y) :
    FiniteListLaw V (fun _ => ordinary) order Y :=
  ⟨law.service.services, law.background_marks, law.marks, law.reads, law.coherent,
    law.answered, law.inside, law.zero_pruned⟩

/-- A separately served common room pays the fixed-room readers on the same chart. -/
theorem FiniteListLaw.withCommonService (law : FiniteListLaw V near order Y) (service : RoomService V ordinary) :
    JointGrowth.FiniteListLaw V ordinary order Y :=
  ⟨service, law.background_marks, law.marks, law.reads, law.coherent,
    law.answered, law.inside, law.zero_pruned⟩

/-- A list recorded in one room is recorded at the constant schedule. -/
theorem ListedLaw.of_fixed (law : JointGrowth.ListedLaw C Y) : ListedLaw C Y := by
  obtain ⟨V, room, order, finite, _, regime, context⟩ := law
  exact ⟨V, (fun _ => room), order, FiniteListLaw.of_fixed finite, regime, context⟩

/-- The selected occurrences retain their chart and share the fixed room at each order. -/
theorem ListedOn.of_fixed (list : JointGrowth.ListedOn V ordinary order L) :
    ListedOn V (fun _ => ordinary) order L := by
  obtain ⟨t, atoms, index, same, room, law⟩ := list
  exact ⟨t, atoms, index, same, room, FiniteListLaw.of_fixed law⟩

/-- The stored slots keep the actual chart of their record. Repeated slots
are copied from the original answer selection. -/
theorem recorded_listedOn (h : JointGrowth.Recorded C L) :
    ∃ (V : ServedChart C) (room : Set (ComplexSpace n)) (order : ℕ), ListedOn V (fun _ => room) order L := by
  obtain ⟨_, atoms, index, same, room, V, near, order, law, _⟩ := h.law
  exact ⟨V, near, order, s, fun e => atoms (index e), Function.Embedding.refl _, same,
    fun e => room (index e), (FiniteListLaw.of_fixed law).comap index⟩

/-- Carry the same selected occurrences at a permitted smaller side power. -/
theorem ListedOn.atPower (h : ListedOn V near order L) {p : ℝ} (low : 2 < p) (high : p ≤ V.power) :
    ListedOn (V.atPower p low high) near order L := by
  obtain ⟨t, atoms, index, same, room, law⟩ := h
  exact ⟨t, atoms, index, same, room, law.atPower low high⟩

#print axioms FiniteListLaw.of_fixed
#print axioms FiniteListLaw.withCommonService
#print axioms Recorded.law
#print axioms recorded_listedOn
#print axioms ListedOn.atPower

end Hilbert16.CleanRoom.JointGrowth.Indexed
