import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
/-! # The tables of a single finite calculation

Each primitive occurrence has one coefficient table and carries its
realization: the chart packet whose cut is the operand, with the two
domains of the cut (`PrimitiveOccurrence`). Each polynomial has one family
of operand cores shared by both signs and the real formula. These choices
precede any extension of the flag, so the chart packet selected at a
primitive occurrence is the carried one and no later choice.
Source: `04-calculus.tex:93–109,245–313,1107–1144`,
`11-counting.tex:838–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- The realization carried by a primitive occurrence: its coefficient table, the chart and free room of its chart
packet, the chart packet, and the open ordinary neighbourhood of the base point and the open domain of the free
inputs to which the packet is cut (as in `PrimitiveTable.Realized`). It is fixed with the occurrence, before any
extension of the flag. Source: `04-calculus.tex:93–109,1107–1144`, `11-counting.tex:838–894`. -/
structure PrimitiveOccurrence {a : ℕ} {K : ScalarKernel a} (model : PrimitiveCertificate K)
    (input : PrimitiveFlagMap model C) (word : List (Fin a)) : Type 1 where
  table : PrimitiveTable model
  extension : FlagChartExtension C
  freeRoom : Set (Space k)
  packet : ChartFramePacket input word extension freeRoom
  cutOrdinary : Set (Space n)
  cutFree : Set (Space k)
  inside : Inside packet.core cutOrdinary cutFree

namespace PrimitiveOccurrence

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K} {input : PrimitiveFlagMap model C}
  {word : List (Fin a)}

/-- The operand of a carried occurrence: it has the arrays of the table, and it is the chart packet cut to the two
domains, whose free domain keeps a tail of every target sequence of the chart packet, which has full forward data. -/
def Realizes (o : PrimitiveOccurrence model input word) (Q : PacketCore Tag F n b) : Prop :=
  o.table.Valid ∧ Q.tree.array = o.table m n k F b C input word ∧
    PrimitiveTable.CutFreeTails o.packet.core o.cutFree ∧
    HEq Q (recut o.packet.core o.cutOrdinary o.cutFree o.inside) ∧ FullForwardData o.packet.data

/-- The operand of a carried occurrence is realized by its table. -/
theorem Realizes.realized {o : PrimitiveOccurrence model input word} {Q : PacketCore Tag F n b}
    (h : o.Realizes Q) : o.table.Realized input word Q :=
  ⟨h.1, h.2.1, o.extension, o.freeRoom, o.packet, o.cutOrdinary, o.cutFree, o.inside, h.2.2⟩

/-- The chart, free room and core of the carried chart packet. -/
def selection (o : PrimitiveOccurrence model input word) :
    FlagChartExtension C × Set (Space k) × PacketCore (FlagLift F) F n b :=
  (o.extension, o.freeRoom, o.packet.core)

/-- The occurrence of a table on the full rooms of a chart packet. -/
def full (L : PrimitiveTable model) {E : FlagChartExtension C} {V : Set (Space k)}
    (U : ChartFramePacket input word E V) : PrimitiveOccurrence model input word :=
  ⟨L, E, V, U, U.core.ordinaryDomain, U.core.freeDomain, inside_self U.core⟩

/-- A chart packet with the arrays of a valid table and full forward data is the operand of its occurrence on the
full rooms. -/
theorem full_realizes {L : PrimitiveTable model} {E : FlagChartExtension C} {V : Set (Space k)}
    {U : ChartFramePacket input word E V} (valid : L.Valid)
    (array : U.core.tree.array = L m n k F b C input word) (uniform : FullForwardData U.data) :
    (full L U).Realizes U.core :=
  ⟨valid, array, PrimitiveTable.cutFreeTails_self U.core,
    heq_of_eq (recut_self U.core (inside_self U.core)).symm, uniform⟩

end PrimitiveOccurrence

/-- A realization by a table is carried by an occurrence of that table. -/
theorem _root_.Hilbert16.CleanRoom.PrimitiveTable.Realized.carried {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {L : PrimitiveTable model} {input : PrimitiveFlagMap model C}
    {word : List (Fin a)} {Q : PacketCore Tag F n b} (h : L.Realized input word Q) :
    ∃ o : PrimitiveOccurrence model input word, o.table = L ∧ o.Realizes Q := by
  obtain ⟨valid, array, E, V, U, O, W, inside, tails, same, uniform⟩ := h
  exact ⟨⟨L, E, V, U, O, W, inside⟩, rfl, valid, array, tails, same, uniform⟩

/-- A representation by a table is carried by an occurrence of that table, which realizes the operand once its chart
packet has full forward data. -/
theorem _root_.Hilbert16.CleanRoom.PrimitiveTable.Represents.carried {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} {L : PrimitiveTable model} {input : PrimitiveFlagMap model C}
    {word : List (Fin a)} {Q : PacketCore Tag F n b} (h : L.Represents input word Q) :
    ∃ o : PrimitiveOccurrence model input word, o.table = L ∧ (FullForwardData o.packet.data → o.Realizes Q) := by
  obtain ⟨valid, array, E, V, U, O, W, inside, tails, same⟩ := h
  exact ⟨⟨L, E, V, U, O, W, inside⟩, rfl, fun uniform => ⟨valid, array, tails, same, uniform⟩⟩

/-- Only the operands of the given syntax are recorded; a primitive occurrence carries its realization. -/
def Occurrences (Tag : Type) : RootExpression C → Type 1
  | .primitive model input word => PrimitiveOccurrence model input word
  | .polynomial (s := s) _ fs =>
      (Fin s → PacketCore Tag F n b) × ((i : Fin s) → Occurrences Tag (fs i))
  | _ => ULift.{1} Unit

def Presented (Tag : Type) (C : RealFlagCoordinates F n b) :=
  (f : RootExpression C) × Occurrences Tag f

/-- At each polynomial, the displayed children also supply the
independent real readings on their own domains. -/
def RealizesAt : (f : RootExpression C) → Occurrences Tag f → PacketCore Tag F n b → Prop
  | .primitive _ _ _, w, Q => PrimitiveOccurrence.Realizes w Q
  | .polynomial p fs, w, Q =>
      RootExpression.joint p w.1 Q ∧
        ∀ i, RealizesAt (fs i) (w.2 i) (w.1 i) ∧
          ∀ x ∈ (w.1 i).realDomain, (w.1 i).realFunction x = ((fs i).eval x : ℂ)
  | f, _, Q => f.built Q

theorem RealizesAt.built {f : RootExpression C} {w : Occurrences Tag f}
    {Q : PacketCore Tag F n b} (h : RealizesAt f w Q) : f.built Q := by
  induction f generalizing Q with
  | primitive model input word =>
    obtain ⟨valid, array, tails, same, _⟩ := h
    exact ⟨w.table, valid, array, w.extension, w.freeRoom, w.packet, w.cutOrdinary, w.cutFree, w.inside, tails,
      same⟩
  | polynomial p fs ih =>
    exact ⟨w.1,h.1,fun i => ⟨ih i (h.2 i).1,(h.2 i).2⟩⟩
  | _ => exact h

#print axioms PrimitiveOccurrence.Realizes.realized
#print axioms PrimitiveOccurrence.full_realizes
#print axioms PrimitiveTable.Realized.carried
#print axioms PrimitiveTable.Represents.carried
#print axioms RealizesAt.built

end Hilbert16.CleanRoom.Joint
