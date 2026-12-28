import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionPlacement
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.FlagSequences.ExponentTransport
/-! # Completed active choices before realization of a deferred floor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.FlagSequences

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V Y J Z : Endpoint source}
  {B : Segment X I V}

/-- The distinct recorded slots of the completed chart are assigned
to the actual promotions which consumed them. The residual is read
on the chart immediately before the promotion, at its own position.
Source: `05-elimination.tex:100–117,636–649,985–1016`. -/
def Layout.consumes (L : Layout B e r) : Prop :=
  ∃ indices : Fin r ↪ Fin B.changes.length, ∀ i,
    let j := (indices i).val
    let U := B.stage j
    ∃ (l d : ℕ) (b : Space l) (p : Promotion l I.m I.k)
      (v : Option (PacketFormula d (l + 1) I.m I.k))
      (h : I.Earlier U) (ξ : Fin (U.n + U.k)),
      B.changes[j]? = some (.promotion d b p v) ∧ HEq ξ p.directSlot ∧
      ∀ x ∈ U.field.core.realDomain, I.inputAt U h x (L.records i) = x ξ

/-- Only the thickness powers are unassigned. Each block below
a pending thickness already has its completed active changes.
Source: `05-elimination.tex:653–673,870–909,970–982`. -/
inductive PendingStep (m k : ℕ) where
  | thickness
  | reorder (outer : ℕ)
  | active (change : Shape m k)

/-- The extra transverse input of an outer thickness stays ahead
of the block rotated at any inner thickness. Source:
`05-elimination.tex:254–262,870–909,970–982`. -/
def PendingStep.underThickness : PendingStep m k → PendingStep m k
  | .thickness => .thickness
  | .reorder outer => .reorder (outer + 1)
  | .active a => .active a

/-- Only the coordinates after the fixed outer parameters rotate.
The old final coordinate is read at the front of that suffix. -/
def PendingStep.rotation {n : ℕ} (outer : ℕ) (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) : Prop :=
  ∃ h : outer < n, L c = b ∧
  ∀ x (j : Fin n), L x j =
    if j.val < outer then x j
    else if next : j.val + 1 < n then x ⟨j.val + 1,next⟩ else x ⟨outer,h⟩

theorem PendingStep.rotation.fixed {outer n : ℕ} {b c : Space n}
    {L : Space n ≃L[ℝ] Space n} (h : rotation outer b c L) (x : Space n)
    (i : Fin n) (hi : i.val < outer) : L x i = x i := by
  obtain ⟨_,_,eq⟩ := h
  rw [eq, ite_eq_left hi]

/-- Identify the coordinates left exogenous by a completed chart
with exactly the additions of its center call. Removing the last
ordinary input shifts the free block down by one.
Source: `05-elimination.tex:870–877,985–1016`. -/
def Layout.centerRecords (L : Layout B e r) (C : Segment Y J Z) : Prop :=
  ∃ (a : ℕ) (h : V.Earlier J), V.n = a + 1 ∧ J.n = a ∧
    J.instructions = V.instructions ++ [.restrict a] ∧
    ∃ map : Fin e ↪ Fin (J.n + J.k),
      (∀ j, j ∈ range map ↔ j ∉ range C.retention.position) ∧
      ∀ i x, x ∈ J.field.core.realDomain →
        B.atStart (V.inputAt J h x) (L.exogenous i) = x (map i)

/-- The extra free and ordinary slots on the active augmented chart
are the reference records, in a fixed order. They are read before any
pending thickness variation, so a pending center contributes its
projected reference. Source: `05-elimination.tex:636–649,870–877,1009–1015`. -/
def References (B : Segment X I V) (refs : Fin r ↪ Fin (I.n + I.k)) : Prop :=
  ∀ j, j ∈ range refs ↔ j ∉ range B.retention.position

/-- The selected center chart before the floor is realized.
The completed history pins all equations, intermediate slots and
their actual independent calculations, including the operations
that have no entry in the structural list.
Source: `05-elimination.tex:636–649,653–659,870–877,1009–1015`. -/
structure ActiveCenter (source : RootCertificate P A) where
  physical : Endpoint source
  augmented : Endpoint source
  completed : Endpoint source
  block : Segment physical augmented completed
  pending : List (PendingStep augmented.m augmented.k)
  slot : Fin (physical.d + 1)
  multiple : ℕ
  count : ℕ
  references : Fin count ↪ Fin (augmented.n + augmented.k)
  added : References block references

/-- Retain the completed regular chart and the actual center
projection at each level of the descent. Only the subsequent
thickness powers and finite Taylor depths remain to be chosen.
Source: `05-elimination.tex:636–673,870–909,963–1016`. -/
def Segment.committed : ∀ {X I V : Endpoint source}, Segment X I V →
    Fin (X.d + 1) → List (PendingStep I.m I.k) → List (ActiveCenter source) → Prop
  | _, _, _, B, _, plan, [] =>
      ∃ (r : ℕ) (L : Layout B 0 r), L.Regular ∧ L.consumes ∧
        (plan = [] ∨ plan = [.thickness])
  | _, _, V, B, i, plan, center :: lower =>
      ∃ (e r : ℕ) (L : Layout B e r), L.Regular ∧ L.consumes ∧
        L.centerRecords center.block ∧
        V.DerivativeCenter center.augmented (B.retention.slot i).val
          (center.block.retention.slot center.slot)
          center.multiple ∧
        center.block.committed center.slot center.pending lower ∧
        HEq plan (PendingStep.thickness :: PendingStep.reorder 0 ::
          (center.block.shape.map PendingStep.active ++
            center.pending.map PendingStep.underThickness))

/-- The order, signs and scaling vectors of previously completed
changes are transported through zero insertion. The additional
ordinary inputs precede the old coordinates.
Source: `05-elimination.tex:254–262,653–673,970–982`. -/
def Shape.extended (node : Fin I.m ↪o Fin J.m) (free : Fin I.k ↪o Fin J.k) :
    Shape I.m I.k → Shape J.m J.k → Prop
  | .block _ u, .block _ u' => HEq u u'
  | .regular _ u v, .regular _ u' v' => u = u' ∧ v = v'
  | .affine (n := n) b c L, .affine (n := l) b' c' L' =>
      ∃ σ : Fin n ↪ Fin l,
        (∀ i, (σ i).val = (l - n) + i.val) ∧ RetainedAffine σ b c L b' c' L'
  | .thickness _ u γ a, .thickness _ u' γ' a' =>
      u = u' ∧ extendScaleCoefficient node γ = γ' ∧ a = a'
  | .scaling _ u γ l, .scaling _ u' γ' l' =>
      u = u' ∧ extendScaleCoefficient node γ = γ' ∧ l = l'
  | .scaling _ u γ _, .thickness _ u' γ' a' =>
      u = u' ∧ extendScaleCoefficient node γ = γ' ∧ a' = 1
  | .promotion _ p, .promotion _ p' =>
      p.retains p' free ∧ extendScaleCoefficient node p.exponent = p'.exponent
  | _, _ => False

/-- Only the prescribed new thickness, its permutation and the
previously chosen active changes may occur in the pending suffix.
Source: `05-elimination.tex:870–909,970–982`. -/
def PendingStep.permits (p : Retention I J) (w : StageWidth J) :
    PendingStep I.m I.k → Shape J.m J.k → Prop
  | .thickness, .thickness _ _ γ _ => γ = w.exponent
  | .reorder outer, .affine b c L => rotation outer b c L
  | .active a, b => Shape.extended (I := I) (J := J) p.node p.free a b
  | _, _ => False

#print axioms Layout.consumes
#print axioms Segment.committed
#print axioms PendingStep.permits

end Hilbert16.CleanRoom
