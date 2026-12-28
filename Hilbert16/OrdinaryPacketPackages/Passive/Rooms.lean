import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Ordinary rooms under a passive ordinary extension

The original half-slack tube around the closed smaller set supplies a uniform
passive fiber radius. Planning requests use a separate fixed homothetic
shrink of the original smaller slice, with a buffer chosen after its sets.
The working room is cut from the new room, an old room and a passive ball.
Source: 04-calculus.tex:46–77 (finite nested ordinary boxes with slack),
1089–1144 (passive inputs held fixed).
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter Metric
open scoped Topology
open Hilbert16.Blueprint

variable {n q : ℕ}

/-- The axioms of an ordinary room for given sets and slack, including compact
closure of both nested sets. Source: 04-calculus.tex:46–58. -/
def RoomFacts {N : ℕ} (b : Space N) (S L : Set (ComplexSpace N)) (s : ℝ) : Prop :=
  IsOpen S ∧ IsOpen L ∧ Convex ℝ S ∧ Convex ℝ L ∧ (fun j => (b j : ℂ)) ∈ S ∧
    IsCompact (closure S) ∧ closure S ⊆ L ∧ 0 < s ∧ (∀ x ∈ closure S, ball x s ⊆ L) ∧ IsCompact (closure L)

/-- An ordinary room from its sets, slack and axioms. -/
def roomOfFacts {N : ℕ} {b : Space N} (S L : Set (ComplexSpace N)) (s : ℝ)
    (h : RoomFacts b S L s) : OrdinaryRoom N b where
  smaller := S
  larger := L
  smaller_open := h.1
  larger_open := h.2.1
  smaller_convex := h.2.2.1
  larger_convex := h.2.2.2.1
  contains_germ := h.2.2.2.2.1
  compact_closure := h.2.2.2.2.2.1
  closure_inside := h.2.2.2.2.2.2.1
  slack := s
  slack_positive := h.2.2.2.2.2.2.2.1
  slack_ball := h.2.2.2.2.2.2.2.2.1
  larger_compact_closure := h.2.2.2.2.2.2.2.2.2

/-- Old complex ordinary coordinates with the passive base values inserted. -/
def passiveInsertC (r : Space q) (t : ComplexSpace n) : ComplexSpace (n + q) :=
  Fin.append t (fun j => (r j : ℂ))

/-- The passive coordinates of an extended complex ordinary point. -/
def passivePartC (x : ComplexSpace (n + q)) : ComplexSpace q :=
  fun j => x (Fin.natAdd n j)

/-- The smaller set of a pushed room: the slice at the passive base value. -/
def passivePushSmaller {b : Space n} (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    Set (ComplexSpace n) :=
  passiveInsertC r ⁻¹' O.smaller

/-- The larger set of a pushed room: the slice of the half-slack thickening of
the closed smaller set. -/
def passivePushLarger {b : Space n} (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    Set (ComplexSpace n) :=
  {t | ∃ x ∈ closure O.smaller, dist (passiveInsertC r t) x < O.slack / 2}

/-- The working-room smaller set: points of the new smaller set over the old
working smaller set, with passive coordinates within one eighth slack of `r`. -/
def passiveWorkingSmaller {b : Space n} (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r))
    (W : OrdinaryRoom n b) : Set (ComplexSpace (n + q)) :=
  {x | x ∈ O.smaller ∧ passiveOrdinaryProjection (𝕜 := ℂ) n q x ∈ W.smaller ∧
    dist (passivePartC x) (fun j => (r j : ℂ)) < O.slack / 8}

/-- The working-room larger set: points of the new larger set over the old
working larger set, with passive coordinates within half the slack of `r`. -/
def passiveWorkingLarger {b : Space n} (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r))
    (W : OrdinaryRoom n b) : Set (ComplexSpace (n + q)) :=
  {x | x ∈ O.larger ∧ passiveOrdinaryProjection (𝕜 := ℂ) n q x ∈ W.larger ∧
    dist (passivePartC x) (fun j => (r j : ℂ)) < O.slack / 2}

/-- The room axioms of the auxiliary tube, and the passive thickness of its larger
set: an old point of it, with any passive values within half the slack of `r`,
lies in the new larger set. -/
def PassivePushRoomFacts {b : Space n} (r : Space q) (O : OrdinaryRoom (n + q) (Fin.append b r)) :
    Prop :=
  RoomFacts b (passivePushSmaller r O) (passivePushLarger r O) (O.slack / 4) ∧
  ∀ t ∈ passivePushLarger r O, ∀ s : ComplexSpace q,
    dist s (fun j => (r j : ℂ)) < O.slack / 2 → Fin.append t s ∈ O.larger

/-- The room axioms of the working room over any old room, and membership of an
old point of the old larger set (inside the pushed larger set) with passive
values within half the slack in the working larger set. -/
def PassiveWorkingRoomFacts {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) : Prop :=
  (∀ W : OrdinaryRoom n b,
    RoomFacts (Fin.append b r) (passiveWorkingSmaller r O W) (passiveWorkingLarger r O W)
      (min W.slack (O.slack / 4))) ∧
  ∀ W : OrdinaryRoom n b, W.larger ⊆ passivePushLarger r O →
    ∀ t ∈ W.larger, ∀ s : ComplexSpace q, dist s (fun j => (r j : ℂ)) < O.slack / 2 →
      Fin.append t s ∈ passiveWorkingLarger r O W

end Hilbert16.OrdinaryPacketPackages
