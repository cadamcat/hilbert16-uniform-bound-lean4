import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.SuccessorFamilies
/-! # Certified successors with nested rooms, from the rebase with nested rooms

The rebase with nested rooms of a datum (`PacketRebaseRooms`, the clause `RebaseWithRoomInclusions` of the frame texts
at the datum's availability, rate, growth bound and certificate, with the rooms tracked): every certified family
rebased to a later request whose larger box holds the values of its tests on their rooms has, for every large common
shift, a certified successor whose angular rooms lie in those of the family. Keeping the ordinary room, the values
hypothesis is the range of the rooms of the tests, and the rebased request is the request itself; so the certified
successor families of the datum have their rooms in those of their sources (`PacketSuccessorRooms`), and dropping that
conjunct gives the successor clause of the datum.
Source: `03-separation.tex:91–112,1211–1287,1335–1354`; `04-calculus.tex:288–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The rebase with nested rooms of a datum: the clause `RebaseWithRoomInclusions` of the frame texts at the datum's
availability, rate, growth bound and certificate, with the rooms tracked. -/
def PacketRebaseRooms (D : PacketData C) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : ControlledHistoryFamily D R),
    D.uniform_forward_anchors.certified R S →
    ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' →
    (∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger) →
    OrdinaryRoomFits C (R.withRoom R'.ordinary) R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧
      OrdinaryRoomFits C (R.withRoom R'.ordinary) R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : ControlledHistoryFamily D R'',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R'' S' ∧
        S'.GrowthAt R' D.uniform_forward_anchors.growthBound ∧
        (True → ∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain)

/-- Certified successor families with nested rooms: the successor clause of the datum (a later request keeping the
ordinary room and fitting it) whose successor families have their angular rooms inside those of their source, at every
abscissa. -/
def PacketSuccessorRooms (D : PacketData C) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : ControlledHistoryFamily D R), D.uniform_forward_anchors.certified R S →
    ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → R'.ordinary = R.ordinary →
    OrdinaryRoomFits C R R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧ OrdinaryRoomFits C R R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : ControlledHistoryFamily D R'',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R'' S' ∧
        ∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain

/-- A request with its own ordinary room is itself. -/
theorem withRoom_of_ordinary_eq {R R' : PacketRequest m n k b} (h : R'.ordinary = R.ordinary) :
    R.withRoom R'.ordinary = R := by
  rw [h]
  rfl

/-- The rebase with nested rooms gives the certified successor families with nested rooms. -/
theorem PacketRebaseRooms.successorRooms {D : PacketData C} (h : PacketRebaseRooms D) : PacketSuccessorRooms D := by
  intro R S hS R' hext hord hfits
  have hvals : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger := by
    intro q sign j z hz
    rw [hord]
    exact ((S.family.test q).room_ordinary_range hz).2
  have hwith : R.withRoom R'.ordinary = R := withRoom_of_ordinary_eq hord
  obtain ⟨R'', href, hext'', hfits'', hjoins, hcollar, minShift, hmin, hback, next⟩ :=
    h R S hS R' hext hvals (by rw [hwith]; exact hfits)
  refine ⟨R'', href, hext'', by rw [hwith] at hfits''; exact hfits'', hjoins, hcollar, minShift, hmin, hback,
    fun shift hshift => ?_⟩
  obtain ⟨S', hexact, hfloor, hsucc, hkept, hclock, hphase, hcert, -, hrooms⟩ := next shift hshift
  exact ⟨S', hexact, hfloor, hsucc, hkept, hclock, hphase, hcert, hrooms trivial⟩

/-- The certified successor families with nested rooms are certified successor families. -/
theorem PacketSuccessorRooms.successors {D : PacketData C} (h : PacketSuccessorRooms D) :
    PacketSuccessorFamilies D := by
  intro R S hS R' hext _held hord hfits _background
  obtain ⟨R'', href, hext'', hfits'', hjoins, hcollar, minShift, hmin, hback, next⟩ := h R S hS R' hext hord hfits
  refine ⟨R'', href, hext'', hfits'', hjoins, hcollar, minShift, hmin, hback, fun shift hshift => ?_⟩
  obtain ⟨S', hexact, hfloor, hsucc, hkept, hclock, hphase, hcert, -⟩ := next shift hshift
  exact ⟨S', hexact, hfloor, hsucc, hkept, hclock, hphase, hcert⟩

/-- Certified successors with nested rooms, whose shifts have the property `ok` on specified request pairs. -/
def PacketSuccessorRoomsWithOn (D : PacketData C) (selected : PacketRequest m n k b → PacketRequest m n k b → Prop)
    (ok : ℝ → Prop) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : ControlledHistoryFamily D R), D.uniform_forward_anchors.certified R S →
    ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → R'.ordinary = R.ordinary →
    OrdinaryRoomFits C R R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧ OrdinaryRoomFits C R R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ (selected R R' → ok minShift) ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : ControlledHistoryFamily D R'',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R'' S' ∧
        ∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain

/-- Certified successor families with nested rooms whose least shifts satisfy `ok`: the clause `PacketSuccessorRooms`
in which the least shift chosen with the successor request has the property `ok`. -/
def PacketSuccessorRoomsWith (D : PacketData C) (ok : ℝ → Prop) : Prop :=
  ∀ (R : PacketRequest m n k b) (S : ControlledHistoryFamily D R), D.uniform_forward_anchors.certified R S →
    ∀ (R' : PacketRequest m n k b), LaterRequestExtension R R' → R'.ordinary = R.ordinary →
    OrdinaryRoomFits C R R' →
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧ OrdinaryRoomFits C R R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ ok minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : ControlledHistoryFamily D R'',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R'' S' ∧
        ∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain

/-- A common least-shift bound over arbitrary later requests. Every successor must accommodate the backstep of its
later request. -/
abbrev PacketSuccessorRoomsWithin (D : PacketData C) (shiftMax : ℝ) : Prop :=
  PacketSuccessorRoomsWith D (fun s => s ≤ shiftMax)

/-- Certified successor families with nested rooms are those whose least shifts satisfy the true property. -/
theorem PacketSuccessorRooms.withTrue {D : PacketData C} (h : PacketSuccessorRooms D) :
    PacketSuccessorRoomsWith D (fun _ => True) := by
  intro R S hS R' hext hord hfits
  obtain ⟨R'', href, hext'', hfits'', hjoins, hcollar, minShift, hmin, hback, next⟩ := h R S hS R' hext hord hfits
  exact ⟨R'', href, hext'', hfits'', hjoins, hcollar, minShift, hmin, trivial, hback, next⟩

/-- Dropping the property of the least shifts gives the certified successor families with nested rooms. -/
theorem PacketSuccessorRoomsWith.rooms {D : PacketData C} {ok : ℝ → Prop} (h : PacketSuccessorRoomsWith D ok) :
    PacketSuccessorRooms D := by
  intro R S hS R' hext hord hfits
  obtain ⟨R'', href, hext'', hfits'', hjoins, hcollar, minShift, hmin, -, hback, next⟩ := h R S hS R' hext hord hfits
  exact ⟨R'', href, hext'', hfits'', hjoins, hcollar, minShift, hmin, hback, next⟩

/-- The selected root and child requests of a capped chain ask the parent's backstep.
Their working successors may use the slack paid by their shift. -/
abbrev PacketSuccessorRoomsAtSameBackstep (D : PacketData C) (ok : ℝ → Prop) : Prop :=
  PacketSuccessorRoomsWithOn D (fun R R' => R'.backstep = R.backstep) ok

theorem PacketSuccessorRooms.withTrueAtSameBackstep {D : PacketData C} (h : PacketSuccessorRooms D) :
    PacketSuccessorRoomsAtSameBackstep D (fun _ => True) := by
  intro R S hS R' hext hord hfits
  obtain ⟨R'', href, hext'', hfits'', hjoins, hcollar, minShift, hmin, hback, next⟩ := h R S hS R' hext hord hfits
  exact ⟨R'', href, hext'', hfits'', hjoins, hcollar, minShift, hmin, fun _ => trivial, hback, next⟩

theorem PacketSuccessorRoomsWithOn.rooms {D : PacketData C}
    {selected : PacketRequest m n k b → PacketRequest m n k b → Prop} {ok : ℝ → Prop}
    (h : PacketSuccessorRoomsWithOn D selected ok) : PacketSuccessorRooms D := by
  intro R S hS R' hext hord hfits
  obtain ⟨R'', href, hext'', hfits'', hjoins, hcollar, minShift, hmin, -, hback, next⟩ := h R S hS R' hext hord hfits
  exact ⟨R'', href, hext'', hfits'', hjoins, hcollar, minShift, hmin, hback, next⟩

#print axioms PacketRebaseRooms
#print axioms PacketSuccessorRooms
#print axioms withRoom_of_ordinary_eq
#print axioms PacketRebaseRooms.successorRooms
#print axioms PacketSuccessorRooms.successors
#print axioms PacketSuccessorRoomsWith
#print axioms PacketSuccessorRooms.withTrue
#print axioms PacketSuccessorRoomsWith.rooms
#print axioms PacketSuccessorRoomsWithOn.rooms
#print axioms PacketSuccessorRooms.withTrueAtSameBackstep

end Hilbert16.CleanRoom
