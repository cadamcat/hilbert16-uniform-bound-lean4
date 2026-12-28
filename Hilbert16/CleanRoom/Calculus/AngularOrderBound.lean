import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.AskedAllBands
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # One ceiling of the angles for every bound of the orders

The orders and the derivative words of a request are fixed before its angles, and later requests keep them. A ceiling
of the retained angles is therefore asked for each bound of the orders and of the lengths of the words, together with
a bound of the orders of the working requests which answer, fixed before the ceiling; the working request keeps the
backstep of the request. Below a bound the requests which keep the labels of a given one have only finitely many words
and orders, so ceilings and bounds fixed after the words and orders give one positive minimum and one maximum.
Source: `03-separation.tex:91–98,132–141`; `04-calculus.tex:34–77,103–109,128–134,223–231,417–429,494–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The orders and the lengths of the derivative words of a request are at most a bound. -/
def _root_.Hilbert16.Blueprint.PacketRequest.OrdersBelow (R : PacketRequest m n k b) (T : ℕ) : Prop :=
  R.jetOrder ≤ T ∧ R.taylorOrder ≤ T ∧ ∀ word ∈ R.derivatives, word.length ≤ T

/-- Two requests which keep the labels of one request and have the same words and orders agree before the ceiling. -/
theorem KeepsLabels.sameBeforeCeiling {R A B : PacketRequest m n k b} (a : KeepsLabels R A) (c : KeepsLabels R B)
    (words : B.derivatives = A.derivatives) (jet : B.jetOrder = A.jetOrder) (taylor : B.taylorOrder = A.taylorOrder) :
    A.SameBeforeCeiling B :=
  ⟨c.1.trans a.1.symm, c.2.1.trans a.2.1.symm, c.2.2.1.trans a.2.2.1.symm, words,
    c.2.2.2.2.1.trans a.2.2.2.2.1.symm, c.2.2.2.2.2.1.trans a.2.2.2.2.2.1.symm, jet, taylor,
    c.2.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.2.1.symm, c.2.2.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.2.2.1.symm,
    c.2.2.2.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.2.2.2.1.symm,
    c.2.2.2.2.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.2.2.2.2.1.symm,
    c.2.2.2.2.2.2.2.2.2.2.2.2.trans a.2.2.2.2.2.2.2.2.2.2.2.2.symm⟩

/-- The finitely many words and orders below a bound. -/
def ordersBelowData (T : ℕ) : Finset (Finset (List (ComplexDerivativeSlot (n + k))) × ℕ × ℕ) :=
  (Hilbert16.OrdinaryPacketPackages.wordsUpTo (n := n) (k := k) T).powerset ×ˢ
    (Finset.range (T + 1) ×ˢ Finset.range (T + 1))

theorem mem_ordersBelowData {R : PacketRequest m n k b} {T : ℕ} (h : R.OrdersBelow T) :
    (R.derivatives, R.jetOrder, R.taylorOrder) ∈ ordersBelowData (n := n) (k := k) T := by
  refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun word hw =>
    Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr (h.2.2 word hw), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.1), Finset.mem_range.mpr (Nat.lt_succ_of_le h.2.1)⟩⟩

/-- One bound of the orders and of the lengths of the derivative words of a request. -/
def _root_.Hilbert16.Blueprint.PacketRequest.orderBound (R : PacketRequest m n k b) : ℕ :=
  max R.jetOrder (max R.taylorOrder (R.derivatives.sup List.length))

theorem _root_.Hilbert16.Blueprint.PacketRequest.ordersBelow_orderBound (R : PacketRequest m n k b) :
    R.OrdersBelow R.orderBound :=
  ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
    fun _ hw => (Finset.le_sup (f := List.length) hw).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- A request whose labels are kept by another with its orders below a bound has its orders below the bound. -/
theorem KeepsLabels.ordersBelow {R R' : PacketRequest m n k b} (h : KeepsLabels R R') {T : ℕ} (below : R'.OrdersBelow T) :
    R.OrdersBelow T :=
  ⟨h.2.2.2.2.2.2.1.trans below.1, h.2.2.2.2.2.2.2.1.trans below.2.1, fun word hw => below.2.2 word (h.2.2.2.1 hw)⟩

/-- A request without retained joins asks no gap transition. -/
theorem gapTransitionsAtJoins_of_empty {R : PacketRequest m n k b} (h : R.retainedJoins = ∅) :
    GapTransitionsAtJoins R := by
  intro sign j hj
  rw [h] at hj
  exact absurd hj (Finset.notMem_empty j)

/-- Every band lies after the retained joins of a request without retained joins. -/
theorem afterJoins_of_empty {R : PacketRequest m n k b} (h : R.retainedJoins = ∅) (j : Fin m) : R.AfterJoins j := by
  intro q hq
  rw [h] at hq
  exact absurd hq (Finset.notMem_empty q)

/-- A property of the requests which agree before the ceiling, asked with a bound and below a ceiling fixed after the
words and orders of each request which keeps the labels of a given one, holds with one bound and below one ceiling for
every bound of the orders, when a larger bound keeps the property. -/
theorem ceiling_upTo {R : PacketRequest m n k b} (Φ : ℕ → PacketRequest m n k b → Prop)
    (mono : ∀ a a' R', a ≤ a' → Φ a R' → Φ a' R')
    (ceilings : ∀ words : PacketRequest m n k b, KeepsLabels R words → ∃ bound : ℕ, ∃ ceiling : Fin m → ℝ,
      (∀ j, 0 < ceiling j) ∧ ∀ R' : PacketRequest m n k b, words.SameBeforeCeiling R' →
        (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) → Φ bound R') (T : ℕ) :
    ∃ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ R' : PacketRequest m n k b, KeepsLabels R R' → R'.OrdersBelow T →
        (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) → Φ bound R' := by
  classical
  let data := ordersBelowData (n := n) (k := k) T
  let Rep (x : Finset (List (ComplexDerivativeSlot (n + k))) × ℕ × ℕ) : Prop :=
    ∃ words : PacketRequest m n k b, KeepsLabels R words ∧ (words.derivatives, words.jetOrder, words.taylorOrder) = x
  let c (x : Finset (List (ComplexDerivativeSlot (n + k))) × ℕ × ℕ) : Fin m → ℝ :=
    if h : Rep x then (ceilings h.choose h.choose_spec.1).choose_spec.choose else fun _ => 1
  let d (x : Finset (List (ComplexDerivativeSlot (n + k))) × ℕ × ℕ) : ℕ :=
    if h : Rep x then (ceilings h.choose h.choose_spec.1).choose else 0
  have c0 (x) (j : Fin m) : 0 < c x j := by
    by_cases h : Rep x
    · simp only [c, dif_pos h]
      exact (ceilings h.choose h.choose_spec.1).choose_spec.choose_spec.1 j
    · simp only [c, dif_neg h]
      exact one_pos
  have nonempty : data.Nonempty :=
    ⟨(∅, 0, 0), Finset.mem_product.mpr ⟨Finset.empty_mem_powerset _, Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_pos _), Finset.mem_range.mpr (Nat.succ_pos _)⟩⟩⟩
  refine ⟨data.sup d, fun j => data.inf' nonempty fun x => c x j,
    fun j => (Finset.lt_inf'_iff nonempty).mpr fun x _ => c0 x j, fun R' keeps below small => ?_⟩
  set x := (R'.derivatives, R'.jetOrder, R'.taylorOrder) with hx
  have mem : x ∈ data := mem_ordersBelowData below
  have rep : Rep x := ⟨R', keeps, rfl⟩
  have same := rep.choose_spec.2
  have alike : rep.choose.SameBeforeCeiling R' :=
    KeepsLabels.sameBeforeCeiling rep.choose_spec.1 keeps (congrArg Prod.fst same).symm
      (congrArg (fun p => p.2.1) same).symm (congrArg (fun p => p.2.2) same).symm
  have cx : c x = (ceilings rep.choose rep.choose_spec.1).choose_spec.choose := by simp only [c, dif_pos rep]
  have dx : d x = (ceilings rep.choose rep.choose_spec.1).choose := by simp only [d, dif_pos rep]
  have held := (ceilings rep.choose rep.choose_spec.1).choose_spec.choose_spec.2 R' alike fun j hj => by
    rw [← cx]
    exact (small j hj).trans (Finset.inf'_le _ mem)
  refine mono _ _ R' ?_ held
  rw [← dx]
  exact Finset.le_sup mem

/-- A working request has its orders at most a bound, a backstep at least that of the request it answers, and at the
retained joins of that request at least a quarter of its angles: the selected joins are kept, and the frame halves every
angle. Source: `03-separation.tex:142–147,1211–1218`; `04-calculus.tex:40–43`. -/
def _root_.Hilbert16.Blueprint.PacketRequest.WorkingBelow (W R : PacketRequest m n k b) (bound : ℕ) : Prop :=
  W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ R.backstep ≤ W.backstep ∧
    ∀ j ∈ R.retainedJoins, R.maximumJoinEpsilon j / 4 ≤ W.maximumJoinEpsilon j

theorem _root_.Hilbert16.Blueprint.PacketRequest.WorkingBelow.mono {W R : PacketRequest m n k b} {a a' : ℕ}
    (le : a ≤ a') (h : W.WorkingBelow R a) : W.WorkingBelow R a' :=
  ⟨h.1.trans le, h.2.1.trans le, h.2.2⟩

/-- The request without retained joins and with its angles lowered below a positive ceiling. -/
def _root_.Hilbert16.Blueprint.PacketRequest.lowered (R : PacketRequest m n k b) (ceiling : Fin m → ℝ)
    (positive : ∀ j, 0 < ceiling j) : PacketRequest m n k b :=
  { R with
    retainedJoins := ∅
    maximumJoinEpsilon := fun j => min (R.maximumJoinEpsilon j) (ceiling j)
    maximumJoinEpsilon_positive := fun j => lt_min (R.maximumJoinEpsilon_positive j) (positive j) }

/-- The request without retained joins. -/
def _root_.Hilbert16.Blueprint.PacketRequest.withoutJoins (R : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with retainedJoins := ∅ }

/-- The lowered request keeps the labels of the request without retained joins. -/
theorem _root_.Hilbert16.Blueprint.PacketRequest.lowered_keeps (R : PacketRequest m n k b) (ceiling : Fin m → ℝ)
    (positive : ∀ j, 0 < ceiling j) : KeepsLabels R.withoutJoins (R.lowered ceiling positive) :=
  ⟨rfl, rfl, rfl, fun _ h => h, rfl, rfl, le_rfl, le_rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A request which keeps the labels of another, lowered, keeps the labels of the other without retained joins. -/
theorem KeepsLabels.lowered {R₀ R : PacketRequest m n k b} (h : KeepsLabels R₀ R) (ceiling : Fin m → ℝ)
    (positive : ∀ j, 0 < ceiling j) : KeepsLabels R₀.withoutJoins (R.lowered ceiling positive) := by
  obtain ⟨l, _, u, d, t, nz, j, ta, a, s, c, o, odr⟩ := h
  exact ⟨l, rfl, u, d, t, nz, j, ta, a, s, c, o, odr⟩

/-- The angular estimates below one ceiling for every bound of the orders: for each request and each bound, one bound
of the orders of the working requests and one ceiling are fixed, and every request which keeps the labels, has its
orders and words below the bound, its retained angles below the ceiling and a gap transition at every retained join is
answered at a working request with orders below the second bound and the backstep of the request.
Source: `03-separation.tex:91–98,132–141`; `04-calculus.tex:40–77,103–109,128–134,197–205,417–429,494–605`. -/
def TargetAngularEstimatesUpTo (C : PacketCore Tag F n b) (datum : PacketData C)
    (continuation : RoomComplexPathSupply C datum) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → ∀ T : ℕ,
    ∃ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, KeepsLabels request request' → request'.OrdersBelow T →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        GapTransitionsAtJoins request' →
        ∃ (demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C request'),
          (datum.plan prepared).working.WorkingBelow request' bound ∧
            TargetAngularAnswerAll C datum continuation mark request' demand prepared cut

/-- The angular estimates keep one room and one ceiling for every bound of the orders: for each request and each bound
of the orders, a room, one bound of the orders of the working requests and one ceiling are fixed; and every request
which keeps the labels, has its orders and words below the bound, its retained angles below the ceiling and a gap
transition at every retained join is answered at a working request whose larger box contains the room, with orders
below the second bound and the backstep of the request. The room comes after the words and orders.
Source: `03-separation.tex:91–98,132–141`; `04-calculus.tex:34–77,103–109,128–134,223–231,417–429,494–605`. -/
def TargetAngularRoomsUpTo (C : PacketCore Tag F n b) (datum : PacketData C)
    (continuation : RoomComplexPathSupply C datum) (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) : Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → ∀ T : ℕ,
    ∃ room : Set (ComplexSpace n), IsOpen room ∧ Blueprint.complexify b ∈ room ∧
    ∃ bound : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, KeepsLabels request request' → request'.OrdersBelow T →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        GapTransitionsAtJoins request' →
        ∃ (demand prepared : PacketRequest m n k b) (cut : CleanupTruncations C request'),
          room ⊆ (datum.plan prepared).working.ordinary.larger ∧
            (datum.plan prepared).working.WorkingBelow request' bound ∧
            TargetAngularAnswerAll C datum continuation mark request' demand prepared cut

/-- The estimates with one room are estimates below one ceiling for every bound. -/
theorem TargetAngularRoomsUpTo.estimates {C : PacketCore Tag F n b} {datum : PacketData C}
    {continuation : RoomComplexPathSupply C datum} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
    (h : TargetAngularRoomsUpTo C datum continuation mark) : TargetAngularEstimatesUpTo C datum continuation mark := by
  intro request germ T
  obtain ⟨_, _, _, bound, ceiling, positive, answer⟩ := h request germ T
  refine ⟨bound, ceiling, positive, fun request' keeps below small gaps => ?_⟩
  obtain ⟨demand, prepared, cut, _, working, held⟩ := answer request' keeps below small gaps
  exact ⟨demand, prepared, cut, working, held⟩

#print axioms KeepsLabels.sameBeforeCeiling
#print axioms ceiling_upTo
#print axioms TargetAngularRoomsUpTo.estimates
#print axioms PacketRequest.ordersBelow_orderBound
#print axioms KeepsLabels.ordersBelow
#print axioms gapTransitionsAtJoins_of_empty
#print axioms afterJoins_of_empty
#print axioms PacketRequest.lowered_keeps
#print axioms KeepsLabels.lowered

end Hilbert16.CleanRoom
