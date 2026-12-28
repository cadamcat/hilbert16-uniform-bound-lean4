import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # A common ordinary room over a bounded range of Taylor orders

Each allowed order supplies a room and an angle ceiling. A finite
calculation can choose their common room before its test strips.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,223–241,663–694,795–869`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {J jetOrder bound : ℕ}
  {power : ℝ} {depth : RayDepth K}

/-- Increase the required reading order and restrict the ordinary
room of a window service. The working class and physical lead are
preserved. -/
theorem WindowServesRoomsWith.restrict_room_raise_jets {near near' : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {small large : ℕ}
    (service : WindowServesRoomsWith K mark J power near depth small W)
    (room : near' ⊆ near) (jets : small ≤ large) :
    WindowServesRoomsWith K mark J power near' depth large W := by
  obtain ⟨lead, lead0, paid⟩ := service
  refine ⟨lead, lead0, fun W' same below => ?_⟩
  obtain ⟨side, read⟩ := paid W' same below
  refine ⟨side, ?_⟩
  intro n₁ b₁ R₁ ι A sides joins hj ht angular explicit inner low powers near'' trial fit larger starts
  exact read A sides joins (jets.trans hj) (jets.trans ht) angular explicit inner low powers trial
    (fit.trans room) larger starts

/-- A finite range of Taylor orders shares an ordinary room and a positive
angle ceiling, with the original depth and the leads of the requests. -/
theorem exists_windowServesThroughOrders
    (perOrder : ∀ order : ℕ, ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)),
      (∀ j, 0 < cap j) ∧ RealNeighbourhood K near ∧ WindowBackgroundsIn K near J ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder = order →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) → ∃ jets : ℕ,
          WindowServesRoomsWith K mark J power near depth jets Q) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)),
      (∀ j, 0 < cap j) ∧ RealNeighbourhood K near ∧ WindowBackgroundsIn K near J ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) → ∃ jets : ℕ,
          WindowServesRoomsWith K mark J power near depth jets Q := by
  classical
  choose ceilings rooms positive localRoom backgrounds serve using fun order : Fin (bound + 1) =>
    perOrder order.val
  let cap (j : Fin m) : ℝ := Finset.univ.inf' Finset.univ_nonempty fun order => ceilings order j
  let near : Set (ComplexSpace n) := ⋂ order, rooms order
  have roomSubset (order : Fin (bound + 1)) : near ⊆ rooms order := iInter_subset rooms order
  let base : Fin (bound + 1) := ⟨0, Nat.succ_pos bound⟩
  refine ⟨cap, near, fun j => (Finset.lt_inf'_iff _).2 fun order _ => positive order j,
    ⟨isOpen_iInter_of_finite fun order => (localRoom order).opened,
      mem_iInter.mpr fun order => (localRoom order).contains,
      fun x hx => (localRoom base).real x (roomSubset base hx)⟩, ?_, ?_⟩
  · obtain ⟨jets, paid⟩ := backgrounds base
    exact ⟨jets, fun A hj ht tuned O box compact fit range slow =>
      paid A hj ht tuned O box compact (fit.trans (roomSubset base)) range slow⟩
  · intro Q jet taylor capped
    let order : Fin (bound + 1) := ⟨Q.taylorOrder, Nat.lt_succ_of_le taylor⟩
    have angles (j : Fin m) : Q.maximumJoinEpsilon j ≤ ceilings order j :=
      (capped j).trans (Finset.inf'_le (s := Finset.univ) (fun d => ceilings d j) (Finset.mem_univ order))
    obtain ⟨jets, lead, lead0, paid⟩ := serve order Q jet rfl angles
    refine ⟨jets, lead, lead0, fun W' same below => ?_⟩
    obtain ⟨side, serve'⟩ := paid W' same below
    refine ⟨side, ?_⟩
    intro n₁ b₁ R₁ ι A sides joins hj ht angular explicit inner low powers near' trial fit larger starts
    exact serve' A sides joins hj ht angular explicit inner low powers trial (fit.trans (roomSubset order)) larger starts


/-- At bounded orders, a fixed jet bound for each Taylor order gives
one bound for the window services of the request class at each
admitted power. -/
private theorem exists_windowServesThroughOrders_forPowers_fin (admitted : ℝ → Prop)
    (perOrder : ∀ order : Fin (bound + 1), ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ),
      (∀ j, 0 < cap j) ∧ RealNeighbourhood K near ∧ WindowBackgroundsIn K near J ∧
      ∀ p : ℝ, admitted p → ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder = order.val →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith K mark J p near depth jets Q) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ),
      (∀ j, 0 < cap j) ∧ RealNeighbourhood K near ∧ WindowBackgroundsIn K near J ∧
      ∀ p : ℝ, admitted p → ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith K mark J p near depth jets Q := by
  classical
  choose ceilings rooms orders positive localRoom backgrounds serve using perOrder
  let cap (j : Fin m) : ℝ := Finset.univ.inf' Finset.univ_nonempty fun order => ceilings order j
  let near : Set (ComplexSpace n) := ⋂ order, rooms order
  let jets := Finset.univ.sup orders
  have roomSubset (order : Fin (bound + 1)) : near ⊆ rooms order := iInter_subset rooms order
  let base : Fin (bound + 1) := ⟨0, Nat.succ_pos bound⟩
  refine ⟨cap, near, jets, fun j => (Finset.lt_inf'_iff _).2 fun order _ => positive order j,
    ⟨isOpen_iInter_of_finite fun order => (localRoom order).opened,
      mem_iInter.mpr fun order => (localRoom order).contains,
      fun x hx => (localRoom base).real x (roomSubset base hx)⟩, ?_, ?_⟩
  · obtain ⟨order, paid⟩ := backgrounds base
    exact ⟨order, fun A hj ht tuned O box compact fit range slow =>
      paid A hj ht tuned O box compact (fit.trans (roomSubset base)) range slow⟩
  · intro p admittedPower Q jet taylor capped
    let order : Fin (bound + 1) := ⟨Q.taylorOrder, Nat.lt_succ_of_le taylor⟩
    have angles (j : Fin m) : Q.maximumJoinEpsilon j ≤ ceilings order j :=
      (capped j).trans (Finset.inf'_le (s := Finset.univ) (fun d => ceilings d j) (Finset.mem_univ order))
    exact (serve order p admittedPower Q jet rfl angles).restrict_room_raise_jets (roomSubset order)
      (Finset.le_sup (f := orders) (Finset.mem_univ order))

/-- Uniform window service over bounded orders and admitted powers. -/
theorem exists_windowServesThroughOrders_forPowers (admitted : ℝ → Prop)
    (perOrder : ∀ order : ℕ, ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ),
      (∀ j, 0 < cap j) ∧ RealNeighbourhood K near ∧ WindowBackgroundsIn K near J ∧
      ∀ p : ℝ, admitted p → ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder = order →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith K mark J p near depth jets Q) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ),
      (∀ j, 0 < cap j) ∧ RealNeighbourhood K near ∧ WindowBackgroundsIn K near J ∧
      ∀ p : ℝ, admitted p → ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith K mark J p near depth jets Q := by
  exact exists_windowServesThroughOrders_forPowers_fin admitted fun order => perOrder order.val

/-- At bounded orders, a fixed jet bound for each Taylor order gives
one bound for all the window services of the request class. -/
theorem exists_windowServesThroughOrders_atUniformJets
    (perOrder : ∀ order : ℕ, ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ),
      (∀ j, 0 < cap j) ∧ RealNeighbourhood K near ∧ WindowBackgroundsIn K near J ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder = order →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith K mark J power near depth jets Q) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ),
      (∀ j, 0 < cap j) ∧ RealNeighbourhood K near ∧ WindowBackgroundsIn K near J ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith K mark J power near depth jets Q := by
  obtain ⟨cap, near, jets, positive, room, backgrounds, serve⟩ :=
    exists_windowServesThroughOrders_forPowers (admitted := fun p => p = power) (depth := depth)
      (jetOrder := jetOrder) (bound := bound) fun order => by
        obtain ⟨cap, near, jets, positive, room, backgrounds, read⟩ := perOrder order
        exact ⟨cap, near, jets, positive, room, backgrounds, fun _ same => same.symm ▸ read⟩
  exact ⟨cap, near, jets, positive, room, backgrounds, serve power rfl⟩

/-- Uniform window service from the finite class of Taylor orders. -/
theorem exists_windowServesThroughOrders_withUniformJets
    (perOrder : ∀ order : Fin (bound + 1), ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ),
      (∀ j, 0 < cap j) ∧ RealNeighbourhood K near ∧ WindowBackgroundsIn K near J ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder = order.val →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith K mark J power near depth jets Q) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace n)) (jets : ℕ),
      (∀ j, 0 < cap j) ∧ RealNeighbourhood K near ∧ WindowBackgroundsIn K near J ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ jetOrder → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ cap j) →
          WindowServesRoomsWith K mark J power near depth jets Q := by
  obtain ⟨cap, near, jets, positive, room, backgrounds, serve⟩ :=
    exists_windowServesThroughOrders_forPowers_fin (admitted := fun p => p = power) (depth := depth)
      (jetOrder := jetOrder) (bound := bound) fun order => by
        obtain ⟨cap, near, jets, positive, room, backgrounds, read⟩ := perOrder order
        exact ⟨cap, near, jets, positive, room, backgrounds, fun _ same => same.symm ▸ read⟩
  exact ⟨cap, near, jets, positive, room, backgrounds, serve power rfl⟩

#print axioms exists_windowServesThroughOrders_withUniformJets
#print axioms exists_windowServesThroughOrders_forPowers
#print axioms WindowServesRoomsWith.restrict_room_raise_jets
#print axioms exists_windowServesThroughOrders_atUniformJets
#print axioms exists_windowServesThroughOrders

end Hilbert16.CleanRoom.JointGrowth
