import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Rooms cut on the left at a later start

A geometry whose rooms are cut on the left at a later start, with every other datum retained, and a
packet test moved to a later working anchor with its rooms beginning exactly at the new cut. -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The geometry with every room cut on the left at `s`; every other datum is retained. -/
def AngularGeometry.restrictStart (G : AngularGeometry P) (s : ℝ) (h : G.commonStart ≤ s) :
    AngularGeometry P :=
  restrictAngularGeometry G s h

theorem AngularGeometry.restrictStart_commonStart (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) : (G.restrictStart s h).commonStart = s := rfl

theorem AngularGeometry.restrictStart_determination (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) : (G.restrictStart s h).determination = G.determination := rfl

theorem AngularGeometry.restrictStart_sideDefining (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) : (G.restrictStart s h).sideDefining = G.sideDefining := rfl

theorem AngularGeometry.restrictStart_sideWeight (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) : (G.restrictStart s h).sideWeight = G.sideWeight := rfl

theorem AngularGeometry.restrictStart_sidePower (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) : (G.restrictStart s h).sidePower = G.sidePower := rfl

theorem AngularGeometry.restrictStart_epsilon (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) : (G.restrictStart s h).epsilon = G.epsilon := rfl

theorem AngularGeometry.restrictStart_constant (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) : (G.restrictStart s h).constant = G.constant := rfl

theorem AngularGeometry.restrictStart_error (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) : (G.restrictStart s h).error = G.error := rfl

theorem AngularGeometry.restrictStart_jetOrder (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) : (G.restrictStart s h).jetOrder = G.jetOrder := rfl

theorem AngularGeometry.restrictStart_polylogPower (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) : (G.restrictStart s h).polylogPower = G.polylogPower := rfl

theorem AngularGeometry.restrictStart_bufferPower (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) : (G.restrictStart s h).bufferPower = G.bufferPower := rfl

/-- Restricting twice is restricting once at the later start. -/
theorem AngularGeometry.restrictStart_restrictStart (G : AngularGeometry P) (s t : ℝ)
    (h : G.commonStart ≤ s) (h' : (G.restrictStart s h).commonStart ≤ t) :
    (G.restrictStart s h).restrictStart t h' = G.restrictStart t (h.trans h') := rfl

theorem AngularGeometry.restrictStart_rooms (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) (sign : Bool) (j : Fin m) :
    ((G.restrictStart s h).room sign j).start = s ∧
      ((G.restrictStart s h).room sign j).lower = (G.room sign j).lower ∧
      ((G.restrictStart s h).room sign j).good = (G.room sign j).good ∧
      ((G.restrictStart s h).room sign j).side = (G.room sign j).side ∧
      ((G.restrictStart s h).room sign j).upper = (G.room sign j).upper ∧
      ((G.restrictStart s h).room sign j).collarWidth = (G.room sign j).collarWidth ∧
      ((G.restrictStart s h).room sign j).sideWidth = (G.room sign j).sideWidth :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem AngularGeometry.restrictStart_domain (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) (sign : Bool) (j : Fin m) :
    ((G.restrictStart s h).room sign j).domain = (G.room sign j).domain ∩ {z | s < z.re} :=
  restrictedRoom_domain G s h sign j

theorem AngularGeometry.restrictStart_collar (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) (sign : Bool) (j : Fin m) :
    ((G.restrictStart s h).room sign j).collar = (G.room sign j).collar ∩ {z | s < z.re} :=
  restrictedRoom_collar G s h sign j

theorem AngularGeometry.restrictStart_fringe (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) (sign : Bool) (j : Fin m) :
    ((G.restrictStart s h).room sign j).fringe = (G.room sign j).fringe ∩ {z | s < z.re} :=
  restrictedRoom_fringe G s h sign j

theorem AngularGeometry.restrictStart_domain_subset (G : AngularGeometry P) (s : ℝ)
    (h : G.commonStart ≤ s) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((G.restrictStart s h).room sign j).domain) : z ∈ (G.room sign j).domain := by
  rw [G.restrictStart_domain s h sign j] at hz
  exact hz.1

/-- An evaluation on a domain restricts to any smaller domain. -/
def LiftedEvaluation.restrict {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d} {D D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) (hD : D' ⊆ D) :
    LiftedEvaluation g D' input where
  lift := E.lift
  jet := E.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hrep⟩ := E.locally_represented z (hD hz)
    exact ⟨W, r, hW, hzW, htag, fun w hw => hrep w ⟨hw.1, hD hw.2⟩⟩

variable {n : ℕ} {b : Space n} {R : PacketRequest m n k b}

/-- The common start of a test lies before any later cut. -/
theorem PacketTest.commonStart_le_cut (T : PacketTest F n b R) {a : ℝ}
    (ha : T.workingAnchor ≤ a) : T.geometry.commonStart ≤ a - R.backstep := by
  rw [T.geometry_backstep]; exact sub_le_sub_right ha R.backstep

/-- A test moved to a later working anchor, its rooms cut to begin at the new cut; the path and the
ordinary test are retained. -/
def PacketTest.reanchor (T : PacketTest F n b R) (a : ℝ) (ha : T.workingAnchor ≤ a) :
    PacketTest F n b R :=
  have hcut : T.workingAnchor - R.backstep ≤ a - R.backstep := sub_le_sub_right ha R.backstep
  { path := T.path
    ordinary := T.ordinary
    workingAnchor := a
    working_anchor_after_tuning := T.working_anchor_after_tuning.trans ha
    geometry := T.geometry.restrictStart (a - R.backstep) (T.commonStart_le_cut ha)
    geometry_order := T.geometry_order
    side_weight_guard := T.side_weight_guard
    join_epsilon_guard := T.join_epsilon_guard
    full_ordinary_range := fun sign j z hz hf =>
      T.full_ordinary_range sign j z
        (T.geometry.restrictStart_domain_subset _ (T.commonStart_le_cut ha) hz) (hcut.trans hf)
    backstep_room := T.backstep_room.trans hcut
    path_backstep := T.path_backstep.trans hcut
    geometry_backstep := rfl }

theorem PacketTest.reanchor_path (T : PacketTest F n b R) (a : ℝ)
    (ha : T.workingAnchor ≤ a) : (T.reanchor a ha).path = T.path := rfl

theorem PacketTest.reanchor_ordinary (T : PacketTest F n b R) (a : ℝ)
    (ha : T.workingAnchor ≤ a) : (T.reanchor a ha).ordinary = T.ordinary := rfl

theorem PacketTest.reanchor_workingAnchor (T : PacketTest F n b R) (a : ℝ)
    (ha : T.workingAnchor ≤ a) : (T.reanchor a ha).workingAnchor = a := rfl

theorem PacketTest.reanchor_input (T : PacketTest F n b R) (a : ℝ)
    (ha : T.workingAnchor ≤ a) : (T.reanchor a ha).input = T.input := rfl

/-- The rooms of a moved test are the old rooms past the new cut. -/
theorem PacketTest.reanchor_domain (T : PacketTest F n b R) (a : ℝ)
    (ha : T.workingAnchor ≤ a) (sign : Bool) (j : Fin m) :
    ((T.reanchor a ha).geometry.room sign j).domain =
      (T.geometry.room sign j).domain ∩ {z | a - R.backstep < z.re} :=
  T.geometry.restrictStart_domain (a - R.backstep) (T.commonStart_le_cut ha) sign j

theorem PacketTest.reanchor_domain_subset (T : PacketTest F n b R) (a : ℝ)
    (ha : T.workingAnchor ≤ a) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((T.reanchor a ha).geometry.room sign j).domain) :
    z ∈ (T.geometry.room sign j).domain :=
  T.geometry.restrictStart_domain_subset (a - R.backstep) (T.commonStart_le_cut ha) hz

/-- Moving a test to its own working anchor keeps its rooms. -/
theorem PacketTest.reanchor_self_domain (T : PacketTest F n b R) (sign : Bool) (j : Fin m) :
    ((T.reanchor T.workingAnchor le_rfl).geometry.room sign j).domain =
      (T.geometry.room sign j).domain := by
  rw [T.reanchor_domain]
  ext z
  constructor
  · exact fun hz => hz.1
  · exact fun hz => ⟨hz, T.cut_lt_re_of_mem_room hz⟩

theorem PacketTest.reanchor_determination (T : PacketTest F n b R) (a : ℝ)
    (ha : T.workingAnchor ≤ a) :
    (T.reanchor a ha).geometry.determination = T.geometry.determination := rfl

#print axioms AngularGeometry.restrictStart_domain_subset
#print axioms PacketTest.reanchor_domain
#print axioms PacketTest.reanchor_self_domain

end Hilbert16.Blueprint
