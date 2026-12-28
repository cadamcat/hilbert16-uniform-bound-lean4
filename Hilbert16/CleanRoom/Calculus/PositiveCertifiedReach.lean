import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveRebaseRooms
import Hilbert16.Separation.SuccessorFamilies
/-! # Families reached from a certified family by certified successors

A controlled family of selected histories is reached from another by finitely many successor steps at nonnegative
shifts, each from a certified family to a certified family whose angular rooms lie in those of its source (the
successors of the rebase with nested rooms, `PacketSuccessorRooms`). Along such a chain the working anchors move by one
nonnegative shift, and the rooms of the reached family lie in those of the first one.
Source: `03-separation.tex:91–112,1211–1299,1335–1392`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- A family reached from `S` by finitely many successor steps at nonnegative shifts, each from a certified family to a
certified family whose angular rooms lie in those of its source. -/
inductive CertifiedReach (D : PacketData C) {R : PacketRequest m n k b} (S : ControlledHistoryFamily D R) :
    {R' : PacketRequest m n k b} → ControlledHistoryFamily D R' → Prop
  | refl : CertifiedReach D S S
  | step {R' R'' : PacketRequest m n k b} {S' : ControlledHistoryFamily D R'} {S'' : ControlledHistoryFamily D R''}
      (shift : ℝ) : CertifiedReach D S S' → D.uniform_forward_anchors.certified R' S' →
      D.uniform_forward_anchors.certified R'' S'' → 0 ≤ shift → S'.Successor shift S'' →
      (∀ (q : ℕ) (sign : Bool) (j : Fin m), ((S''.family.test q).geometry.room sign j).domain ⊆
        ((S'.family.test q).geometry.room sign j).domain) → CertifiedReach D S S''

variable {D : PacketData C}

/-- One certified successor step to a certified family with its rooms inside those of the source reaches it. -/
theorem CertifiedReach.single {R R' : PacketRequest m n k b} {S : ControlledHistoryFamily D R}
    {S' : ControlledHistoryFamily D R'} {shift : ℝ} (hS : D.uniform_forward_anchors.certified R S)
    (hS' : D.uniform_forward_anchors.certified R' S') (hshift : 0 ≤ shift) (hsucc : S.Successor shift S')
    (hrooms : ∀ (q : ℕ) (sign : Bool) (j : Fin m), ((S'.family.test q).geometry.room sign j).domain ⊆
      ((S.family.test q).geometry.room sign j).domain) :
    CertifiedReach D S S' :=
  CertifiedReach.step shift CertifiedReach.refl hS hS' hshift hsucc hrooms

/-- Along a reach the working anchors move by one nonnegative shift. -/
theorem CertifiedReach.anchor {R R' : PacketRequest m n k b} {S : ControlledHistoryFamily D R}
    {S' : ControlledHistoryFamily D R'} (reach : CertifiedReach D S S') :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ q, (S'.family.test q).workingAnchor = (S.family.test q).workingAnchor + ρ := by
  induction reach with
  | refl => exact ⟨0, le_rfl, fun q => (add_zero _).symm⟩
  | step shift _ _ _ hshift hsucc _ ih =>
    obtain ⟨ρ, hρ, hanchor⟩ := ih
    refine ⟨ρ + shift, add_nonneg hρ hshift, fun q => ?_⟩
    rw [(hsucc q).2.1, hanchor q, add_assoc]

/-- Along a reach the paths and the lifts are kept. -/
theorem CertifiedReach.path {R R' : PacketRequest m n k b} {S : ControlledHistoryFamily D R}
    {S' : ControlledHistoryFamily D R'} (reach : CertifiedReach D S S') (q : ℕ) :
    SamePacketPath (S.family.test q) (S'.family.test q) ∧ (S'.evaluation q).lift = (S.evaluation q).lift := by
  induction reach with
  | refl =>
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  | step shift _ _ _ _ hsucc _ ih =>
    obtain ⟨hpath, hlift⟩ := ih
    obtain ⟨hpath', -, hlift', -⟩ := hsucc q
    exact ⟨⟨hpath.1.trans hpath'.1, hpath.2.1.trans hpath'.2.1, hpath.2.2.1.trans hpath'.2.2.1,
      hpath.2.2.2.1.trans hpath'.2.2.2.1, hpath.2.2.2.2.1.trans hpath'.2.2.2.2.1,
      hpath.2.2.2.2.2.trans hpath'.2.2.2.2.2⟩, hlift'.trans hlift⟩

/-- The rooms of a reached family lie in those of the first one. -/
theorem CertifiedReach.rooms {R R' : PacketRequest m n k b} {S : ControlledHistoryFamily D R}
    {S' : ControlledHistoryFamily D R'} (reach : CertifiedReach D S S') (q : ℕ) (sign : Bool) (j : Fin m) :
    ((S'.family.test q).geometry.room sign j).domain ⊆ ((S.family.test q).geometry.room sign j).domain := by
  induction reach with
  | refl => exact subset_rfl
  | step shift _ _ _ _ _ hrooms ih => exact (hrooms q sign j).trans ih

/-- The rooms of a reached family lie in those of the first one past every lead beyond its working anchors. -/
theorem CertifiedReach.inside {R R' : PacketRequest m n k b}
    {S : ControlledHistoryFamily D R} {S' : ControlledHistoryFamily D R'} (reach : CertifiedReach D S S') :
    ∃ c : ℝ, ∀ (q : ℕ) (sign : Bool) (j : Fin m) (u v : ℝ), (S'.family.test q).workingAnchor + c ≤ u →
      atHeight sign u v ∈ ((S'.family.test q).geometry.room sign j).domain →
      atHeight sign u v ∈ ((S.family.test q).geometry.room sign j).domain :=
  ⟨0, fun q sign j _ _ _ hx => reach.rooms q sign j hx⟩

#print axioms CertifiedReach.single
#print axioms CertifiedReach.anchor
#print axioms CertifiedReach.path
#print axioms CertifiedReach.rooms
#print axioms CertifiedReach.inside

end Hilbert16.CleanRoom
