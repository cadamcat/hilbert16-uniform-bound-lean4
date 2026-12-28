import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedCalculation
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
/-! # Recuts of a list with the law of a list, and selections recorded from it

The law of a list holds for every recut of the list (`JointGrowth.ListedLaw.recutsListed`). With the step from the law of
a list to the joint law as the hypothesis `JointGrowth.ListedJoint`, a selection from a list with the law of a list is
recorded (`JointGrowth.ListedBy.recorded`), also after a member is appended and all members are recut to its rooms
(`JointGrowth.recorded_of_append_selected`). A served chart recut twice is recut once, and its recut is its restriction
(`ServedChart.recut_recut`, `ServedChart.recut_eq_restrict`).
Source: `04-calculus.tex:95–109,223–241,407–432,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

namespace JointGrowth

/-- The law of a list gives the joint law of the list. -/
def ListedJoint : Prop :=
  ∀ {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (Y : Fin t → FrameAtom C), ListedLaw C Y → JointLaw C Y

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The law of a list holds for every recut of the list with a regime of the recut frame. -/
theorem ListedLaw.recutsListed {Y : Fin t → FrameAtom C} (h : ListedLaw C Y) : RecutsListed C Y :=
  fun _ _ context inside nonempty regime => h.recut context inside nonempty regime

/-- A selection from a list with the law of a list is recorded, by the joint law of that list. -/
theorem ListedBy.recorded (joint : ListedJoint) {X : Fin s → PacketCore Tag F n b} (h : ListedBy C X) :
    Recorded C X := by
  obtain ⟨t, Y, index, same, room, law⟩ := h
  exact ⟨t, Y, index, same, room, law, law.recutsListed, joint Y law⟩

/-- The recorded members are selected from a list with the law of a list. -/
theorem Recorded.listedBy {X : Fin s → PacketCore Tag F n b} (h : Recorded C X) : ListedBy C X :=
  h.law

/-- Append a member to a list with the law of a list, recut all members to the rooms of the new member, and record the
old selection followed by the new member. -/
theorem recorded_of_append_selected (joint : ListedJoint) {X : Fin (s + 1) → PacketCore Tag F n b}
    {Z₀ : Fin t → FrameAtom (X 0)} (out : FrameAtom (X 0)) (index : Fin (s + 1) → Fin t)
    (same : ∀ i, (Z₀ (index i)).core = X i) (rooms : ∀ i, (X 0).realDomain ⊆ (Z₀ i).core.realDomain)
    (inside : ∀ i, Inside (X i) out.core.ordinaryDomain out.core.freeDomain)
    (regime : PacketRegimeWitness (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0)))
    (law : ListedLaw (X 0) (Fin.snoc Z₀ out)) :
    Recorded (recut (X 0) out.core.ordinaryDomain out.core.freeDomain (inside 0))
      (Fin.snoc (fun i => recut (X i) out.core.ordinaryDomain out.core.freeDomain (inside i)) out.core :
        Fin (s + 1 + 1) → PacketCore Tag F n b) :=
  (listedBy_of_append_selected out index same rooms inside regime law).recorded joint

/-- The served chart recut twice is the served chart recut once to the smaller rooms. -/
theorem _root_.Hilbert16.CleanRoom.ServedChart.recut_recut (V : ServedChart C) {U U' : Set (Space n)}
    {X X' : Set (Space k)} (h : Inside C U X) (h' : Inside (recut C U X h) U' X') (h₀ : Inside C U' X') :
    (V.recut h).recut h' = V.recut h₀ :=
  rfl

/-- The recut of a served chart is its restriction to the recut frame. -/
theorem _root_.Hilbert16.CleanRoom.ServedChart.recut_eq_restrict (V : ServedChart C) {U : Set (Space n)}
    {X : Set (Space k)} (h : Inside C U X) (cut : PacketRestriction C (recut C U X h)) : V.recut h = V.restrict cut :=
  rfl

/-- The one-member list of a frame with the law of a list is recorded, by the joint law of that list. -/
theorem Recorded.of_context (joint : ListedJoint) (law : ListedLaw C (fun _ : Fin 1 => FrameAtom.context C)) :
    Recorded C (fun _ : Fin 1 => C) :=
  Recorded.of_law (fun _ : Fin 1 => FrameAtom.context C) (fun _ => Set.Subset.rfl) law law.recutsListed (joint _ law)

end JointGrowth

#print axioms JointGrowth.ListedLaw.recutsListed
#print axioms JointGrowth.ListedBy.recorded
#print axioms JointGrowth.Recorded.listedBy
#print axioms JointGrowth.recorded_of_append_selected
#print axioms JointGrowth.Recorded.of_context
#print axioms ServedChart.recut_recut
#print axioms ServedChart.recut_eq_restrict

end Hilbert16.CleanRoom
