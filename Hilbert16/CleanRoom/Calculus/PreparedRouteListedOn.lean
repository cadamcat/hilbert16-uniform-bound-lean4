import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedRoutePower
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
/-! # Visible occurrences of a prepared list at a selected chart -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {X : Fin s → PacketCore Tag F n b} {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- Visible occurrences are selected from a single prepared list on
the served chart of the current frame. The same occurrence can be read
more than once. Source: `04-calculus.tex:34–77,223–241,407–432`. -/
def PreparedListedOn (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)
    (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ)
    (X : Fin s → PacketCore Tag F n b) : Prop :=
  ∃ (count : ℕ) (members : Fin count → FrameAtom C) (index : Fin s → Fin count),
    (∀ i, (members (index i)).core = X i) ∧ (∀ i, C.realDomain ⊆ (members i).core.realDomain) ∧
      PreparedFiniteListLaw LaterWords V near order members

/-- The recorded chart and law furnish the actual selected occurrences. -/
theorem PreparedRecorded.exists_preparedListedOn (record : PreparedRecorded LaterWords C X) :
    ∃ (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ),
      PreparedListedOn LaterWords V near order X := by
  obtain ⟨count, members, index, same, room, V, near, order, law, _⟩ := record.law
  exact ⟨V, near, order, count, members, index, same, room, law⟩

/-- A visible selection keeps the original list and its exact answer law. -/
theorem PreparedListedOn.select (listed : PreparedListedOn LaterWords V near order X) (select : Fin t → Fin s) :
    PreparedListedOn LaterWords V near order (X ∘ select) := by
  obtain ⟨count, members, index, same, room, law⟩ := listed
  exact ⟨count, members, index ∘ select, fun i => same (select i), room, law⟩

/-- Recut the actual occurrences and their answer law at the chosen
smaller product. Source: `04-calculus.tex:223–241,623–652,1068–1087`. -/
theorem PreparedListedOn.recut (listed : PreparedListedOn LaterWords V near order X)
    {ordinary : Set (Space n)} {free : Set (Space k)} (context : Inside C ordinary free)
    (inside : ∀ i, Inside (X i) ordinary free) (nonempty : free.Nonempty) :
    PreparedListedOn LaterWords (V.recut context) near order (fun i => recut (X i) ordinary free (inside i)) := by
  obtain ⟨count, members, index, same, room, law⟩ := listed
  have fits (i : Fin count) : Inside (members i).core ordinary free :=
    ⟨context.1, context.2.1, context.2.2.1, context.2.2.2.trans (room i)⟩
  exact ⟨count, fun i => recutAtom (members i) context (fits i), index,
    fun i => recut_congr (same i) (fits (index i)), fun _ => subset_rfl,
    law.recut context fits nonempty⟩

/-- A room service at the selected power gives the prepared list at that
power, with the same occurrences and shorter-window readings. -/
theorem PreparedListedOn.atPower_of_service (listed : PreparedListedOn LaterWords V near order X)
    {p : ℝ} (low : 2 < p) (high : p ≤ V.power) {near' : ℕ → Set (ComplexSpace n)}
    (service : PreparedRoomServices (V.atPower p low high) near') :
    PreparedListedOn LaterWords (V.atPower p low high) near' order X := by
  obtain ⟨count, members, index, same, room, law⟩ := listed
  exact ⟨count, members, index, same, room, law.atPower_of_service low high service⟩

#print axioms PreparedRecorded.exists_preparedListedOn
#print axioms PreparedListedOn.select
#print axioms PreparedListedOn.recut
#print axioms PreparedListedOn.atPower_of_service

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
