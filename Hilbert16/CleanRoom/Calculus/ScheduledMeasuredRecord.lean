import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListRecut
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledUniformRecut
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.JointLawAppendRecut
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecutLaw
/-! # Measured lists in the chart induction -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint ReserveDraft
open private productOfInside from Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
open private frame_recut_regime from Hilbert16.CleanRoom.Tools.JointLawGrowthRecutLaw

variable {Tag : Type} {m n k v s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {members : Fin v → FrameAtom C} {X : Fin s → PacketCore Tag F n b}

/-- The measured estimates of a reached calculation are kept on its
own list, including the frame that serves all subsequent orders.
Source: `04-calculus.tex:34–77,223–231,663–694,795–869,1077–1087`. -/
def MeasuredOn (V : ServedChart C) (members : Fin v → FrameAtom C) : Prop :=
  (∃ area, CommonFrameRooms V area) ∧
  ∃ (growth : Fin v → PacketRequest m n k b → ℝ),
    (∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R) ∧
    ∃ answers : PreparedListAnswerData V members growth, answers.ShortWindows ∧ answers.UniformFloors

theorem MeasuredOn.recut {V : ServedChart C} (h : MeasuredOn V members)
    {U : Set (Space n)} {W : Set (Space k)} (context : Inside C U W)
    (inside : ∀ i, Inside (members i).core U W) (nonempty : W.Nonempty) :
    MeasuredOn (V.recut context) (fun i => recutAtom (members i) context (inside i)) := by
  obtain ⟨⟨area, fixed⟩, growth, shape, answers, short, full⟩ := h
  exact ⟨⟨area, fixed⟩, growth, shape, answers.recut context inside nonempty,
    short.recut context inside nonempty, full.recut context inside nonempty⟩

/-- One chart and identifying order serve the members, including an
occurrence of the context core.
Source: `04-calculus.tex:34–77,199–241,662–673`. -/
def ScheduledPreparedListedLaw (C : PacketCore Tag F n b) (members : Fin v → FrameAtom C) : Prop :=
  ∃ (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ),
    ScheduledPreparedFiniteListLaw V near order members ∧
      Nonempty (PacketRegimeWitness C) ∧ MeasuredOn V members ∧ ∃ e, (members e).core = C

/-- Each product recut with a regime retains a scheduled listed law. -/
def ScheduledPreparedRecutsListed (C : PacketCore Tag F n b) (members : Fin v → FrameAtom C) : Prop :=
  ∀ (ordinary : Set (Space n)) (free : Set (Space k)) (context : Inside C ordinary free)
    (inside : ∀ e, Inside (members e).core ordinary free),
    free.Nonempty → Nonempty (PacketRegimeWitness (recut C ordinary free context)) →
      ScheduledPreparedListedLaw (recut C ordinary free context) (fun e => recutAtom (members e) context (inside e))

/-- The visible cores are occurrences of the same scheduled list. Its
product recuts and individual uniform data concern those same members.
Source: `04-calculus.tex:34–77,199–241,623–652,662–673`. -/
def ScheduledMeasuredRecord (C : PacketCore Tag F n b) (X : Fin s → PacketCore Tag F n b) : Prop :=
  ∃ (count : ℕ) (members : Fin count → FrameAtom C) (index : Fin s → Fin count),
    (∀ i, (members (index i)).core = X i) ∧ (∀ e, C.realDomain ⊆ (members e).core.realDomain) ∧
      ScheduledPreparedListedLaw C members ∧ ScheduledPreparedRecutsListed C members ∧
      ∀ e, UniformDatumLaw (members e).core

theorem ScheduledMeasuredRecord.law (h : ScheduledMeasuredRecord C X) :
    ∃ (count : ℕ) (members : Fin count → FrameAtom C) (index : Fin s → Fin count),
      (∀ i, (members (index i)).core = X i) ∧ (∀ e, C.realDomain ⊆ (members e).core.realDomain) ∧
        ScheduledPreparedListedLaw C members := by
  obtain ⟨count, members, index, same, room, law, _, _⟩ := h
  exact ⟨count, members, index, same, room, law⟩

theorem ScheduledMeasuredRecord.uniform (h : ScheduledMeasuredRecord C X) (i : Fin s) :
    UniformDatumLaw (X i) := by
  obtain ⟨_, _, index, same, _, _, _, data⟩ := h
  rw [← same i]
  exact data (index i)

/-- The anchor sequence on the smaller product supplies a regime at
each occurrence, so each datum can be restricted on its own plan.
Source: `04-calculus.tex:95–127,223–241,623–652`. -/
theorem uniformMembers_recut {U : Set (Space n)} {W : Set (Space k)}
    (context : Inside C U W) (inside : ∀ e, Inside (members e).core U W)
    (regime : PacketRegimeWitness (recut C U W context))
    (data : ∀ e, UniformDatumLaw (members e).core) (e : Fin v) :
    UniformDatumLaw (recutAtom (members e) context (inside e)).core :=
  uniformDatumLaw_on_product (productOfInside (inside e) ⟨_, (regime.admissible 0).2⟩)
    (data e) (frame_recut_regime (members e) context (inside e) regime)

theorem ScheduledMeasuredRecord.select (h : ScheduledMeasuredRecord C X) (index : Fin t → Fin s) :
    ScheduledMeasuredRecord C (X ∘ index) := by
  obtain ⟨count, members, before, same, room, law, recuts, data⟩ := h
  exact ⟨count, members, before ∘ index, fun e => same (index e), room, law, recuts, data⟩

theorem ScheduledPreparedListedLaw.recuts (law : ScheduledPreparedListedLaw C members) :
    ScheduledPreparedRecutsListed C members := by
  intro ordinary free context inside nonempty regime
  obtain ⟨V, near, order, finite, _, measured, e, head⟩ := law
  exact ⟨V.recut context, near, order, finite.recut context inside nonempty, regime,
    measured.recut context inside nonempty, e,
    recut_congr head (inside e)⟩

theorem ScheduledMeasuredRecord.recut_all (h : ScheduledMeasuredRecord C X)
    {ordinary : Set (Space n)} {free : Set (Space k)} (context : Inside C ordinary free)
    (inside : ∀ i, Inside (X i) ordinary free) (nonempty : free.Nonempty)
    (regime : PacketRegimeWitness (recut C ordinary free context)) :
    ScheduledMeasuredRecord (recut C ordinary free context) (fun i => recut (X i) ordinary free (inside i)) := by
  obtain ⟨count, members, index, same, room, _, recuts, data⟩ := h
  have fits (e : Fin count) : Inside (members e).core ordinary free :=
    ⟨context.1, context.2.1, context.2.2.1, context.2.2.2.trans (room e)⟩
  have law := recuts ordinary free context fits nonempty ⟨regime⟩
  exact ⟨count, _, index, fun i => recut_congr (same i) (fits (index i)), fun _ => subset_rfl,
    law, law.recuts, uniformMembers_recut context fits regime data⟩

theorem ScheduledMeasuredRecord.of_law (room : ∀ e, C.realDomain ⊆ (members e).core.realDomain)
    (law : ScheduledPreparedListedLaw C members) (data : ∀ e, UniformDatumLaw (members e).core) :
    ScheduledMeasuredRecord C (fun e => (members e).core) :=
  ⟨v, members, id, fun _ => rfl, room, law, law.recuts, data⟩

/-- The selected occurrences are served at the chart and power of their
scheduled record. -/
theorem ScheduledMeasuredRecord.served (h : ScheduledMeasuredRecord C X) :
    ∃ (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ),
      ScheduledPreparedListedOn V near order X := by
  obtain ⟨count, members, index, same, room, V, near, order, law, _, _⟩ := h.law
  exact ⟨V, near, order, count, members, index, same, room, law⟩

#print axioms MeasuredOn.recut
#print axioms ScheduledMeasuredRecord.uniform
#print axioms uniformMembers_recut
#print axioms ScheduledMeasuredRecord.select
#print axioms ScheduledMeasuredRecord.recut_all
#print axioms ScheduledMeasuredRecord.of_law
#print axioms ScheduledMeasuredRecord.served

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
