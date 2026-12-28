import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PlannedRoomFits
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPricedLater
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # Retaining the head occurrence in a scheduled selection

Store an answer on the whole finite list. At a later selection use the
new demands on the active part, and keep the previous demands on all
other occurrences. Those demands add no new ordinary domains. Thus the
head answer is always available on the caller's controls and reserve.
Source: `03-separation.tex:91–147,191–205,1335–1354`,
`04-calculus.tex:34–77,199–241,795–817,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} (D : PreparedListAnswerData V Y g)

def allActive : PreparedListAnswerData V Y g := D.guarded (fun _ a => D.On a univ)

theorem allActive_on {a : D.Answer} {e : Fin v} (h : D.allActive.On a {e}) :
    D.On a univ :=
  h.2 e rfl

variable {D}

theorem MeasuredFirst.allActive (h : D.MeasuredFirst) : D.allActive.MeasuredFirst := by
  intro R
  obtain ⟨cls, r, pos, select⟩ := h R
  suffices keep : cls.SelectsWhen False (fun a => D.FullFloor a univ r pos ∧ ∀ _ : Fin v, D.On a univ) by
    obtain ⟨main, selected⟩ := initial_guarded (fun _ a => D.On a univ) cls keep
    exact ⟨main, r, pos, selected⟩
  intro Q same under
  obtain ⟨a, W, on, common, advance, joins, wide, jet, taylor, fixed, reserve, ok⟩ := select Q same under
  exact ⟨a, W, on, common, advance, joins, wide, jet, taylor, fixed, reserve, fun h => ⟨ok h, fun _ => on⟩⟩

private def ActiveLater (D : PreparedListAnswerData V Y g) (need : Prop) : Prop :=
  ∀ a (part : Set (Fin v)), part.Nonempty → D.On a part → ∀ (R₀ : ListRequest m n k v b) (T : ℕ),
    ∃ (B : ℕ) (r : ℝ) (pos : 0 < r),
      ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
        (∀ e ∈ part, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
        (∀ e ∈ part, LaterRequestExtension ((D.working a).member e) (R.member e)) →
        (∀ e ∈ part, HeldItemsCovered ((D.working a).member e) (R.member e)) →
        (∀ e ∈ part, need → HeldEntryPrefixes ((D.working a).member e) (R.member e)) →
        ∃ next, D.FittedLater a part R next ∧ D.FullFloor next part r pos ∧
          ((D.working next).controls.jetOrder ≤ B ∧ (D.working next).controls.taylorOrder ≤ B) ∧ D.reserve next ≤ B

set_option maxHeartbeats 2300000 in
private theorem activeLater {need : Prop} (h : ActiveLater D need) : ActiveLater D.allActive need := by
  classical
  intro a part some on R₀ T
  obtain ⟨e, he⟩ := some
  let A := D.working a
  let fill (R : ListRequest m n k v b) : ListRequest m n k v b :=
    ⟨R.controls, fun i => if i ∈ part then R.items i else A.items i⟩
  have item (R : ListRequest m n k v b) (i) (hi : i ∈ part) : (fill R).member i = R.member i := by
    simp only [fill, ListRequest.member, ite_eq_left hi]
  have prior (R : ListRequest m n k v b) (i) (hi : i ∉ part) :
      (fill R).member i = R.controls.withItems (A.items i) := by
    simp only [fill, ListRequest.member, ite_eq_right hi]
  obtain ⟨B, r, pos, select⟩ := h a univ ⟨e, mem_univ _⟩ (on.2 e he) (fill R₀) T
  refine ⟨B, r, pos, ?_⟩
  intro R joins same jet taylor advance held entry
  have agree (i) (_ : i ∈ (univ : Set (Fin v))) : (fill R).items i = (fill R₀).items i := by
    by_cases hi : i ∈ part
    · simp [fill, hi, same i hi]
    · simp [fill, hi]
  have next (i) (_ : i ∈ (univ : Set (Fin v))) :
      LaterRequestExtension (A.member i) ((fill R).member i) := by
    by_cases hi : i ∈ part
    · rw [item R i hi]
      exact advance i hi
    rw [prior R i hi]
    exact later_withItems.mpr ⟨(later_withItems.mp (advance e he)).1, DemandsIn.refl _,
      fun _ mem new => (new mem).elim, fun _ mem _ => mem⟩
  have kept (i) (_ : i ∈ (univ : Set (Fin v))) :
      HeldItemsCovered (A.member i) ((fill R).member i) := by
    by_cases hi : i ∈ part
    · rw [item R i hi]
      exact held i hi
    rw [prior R i hi]
    exact ⟨fun _ _ _ used _ => used, fun _ _ _ used _ => used, fun _ _ _ used => Or.inl used,
      fun _ _ _ used _ fresh => (fresh used).elim, fun _ _ _ used _ => used⟩
  have prefixes (i) (_ : i ∈ (univ : Set (Fin v))) (required : need) :
      HeldEntryPrefixes (A.member i) ((fill R).member i) := by
    by_cases hi : i ∈ part
    · rw [item R i hi]
      exact entry i hi required
    rw [prior R i hi]
    exact fun _ _ => ⟨fun _ used fresh => (fresh used).elim,
      fun _ used fresh => (fresh used).elim, fun _ used fresh => (fresh used).elim⟩
  obtain ⟨x, ⟨onNext, payment, joined, room⟩, paid, bounds⟩ :=
    select (fill R) joins agree jet taylor next kept prefixes
  have selectPart : D.FittedLater a part R x := by
    refine ⟨D.on_subset _ _ _ (subset_univ _) onNext, fun i hi => ?_, joined, fun fit => ?_⟩
    · have value := payment i (mem_univ _)
      rwa [item R i hi] at value
    have fits (i) (_ : i ∈ (univ : Set (Fin v))) :
        OrdinaryRoomFits (Y i).core ((A.member i).withRoom R.controls.ordinary) ((fill R).member i) := by
      by_cases hi : i ∈ part
      · rw [item R i hi]
        exact fit i hi
      rw [prior R i hi]
      exact ordinaryRoomFits_self _ ((A.member i).withRoom R.controls.ordinary)
    obtain ⟨sub, allFit⟩ := room fits
    exact ⟨sub, fun i _ => allFit i (mem_univ _)⟩
  exact ⟨x, ⟨⟨selectPart.1, fun _ _ => onNext⟩, selectPart.2⟩,
    fun family _ index active => (paid.mono (subset_univ part)) family index active.1, bounds⟩

theorem EntryContinuations.allActive (h : D.EntryContinuations) : D.allActive.EntryContinuations := by
  have serve : ActiveLater D True := by
    intro a part some on R₀ T
    obtain ⟨B, r, pos, select⟩ := h a part some on R₀ T
    exact ⟨B, r, pos, fun R joins same jet taylor advance held entry =>
      select R joins same jet taylor advance held (fun i hi => entry i hi trivial)⟩
  intro a part some on R₀ T
  obtain ⟨B, r, pos, select⟩ := activeLater serve a part some on R₀ T
  exact ⟨B, r, pos, fun R joins same jet taylor advance held entry =>
    select R joins same jet taylor advance held (fun i hi _ => entry i hi)⟩

theorem UniformFloors.allActive (h : D.UniformFloors) : D.allActive.UniformFloors := by
  exact ⟨MeasuredFirst.allActive h.initial, EntryContinuations.allActive h.later⟩

#print axioms UniformFloors.allActive
#print axioms allActive_on
#print axioms MeasuredFirst.allActive
#print axioms EntryContinuations.allActive

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
