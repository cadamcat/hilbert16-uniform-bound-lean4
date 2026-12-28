import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledInternalItems
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
/-! # The joint numerical cap of a measured continuation

A single answer of the requested class pays the measured precision,
the compatible angle bound, and the original ordinary fit. The same
answer also pays the announced order bound on held joins.
Source: `03-separation.tex:91–112,132–147,191–205`,
`04-calculus.tex:34–77,223–241,795–869,1011–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V Y G}

theorem UniformFloors.laterAtCap (floors : S.UniformFloors)
    (a : S.Answer) (part : Set (Fin v)) (some : part.Nonempty) (on : S.On a part)
    (R₀ : ListRequest m n k v b) (T : ℕ) :
    ∃ (B : ℕ) (r : ℝ) (positive : 0 < r),
      ∀ (cap : Fin m → ℝ), (∀ j, 0 < cap j) →
      ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
        (∀ e ∈ part, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
        (∀ e ∈ part, LaterRequestExtension ((S.working a).member e) (R.member e)) →
        (∀ e ∈ part, HeldItemsCovered ((S.working a).member e) (R.member e)) →
        (∀ e ∈ part, HeldEntryPrefixes ((S.working a).member e) (R.member e)) →
        (∀ j ∈ (S.working a).controls.retainedJoins, (S.working a).controls.maximumJoinEpsilon j ≤ cap j) →
        ∃ next, S.FittedLater a part R next ∧ S.FullFloor next part r positive ∧
          (∀ j, (S.working next).controls.maximumJoinEpsilon j ≤ cap j) ∧
          ((S.working next).controls.jetOrder ≤ B ∧ (S.working next).controls.taylorOrder ≤ B) ∧
          S.reserve next ≤ B := by
  obtain ⟨B, r, pos, select⟩ := floors.later a part some on R₀ T
  refine ⟨B, r, pos, fun cap low R joins items jet taylor advance demand entries held => ?_⟩
  let Q : ListRequest m n k v b := ⟨R.controls.lowerAngles cap low, R.items⟩
  have later (e : Fin v) (he : e ∈ part) :
      LaterRequestExtension ((S.working a).member e) (Q.member e) := by
    have ext := advance e he
    exact ⟨ext.1.trans ((R.member e).pays_lowerAngles cap low).refines,
      fun j hj => le_min (ext.2.1 j hj) (held j hj), ext.2.2⟩
  obtain ⟨next, ⟨onNext, paid, equal, keep⟩, floor, bounded⟩ :=
    select Q joins items jet taylor later (fun e he => (demand e he).reitem Q.controls)
      (fun e he j hj => entries e he j hj)
  obtain ⟨e, he⟩ := some
  exact ⟨next, ⟨onNext, fun x hx => ⟨((R.member x).pays_lowerAngles cap low).trans (paid x hx).1,
    (paid x hx).2⟩, equal, keep⟩, floor,
    fun j => ((paid e he).1.refines.2.2.2.2.2.1 j).trans (R.controls.lowerAngles_below cap low j), bounded⟩

#print axioms UniformFloors.laterAtCap

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
