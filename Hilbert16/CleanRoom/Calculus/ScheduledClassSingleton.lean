import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListCopies
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.Calculus.SweptRecordedMember
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The finite source classes of a chosen scalar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListAnswers

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} (S : ListAnswers V Y G)
  (p : Fin v) (inside : (Y p).core.realDomain ⊆ C.realDomain)

theorem shortSourceFloor_singleton {a : S.Answer} {floor : ℝ} (paid : S.ShortSourceFloor a floor) :
    ((S.toMember (Y p) inside).comap (fun _ : Fin 1 => p)).ShortSourceFloor a floor := by
  intro u pick on ι A angular carried seed lifts δ hδ
  let index : Fin 1 → Fin v := fun _ => p
  have selected : S.On a (range (index ∘ pick)) := by
    rw [range_comp]
    exact on
  obtain ⟨J, rate, same⟩ := paid (index ∘ pick) selected ι A angular carried seed lifts δ hδ
  exact ⟨J.toMember, rate, same⟩

theorem measuredInitial_singleton (initial : S.MeasuredInitial) : ((S.toMember (Y p) inside).comap (fun _ : Fin 1 => p)).MeasuredInitial := by
  intro R
  obtain ⟨ceiling, room, bound, model, floor, low, opened, centre, positive, serve⟩ := initial R
  refine ⟨ceiling, room, bound, model, floor, low, opened, centre, positive, ?_⟩
  intro Q same below
  obtain ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped, paid⟩ := serve Q same below
  exact ⟨a, W, S.on_subset a _ _ (subset_univ _) on, fun _ => common p, advances, joins, fits, jets,
    taylor, shaped, S.shortSourceFloor_singleton p inside paid⟩

/-- A request for the singleton is read at the corresponding index
of the original list. Its working room and its fitted later requests
are the original ones. Source: `04-calculus.tex:34–77,223–241,505–537`. -/
theorem measuredLater_singleton (measured : S.MeasuredLater) : ((S.toMember (Y p) inside).comap (fun _ : Fin 1 => p)).MeasuredLater := by
  intro a P some on R₀ T
  let index : Fin 1 → Fin v := fun _ => p
  let expand (Q : ListRequest m n k 1 b) : ListRequest m n k v b := ⟨Q.controls, fun _ => Q.items 0⟩
  have zero : (0 : Fin 1) ∈ P := by
    obtain ⟨e, he⟩ := some
    exact Subsingleton.elim e 0 ▸ he
  have chosen : p ∈ index '' P := ⟨0, zero, rfl⟩
  obtain ⟨bound, floor, positive, serve⟩ := measured a (index '' P) ⟨p, chosen⟩ on (expand R₀) T
  refine ⟨bound, floor, positive, ?_⟩
  intro R joins items jet taylor advance
  obtain ⟨next, ⟨onNext, pays, same, covered⟩, paid, size⟩ :=
    serve (expand R) joins (fun _ _ => items 0 zero) jet taylor (by
      rintro _ ⟨e, he, rfl⟩
      exact advance 0 zero)
  refine ⟨next, ⟨onNext, ?_, same, ?_⟩, S.shortSourceFloor_singleton p inside paid, size⟩
  · intro e _
    rw [Subsingleton.elim e 0]
    exact pays p chosen
  · intro fits
    obtain ⟨room, each⟩ := covered (by
      rintro _ ⟨e, he, rfl⟩
      exact fits 0 zero)
    refine ⟨room, ?_⟩
    intro e _
    rw [Subsingleton.elim e 0]
    exact each p chosen

#print axioms measuredInitial_singleton
#print axioms measuredLater_singleton

end Hilbert16.CleanRoom.JointGrowth.ListAnswers
