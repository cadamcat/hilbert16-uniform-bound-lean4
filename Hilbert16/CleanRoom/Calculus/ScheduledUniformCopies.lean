import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListCopies
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledInternalEntries
import Hilbert16.CleanRoom.Calculus.ScheduledInternalItems
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.RequestRooms.AngularRooms
/-! # The measured answers of the visible occurrences

An evaluation can read the same old occurrence several times. Pull
the finite demands of its copies to that index before selecting an
answer. The marks, short windows, floors and order bounds are those
of the very same old answer.
Source: `03-separation.tex:91–112,142–172,191–205`,
`04-calculus.tex:34–77,199–241,407–432,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {g : Fin v → PacketRequest m n k b → ℝ} {S : PreparedListAnswerData V L g}

theorem _root_.Hilbert16.Blueprint.HeldItemsCovered.allCopies (O base : PacketRequest m n k b) (copies : List (PacketRequest m n k b))
    (h : ∀ I ∈ copies, HeldItemsCovered (O.withItems base) I) :
    HeldItemsCovered (O.withItems base) (allItems base copies) := by
  induction copies with
  | nil => exact ⟨fun _ _ _ mem _ => mem, fun _ _ _ mem _ => mem,
      fun _ _ _ mem => Or.inl mem, fun _ _ _ mem _ fresh => (fresh mem).elim, fun _ _ _ mem _ => mem⟩
  | cons I rest ih =>
    have joined := (ih (fun z hz => h z (List.mem_cons_of_mem _ hz))).joinInputs (h I List.mem_cons_self)
    exact ⟨joined.labels, joined.uses, joined.normalizations,
      joined.transitions, joined.earlierTransitions⟩

namespace PreparedListAnswerData

def comap (S : PreparedListAnswerData V L g) (index : Fin s → Fin v) :
    PreparedListAnswerData V (fun e => L (index e)) fun e => g (index e) where
  Answer := S.Answer
  working a := (S.working a).select index
  On a P := S.On a (index '' P)
  on_subset a P P' sub on := S.on_subset a _ _ (image_mono sub) on
  cuts a e on := S.cuts a (index e) (by simpa only [image_singleton] using on)
  cuts_canonical a e on := S.cuts_canonical a (index e) _
  ordinary a e on := S.ordinary a (index e) (by simpa only [image_singleton] using on)
  fits a e on := S.fits a (index e) (by simpa only [image_singleton] using on)
  good := S.good
  reserve := S.reserve
  reserve_nonnegative := S.reserve_nonnegative
  reply a w part on ι A angular carried seed marks δ hδ := by
    have on' : S.On a (range (index ∘ part)) := by rw [range_comp]; exact on
    exact S.reply a (index ∘ part) on' ι A angular carried seed marks δ hδ

theorem ShortWindows.comap (short : S.ShortWindows) (index : Fin s → Fin v) :
    (S.comap index).ShortWindows where
  fits := short.fits
  orders := short.orders
  reply a _ part on ι reference angular carried seed lifts δ positive := by
    have on' : S.On a (range (index ∘ part)) := by rw [range_comp]; exact on
    exact short.reply a (index ∘ part) on' ι reference angular carried seed lifts δ positive

theorem FullFloor.comap {a : S.Answer} {P : Set (Fin s)} {r : ℝ} {positive : 0 < r}
    {index : Fin s → Fin v} (paid : S.FullFloor a (index '' P) r positive) :
    (S.comap index).FullFloor a P r positive := by
  intro family w part on active
  have on' : S.On a (range (index ∘ part)) := by rw [range_comp]; exact on
  exact paid family (index ∘ part) on' (by rw [range_comp]; exact image_mono active)

theorem UniformFloors.comap (measured : S.UniformFloors) (index : Fin s → Fin v) :
    (S.comap index).UniformFloors where
  initial R := by
    obtain ⟨cls, r, pos, select⟩ := measured.initial R
    have serve : ∀ Q, R.SameBeforeCeiling Q → (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ cls.ceiling j) →
        ∃ a W, (S.comap index).On a univ ∧ (∀ e, ((S.comap index).working a).member e = W) ∧
          LaterRequestExtension Q W ∧ W.retainedJoins = Q.retainedJoins ∧ cls.room ⊆ W.ordinary.larger ∧
          W.jetOrder ≤ cls.orderBound ∧ W.taylorOrder ≤ cls.orderBound ∧ cls.model.SameBeforeCeiling W ∧
          (S.comap index).reserve a ≤ cls.reserveBound ∧ (S.comap index).FullFloor a univ r pos := by
      intro Q same under
      obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, floor⟩ := select Q same under
      exact ⟨a, W, S.on_subset a _ _ (subset_univ _) on, fun e => common (index e), advance, joins,
        fits, jet, taylor, shaped, reserve, FullFloor.comap ((floor False.elim).mono (subset_univ _))⟩
    refine ⟨⟨cls.ceiling, cls.ceiling_positive, cls.room, cls.room_open, cls.room_contains, cls.orderBound,
      cls.model, cls.reserveBound, cls.reserve_nonnegative, ?_⟩, r, pos, ?_⟩
    · intro Q same under
      obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, _⟩ := serve Q same under
      exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve⟩
    · intro Q same under
      obtain ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, floor⟩ := serve Q same under
      exact ⟨a, W, on, common, advance, joins, fits, jet, taylor, shaped, reserve, fun _ => floor⟩
  later a P some on R₀ T := by
    classical
    obtain ⟨bound, r, pos, serve⟩ := measured.later a (index '' P) (some.image _) on
      (pullItems (S.working a) index P R₀) T
    refine ⟨bound, r, pos, fun R joinsR same jet taylor extension held entries => ?_⟩
    have member (e : Fin s) (he : e ∈ P) : R.items e ∈ fibreItems index P R (index e) :=
      mem_fibreItems.mpr ⟨e, he, rfl, rfl⟩
    let ask := pullItems (S.working a) index P R
    have pulled : ∀ l ∈ index '' P, LaterRequestExtension ((S.working a).member l) (ask.member l) := by
      rintro _ ⟨e, he, rfl⟩
      refine later_allItems (S.working a).controls R.controls (member e he) ?_
      intro I hi
      obtain ⟨e', he', eq, rfl⟩ := mem_fibreItems.mp hi
      rw [← eq]
      exact extension e' he'
    have keep (l) (_ : l ∈ index '' P) : HeldItemsCovered ((S.working a).member l) (ask.member l) := by
      refine (HeldItemsCovered.allCopies (S.working a).controls ((S.working a).items l)
        (fibreItems index P R l) ?_).reitem R.controls
      intro I hi
      obtain ⟨e, he, rfl, rfl⟩ := mem_fibreItems.mp hi
      have h := held e he
      exact ⟨h.labels, h.uses, h.normalizations, h.transitions, h.earlierTransitions⟩
    have prefixes (l) (_ : l ∈ index '' P) : HeldEntryPrefixes ((S.working a).member l) (ask.member l) := by
      have join := HeldEntryPrefixes.allCopies (S.working a).controls ((S.working a).items l)
        (fibreItems index P R l)
      suffices h : HeldEntryPrefixes ((S.working a).member l)
          (allItems ((S.working a).items l) (fibreItems index P R l)) from fun j hj => h j hj
      refine join ?_
      intro I hi
      obtain ⟨e, he, rfl, rfl⟩ := mem_fibreItems.mp hi
      exact fun j hj => entries e he j hj
    have sameItems : ∀ l ∈ index '' P,
        ask.items l = (pullItems (S.working a) index P R₀).items l := by
      rintro _ ⟨e, he, rfl⟩
      show allItems _ (fibreItems index P R (index e)) = allItems _ (fibreItems index P R₀ (index e))
      congr 1
      unfold fibreItems
      refine List.map_congr_left fun e' he' => same e' ?_
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp he')).2.1
    obtain ⟨a', ⟨on', paid, joins, room⟩, floor, bounded⟩ :=
      serve ask joinsR sameItems jet taylor pulled keep prefixes
    refine ⟨a', ⟨on', fun e he => ⟨pays_of_allItems (member e he) (paid (index e) (mem_image_of_mem index he)).1,
      (paid (index e) (mem_image_of_mem index he)).2⟩, joins, fun fit => ?_⟩, floor.comap, bounded⟩
    obtain ⟨kept, fitted⟩ := room (by
      rintro _ ⟨e, he, rfl⟩
      refine fits_allItems (L (index e)).core (S.working a).controls R.controls R.controls.ordinary ?_
      intro I hi
      obtain ⟨e', he', eq, rfl⟩ := mem_fibreItems.mp hi
      rw [← eq]
      exact fit e' he')
    exact ⟨kept, fun e he => fitted (index e) (mem_image_of_mem index he)⟩

#print axioms ShortWindows.comap
#print axioms UniformFloors.comap

end PreparedListAnswerData
end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
