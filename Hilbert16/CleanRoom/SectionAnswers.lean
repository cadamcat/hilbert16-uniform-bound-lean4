import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.SectionCurves
import Hilbert16.CleanRoom.SectionEstimates
import Hilbert16.CleanRoom.SectionEvaluations
import Hilbert16.CleanRoom.SectionLater
import Hilbert16.CleanRoom.SectionRequests
import Hilbert16.CleanRoom.SectionRoomFits
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.RequestRooms.AngularRooms
/-! # The answers of a list on the zero section

The answers of a list over a served chart restrict to answers of the restricted list over a
served chart of the section core with the section chart, the marks and the power of the old one.
An answer is kept; its working request is restricted with the kept named requirements of each
item; its truncations are pulled back, its rooms and fits restrict, and its good inputs are read
on the section. A finite request of the section is paid through its thickening; a later request
through the lifted old request over a slab room. Every slow curve of the section chart is an old
slow curve through the section, so the good inputs meet it. A family which the section chart
carries pushes to a family which the old chart carries in the same angular rooms, and the old
reply on the pushed family restricts to the reply on the family. The growth constant of a
restricted request is that of its thickening.
Source: `03-separation.tex:91–112,132–172,187–205,1146–1162`;
`04-calculus.tex:34–77,95–134,223–241,280–313,407–429,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Hilbert16.Blueprint Hilbert16.OrdinaryProducers Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {C : PacketCore Tag F (n + 1) 0}

theorem sameGrowthShape_thicken {Q Q' : PacketRequest m n k (0 : Space n)} (h : Q.SameGrowthShape Q') :
    (thickenPacketRequest Q).SameGrowthShape (thickenPacketRequest Q') :=
  ⟨h.1, h.2.1, h.2.2.1,
    congrArg (fun D => D.map ⟨embedZeroSectionWord n k, embedZeroSectionWord_injective n k⟩) h.2.2.2⟩

/-- A family which a served chart of the section core carries, with the section chart and the power of an old served
chart, pushes to a family which the old chart carries. -/
theorem carries_push {V : ServedChart C} {V' : ServedChart (sectionCore C)} (hchart : V'.chart = sectionCore V.chart)
    (hpower : V'.power = V.power) {W : PacketRequest m (n + 1) k (0 : Space (n + 1))} {ι : Type}
    {A : ControlledPacketTests F (0 : Space n) (pullbackPacketRequest W) ι} (h : V'.carrier.Carries A) :
    V.carrier.Carries (pushControlledTests A) := by
  have h' := V'.carrier_carries.mp h
  have href : FrameReferences (sectionCore V.chart) A := by
    rw [← hchart]
    exact h'.references
  exact V.carrier_carries.mpr ⟨fun i => h'.tuned i, fun i => le_of_le_of_eq (h'.side_power i) hpower,
    frameReferences_push href, h'.taylor.map taylorControl_push⟩

/-- The good sweeps of a chart read through its zero section, on a chart equal to the section chart. -/
def sectionGoodSweeps (S : GoodSweeps C) {C' : PacketCore Tag F n 0} (h : C' = sectionCore C) : GoodSweeps C' :=
  ⟨S.index, S.finite, sectionSweeps S.sweeps h⟩

/-- The good sets of the sweeps read through the section are the preimages of the old ones. -/
theorem sectionGoodSweeps_sets (S : GoodSweeps C) {C' : PacketCore Tag F n 0} (h : C' = sectionCore C) (δ : ℝ)
    (o : Option (Fin m)) : (sectionGoodSweeps S h).sets δ o = sectionInputMap ⁻¹' S.sets δ o := by
  cases o <;> rfl

/-- The answers of a list restrict to the zero section. -/
def sectionAnswers {V : ServedChart C} {L : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m (n + 1) k (0 : Space (n + 1)) → ℝ} (X : ListAnswers V L G)
    (shape : ∀ e P P', P.SameGrowthShape P' → G e P = G e P') (V' : ServedChart (sectionCore C))
    (hchart : V'.chart = sectionCore V.chart) (hmark : V'.mark = V.mark) (hpower : V'.power = V.power) :
    ListAnswers V' (fun e => sectionFrameAtom (L e)) (fun e Q' => G e (thickenPacketRequest Q')) where
  Answer := X.Answer
  working a := sectionList (X.working a)
  On := X.On
  on_subset := X.on_subset
  cuts a e h := sectionCuts (W := (X.working a).member e)
    (r := sectionReqs ((X.working a).items e).ordinaryDomainRequirements) (X.cuts a e h)
  cuts_canonical a e h t ht := X.cuts_canonical a e h t ht
  ordinary a e h := ordinary_section (X.ordinary a e h)
  fits a e h := by
    obtain ⟨h1, h2, h3⟩ := X.fits a e h
    exact ⟨ordinaryRoomFits_section h1, backgroundRoomFits_section h2, roomInRequirements_section h3⟩
  initial R := by
    obtain ⟨ceiling, hceil, serve⟩ := X.initial (thickenPacketRequest R)
    refine ⟨ceiling, hceil, fun Rw hsame => ?_⟩
    obtain ⟨room, hopen, hmem, bound, W₀, h⟩ := serve (thickenPacketRequest Rw) (sameItems_thicken hsame)
    refine ⟨complexOrdinarySection n ⁻¹' room, hopen.preimage (complexOrdinarySection n).continuous, ?_, bound,
      sectionItems W₀, fun R' hR' hle => ?_⟩
    · change complexOrdinarySection n (complexify (0 : Space n)) ∈ room
      rw [complexify_zero_section]
      exact hmem
    · obtain ⟨a, W, hOn, hW, hlater, hret, hroom, hj, ht, hW₀⟩ :=
        h (thickenPacketRequest R') (sameBeforeCeiling_thicken hR') hle
      refine ⟨a, sectionItems W, hOn, fun e => ?_, later_thicken_section hlater, hret, preimage_mono hroom, hj, ht,
        sameBeforeCeiling_section hW₀⟩
      change sectionItems ((X.working a).member e) = sectionItems W
      rw [hW e]
  later a P R' hP hOn hlater := by
    obtain ⟨O, hO⟩ := exists_liftRoom (fun e => (L e).core) (X.working a) R'
    obtain ⟨a', hOn', h⟩ := X.later a P (liftList (X.working a) R' O) hP hOn
      fun e he => later_liftList (hlater e he) hO.smaller hO.larger
    obtain ⟨h1, h2, h3⟩ := laterReached_section (W' := X.working a') hP hO hlater h
    exact ⟨a', hOn', h1, h2, h3⟩
  later_bounded a P hP hOn hret R₀' T := by
    obtain ⟨bound, hb⟩ :=
      X.later_bounded a P hP hOn hret (liftList (X.working a) R₀' (X.working a).controls.ordinary) T
    refine ⟨bound, fun R' hR' hitems hj ht hlater => ?_⟩
    obtain ⟨O, hO⟩ := exists_liftRoom (fun e => (L e).core) (X.working a) R'
    obtain ⟨a', hOn', h1, h2, h3, hj', ht'⟩ := hb (liftList (X.working a) R' O) hR'
      (fun e he => by
        change liftItems ((X.working a).items e) (R'.items e) = liftItems ((X.working a).items e) (R₀'.items e)
        rw [hitems e he]) hj ht
      fun e he => later_liftList (hlater e he) hO.smaller hO.larger
    obtain ⟨n1, n2, n3⟩ := laterReached_section (W' := X.working a') hP hO hlater ⟨h1, h2, h3⟩
    exact ⟨a', hOn', n1, n2, n3, hj', ht'⟩
  good a := sectionGoodSweeps (X.good a) hchart
  reply a u index on ι A hA hcarry seed hseed δ hδ := by
    have h := X.reply a index on ι (pushControlledTests A) (inAngularRooms_push hA)
      (carries_push (W := (X.working a).controls) hchart hpower hcarry)
      (fun e i => pushFlagEvaluation (W := (X.working a).member (index e))
        (T := (itemsFamily A ((X.working a).items (index e))
          (sectionReqs ((X.working a).items (index e)).ordinaryDomainRequirements)).test i) (seed e i))
      hseed δ hδ
    have key := sectionListReply (W := (X.working a).select index) (L := fun e => L (index e))
      (fun e => sectionReqs ((X.working a).items (index e)).ordinaryDomainRequirements)
      (fun e => X.cuts a (index e) (X.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
      (fun e => G (index e)) (fun e => shape (index e)) (fun _ => (X.good a).sets δ) h
    have same : (fun _ : Bool → Fin m → Tag => (sectionGoodSweeps (X.good a) hchart).sets δ) =
        fun lift o => sectionInputMap ⁻¹' (fun _ : Bool → Fin m → Tag => (X.good a).sets δ) lift o := by
      funext lift o
      exact sectionGoodSweeps_sets (X.good a) hchart δ o
    first
      | (rw [same]; exact key)
      | exact same ▸ key
      | exact same.symm ▸ key

/-- The growth constants of the restricted answers depend only on the growth shape. -/
theorem sectionAnswers_shape {G : Fin v → PacketRequest m (n + 1) k (0 : Space (n + 1)) → ℝ}
    (shape : ∀ e P P', P.SameGrowthShape P' → G e P = G e P') :
    ∀ e (P P' : PacketRequest m n k (0 : Space n)), P.SameGrowthShape P' →
      G e (thickenPacketRequest P) = G e (thickenPacketRequest P') :=
  fun e _ _ h => shape e _ _ (sameGrowthShape_thicken h)

open Hilbert16.CleanRoom.JointGrowth.ReserveDraft in
/-- Read the literal answer on the zero section of the selected admission. -/
def sectionPreparedAnswers {V : ServedChart C} {L : Fin v → FrameAtom C}
    {G : Fin v → PacketRequest m (n + 1) k (0 : Space (n + 1)) → ℝ} (X : PreparedListAnswers V L G)
    (shape : ∀ e P P', P.SameGrowthShape P' → G e P = G e P') (V' : ServedChart (sectionCore C))
    (hchart : V'.chart = sectionCore V.chart) (hmark : V'.mark = V.mark) (hpower : V'.power = V.power) :
    PreparedListAnswers V' (fun e => sectionFrameAtom (L e)) (fun e Q' => G e (thickenPacketRequest Q')) where
  Answer := X.Answer
  working a := sectionList (X.working a)
  On := X.On
  on_subset := X.on_subset
  cuts a e h := sectionCuts (W := (X.working a).member e)
    (r := sectionReqs ((X.working a).items e).ordinaryDomainRequirements) (X.cuts a e h)
  cuts_canonical a e h t ht := X.cuts_canonical a e h t ht
  ordinary a e h := ordinary_section (X.ordinary a e h)
  fits a e h := by
    obtain ⟨h1, h2, h3⟩ := X.fits a e h
    exact ⟨ordinaryRoomFits_section h1, backgroundRoomFits_section h2, roomInRequirements_section h3⟩
  initial R := by
    obtain ⟨ceiling, hceil, serve⟩ := X.initial (thickenPacketRequest R)
    refine ⟨ceiling, hceil, fun Rw hsame => ?_⟩
    obtain ⟨room, hopen, hmem, bound, W₀, h⟩ := serve (thickenPacketRequest Rw) (sameItems_thicken hsame)
    refine ⟨complexOrdinarySection n ⁻¹' room, hopen.preimage (complexOrdinarySection n).continuous, ?_, bound,
      sectionItems W₀, fun R' hR' hle => ?_⟩
    · change complexOrdinarySection n (complexify (0 : Space n)) ∈ room
      rw [complexify_zero_section]
      exact hmem
    · obtain ⟨a, W, hOn, hW, hlater, hret, hroom, hj, ht, hW₀⟩ :=
        h (thickenPacketRequest R') (sameBeforeCeiling_thicken hR') hle
      refine ⟨a, sectionItems W, hOn, fun e => ?_, later_thicken_section hlater, hret, preimage_mono hroom, hj, ht,
        sameBeforeCeiling_section hW₀⟩
      change sectionItems ((X.working a).member e) = sectionItems W
      rw [hW e]
  later a P R' hP hOn hlater := by
    obtain ⟨O, hO⟩ := exists_liftRoom (fun e => (L e).core) (X.working a) R'
    obtain ⟨a', hOn', h⟩ := X.later a P (liftList (X.working a) R' O) hP hOn
      fun e he => later_liftList (hlater e he) hO.smaller hO.larger
    obtain ⟨h1, h2, h3⟩ := laterReached_section (W' := X.working a') hP hO hlater h
    exact ⟨a', hOn', h1, h2, h3⟩
  later_bounded a P hP hOn hret R₀' T := by
    obtain ⟨bound, hb⟩ :=
      X.later_bounded a P hP hOn hret (liftList (X.working a) R₀' (X.working a).controls.ordinary) T
    refine ⟨bound, fun R' hR' hitems hj ht hlater => ?_⟩
    obtain ⟨O, hO⟩ := exists_liftRoom (fun e => (L e).core) (X.working a) R'
    obtain ⟨a', hOn', h1, h2, h3, hj', ht'⟩ := hb (liftList (X.working a) R' O) hR'
      (fun e he => by
        change liftItems ((X.working a).items e) (R'.items e) = liftItems ((X.working a).items e) (R₀'.items e)
        rw [hitems e he]) hj ht
      fun e he => later_liftList (hlater e he) hO.smaller hO.larger
    obtain ⟨n1, n2, n3⟩ := laterReached_section (W' := X.working a') hP hO hlater ⟨h1, h2, h3⟩
    exact ⟨a', hOn', n1, n2, n3, hj', ht'⟩
  good a := sectionGoodSweeps (X.good a) hchart
  reserve := X.reserve
  reserve_nonnegative := X.reserve_nonnegative
  reply a u index on ι B hB hcarry seed hseed δ hδ := by
    let W := (X.working a).controls
    let A := B.weaken (refines_replyReference (sectionList (X.working a)).controls (X.reserve_nonnegative a)) rfl
    let Wₑ := replyReferenceRequest W (X.reserve a) (X.reserve_nonnegative a)
    have h := X.reply a index on ι (pushControlledTests (W := Wₑ) B) (inAngularRooms_push hB)
      (carries_push (W := Wₑ) hchart hpower hcarry)
      (fun e i => pushFlagEvaluation (W := (X.working a).member (index e))
        (T := (itemsFamily A ((X.working a).items (index e))
          (sectionReqs ((X.working a).items (index e)).ordinaryDomainRequirements)).test i) (seed e i))
      hseed δ hδ
    have key := sectionListReply (W := (X.working a).select index) (L := fun e => L (index e))
      (fun e => sectionReqs ((X.working a).items (index e)).ordinaryDomainRequirements)
      (fun e => X.cuts a (index e) (X.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on)) seed
      (fun e => G (index e)) (fun e => shape (index e)) (fun _ => (X.good a).sets δ) h
    have same : (fun _ : Bool → Fin m → Tag => (sectionGoodSweeps (X.good a) hchart).sets δ) =
        fun lift o => sectionInputMap ⁻¹' (fun _ : Bool → Fin m → Tag => (X.good a).sets δ) lift o := by
      funext lift o
      exact sectionGoodSweeps_sets (X.good a) hchart δ o
    first
      | (rw [same]; exact key)
      | exact same ▸ key
      | exact same.symm ▸ key

#print axioms sectionPreparedAnswers

#print axioms carries_push
#print axioms sectionAnswers
#print axioms sectionAnswers_shape

end Hilbert16.CleanRoom.SectionLaw
