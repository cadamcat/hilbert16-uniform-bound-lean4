import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.SectionAnswers
import Hilbert16.CleanRoom.SectionCoherence
import Hilbert16.CleanRoom.SectionCurves
import Hilbert16.CleanRoom.SectionJoint
import Hilbert16.CleanRoom.SectionRegime
import Hilbert16.CleanRoom.SectionRoomFits
import Hilbert16.CleanRoom.SectionServed
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OrdinaryProducers.SectionBounds
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.RequestRooms.AngularRooms
/-! # The law of a list on the zero section

The law of a list over a served chart restricts to the law of the restricted list over the served chart of the zero
section, in the section preimage of the neighbourhood and at the same order. The service of the rooms restricts as the
service of the frame does, with the depth of the old chart read through the section. The slow backgrounds restrict
through the section, the raw functions of every member keep their terminal marks and their germs at the marks, the
trees keep their children, so the members stay pruned at their zero prefixes, the coherence holds at the same order and
the answers restrict. With the joint law of the restricted list (from the answers, over the served chart of the
section), the record of a list passes to the record of the pulled list.
Source: `02-flags.tex:305–336,581–697`; `03-separation.tex:91–147,276–277`;
`04-calculus.tex:34–77,90–158,223–241,407–429,494–537,663–713,1068–1105`; `05-elimination.tex:723–748`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Hilbert16.Blueprint Hilbert16.OrdinaryProducers Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {C : PacketCore Tag F (n + 1) 0}

/-! ### Neighbourhoods, slow backgrounds and depths -/

theorem realNeighbourhood_section {near : Set (ComplexSpace (n + 1))} (h : RealNeighbourhood C near) :
    RealNeighbourhood (sectionCore C) (complexOrdinarySection n ⁻¹' near) where
  opened := h.opened.preimage (complexOrdinarySection n).continuous
  contains := by
    rw [Set.mem_preimage, complexify_zero_section]
    exact h.contains
  real x hx := by
    refine h.real (ordinaryZeroSection n x) ?_
    rw [complexify_ordinaryZeroSection]
    exact hx

theorem slowBackgroundsIn_section {near : Set (ComplexSpace (n + 1))} {J : ℕ} (h : SlowBackgroundsIn C near J) :
    SlowBackgroundsIn (sectionCore C) (complexOrdinarySection n ⁻¹' near) J := by
  obtain ⟨jets, hall⟩ := h
  refine ⟨jets, ?_⟩
  intro n₁ b₁ R₁ ι A hj ht htuned O box hbox hsub hrange hslow
  obtain ⟨M, H, hM, hfar, hbound⟩ := hall A hj ht htuned O.sectionPush (complexOrdinarySection n '' box)
    (hbox.image (complexOrdinarySection n).continuous) (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy)
    (fun i z hz => mem_image_of_mem _ (hrange i hz)) hslow.sectionPush
  refine ⟨M, H, hM, hfar, fun i lower t hlt hcut hstart hray hready l a ha => ?_⟩
  have h := hbound i lower t hlt hcut hstart hray hready l a ha
  have e : (fun s : ℝ => C.realBackgroundFunction (freePathInput (A.test i).path (O.sectionPush.reference i) s) l) =
      fun s => (sectionCore C).realBackgroundFunction (freePathInput (A.test i).path (O.reference i) s) l := by
    funext s
    exact congrArg (fun x => C.realBackgroundFunction x l) (freePathInput_section _ _ s)
  rw [e] at h
  exact h

/-- The depth of the old chart below the real ray, read through the section. -/
def sectionDepth (d : RayDepth C) : RayDepth (sectionCore C) where
  value P t x := d.value P t (sectionInputMap x)
  continuous P tuned := by
    have hmap : Continuous fun x : ℝ × Space (n + k) => (x.1, sectionInputMap (n := n) (k := k) x.2) :=
      continuous_fst.prodMk ((sectionInputMap (n := n) (k := k)).continuous.comp continuous_snd)
    refine (d.continuous P tuned).comp hmap.continuousOn fun x hx l => ?_
    change 0 < sectionInputMap (n := n) (k := k) x.2 (Fin.natAdd (n + 1) l)
    rw [sectionInputMap_free]
    exact hx l

section Rooms

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}

theorem roomBounds_section {W : PacketRequest m n k (0 : Space n)} {near : Set (ComplexSpace n)} {n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    {X : FrameTrials (sectionCore C) near order A} {κ : Type} {index : κ → ι}
    {S : FrameServing C mark power (thickenPacketRequest W) (X.sectionPush.reindex index)} {side : ℝ}
    {depth : RayDepth C} {D : ℝ} (h : RoomBounds S side depth D) :
    RoomBounds (sectionServing S) side (sectionDepth depth) D where
  weight := h.weight
  buffer := h.buffer
  positive i u hu := by
    have p := h.positive i u hu
    rw [sectionOf_source (S.actual.test i) (X.tests.test W.jetOrder (index i)) (S.ordinary i) u] at p
    exact p
  first i sign j hj u hu := by
    have p := h.first i sign j hj u hu
    rw [sectionOf_source (S.actual.test i) (X.tests.test W.jetOrder (index i)) (S.ordinary i) u] at p
    exact p

theorem servesRoomsAt_section {near : Set (ComplexSpace (n + 1))} {depth : RayDepth C} {jets : ℕ}
    {W : PacketRequest m n k (0 : Space n)} {side lead : ℝ}
    (h : ServesRoomsAt C mark order power near depth jets (thickenPacketRequest W) side lead) :
    ServesRoomsAt (sectionCore C) mark order power (complexOrdinarySection n ⁻¹' near) (sectionDepth depth) jets W
      side lead := by
  intro n₁ b₁ R₁ ι A hside hjoin hjet htaylor hrooms hexplicit inner hinner hpower near' X hnear hlarger hanchor
  obtain ⟨far, hfar, D, hD, hserve⟩ := h A hside hjoin hjet htaylor hrooms hexplicit inner hinner hpower X.sectionPush
    (by rintro _ ⟨y, hy, rfl⟩; exact hnear hy) (by rintro _ ⟨y, hy, rfl⟩; exact section_mem_larger _ (hlarger hy))
    hanchor
  refine ⟨far, hfar, D, hD, fun κ index hserved => ?_⟩
  obtain ⟨S, hbounds, hstart, hlead⟩ := hserve κ index (fun a => (hserved a).sectionPush)
  refine ⟨sectionServing S, roomBounds_section hbounds, fun a => ?_, fun step hs a hl => ?_⟩
  · exact hstart a
  · exact hlead step hs a hl.sectionPush

theorem servesRoomsWith_section {near : Set (ComplexSpace (n + 1))} {depth : RayDepth C} {jets : ℕ}
    {W : PacketRequest m n k (0 : Space n)}
    (h : ServesRoomsWith C mark order power near depth jets (thickenPacketRequest W)) :
    ServesRoomsWith (sectionCore C) mark order power (complexOrdinarySection n ⁻¹' near) (sectionDepth depth) jets W := by
  obtain ⟨lead, hlead, hall⟩ := h
  refine ⟨lead, hlead, fun W' same below => ?_⟩
  obtain ⟨side, hs⟩ := hall (thickenPacketRequest W') (sameBeforeCeiling_thicken same) below
  exact ⟨side, servesRoomsAt_section (W := W') hs⟩

end Rooms

theorem serviceRooms_section (V : ServedChart C) {near : Set (ComplexSpace (n + 1))} (h : ServiceRooms V near) :
    ServiceRooms (sectionServedChart V) (complexOrdinarySection n ⁻¹' near) := by
  obtain ⟨depth, ceiling, positive, all⟩ := h
  refine ⟨sectionDepth depth, ceiling, positive, fun T => ?_⟩
  obtain ⟨jets, hT⟩ := all T
  exact ⟨jets, fun p low high W jet taylor below => servesRoomsWith_section (hT p low high (thickenPacketRequest W) jet taylor below)⟩

theorem roomService_section (V : ServedChart C) {near : Set (ComplexSpace (n + 1))} (h : RoomService V near) :
    RoomService (sectionServedChart V) (complexOrdinarySection n ⁻¹' near) where
  neighbourhood := realNeighbourhood_section h.neighbourhood
  slow J := slowBackgroundsIn_section (h.slow J)
  rooms := serviceRooms_section V h.rooms

/-! ### Marks, germs and trees -/

theorem terminalMarksFree_section {K : PacketAtlas Tag F (n + 1) 0} (h : TerminalMarksFree K) :
    TerminalMarksFree (pullbackAtlas K) := by
  intro sign ν r t
  obtain ⟨r', ht, hd, hv⟩ := h sign ν r t
  exact ⟨r', ht, congrArg (fun D => complexZeroSection n k ⁻¹' D) hd,
    congrArg (fun f => fun x => f (complexZeroSection n k x)) hv⟩

theorem zeroPrefixPruned_section {K : PacketCore Tag F (n + 1) 0} (h : ZeroPrefixPruned K) :
    ZeroPrefixPruned (sectionCore K) := h

theorem sameGermAt_section {g : LiftedFunction Tag ((n + 1) + k)} {t t' : Tag} {y : ComplexSpace (n + k)}
    (h : SameGermAt g t t' (complexZeroSection n k y)) :
    SameGermAt (g.linearPullback (complexZeroSection n k)) t t' y := by
  intro r
  obtain ⟨r', hr'⟩ := h ⟨r.representative, r.contains, r.same_lift⟩
  exact ⟨⟨r'.representative, r'.contains, r'.same_lift⟩,
    hr'.comp_tendsto ((complexZeroSection n k).continuous.tendsto y)⟩

theorem sameGerms_section {K : PacketCore Tag F (n + 1) 0} {sign : Bool} {j : Fin m} {t t' : Tag}
    {y : ComplexSpace (n + k)} (h : SameGerms K sign j t t' (complexZeroSection n k y)) :
    SameGerms (sectionCore K) sign j t t' y where
  raw α hα := sameGermAt_section (h.raw α hα)
  backgroundRaw l α hα := sameGermAt_section (h.backgroundRaw l α hα)
  background l := sameGermAt_section (h.background l)
  logarithm l := sameGermAt_section (h.logarithm l)

/-! ### Reads at the marks -/

section Reads

variable {Q : PacketRequest m n k (0 : Space n)} {O : OrdinaryRoom n 0} {T : PacketTest F n (0 : Space n) Q}

/-- The retained determinations of a test push to determinations of the thickened test; the cutoffs are read on the
empty domain. -/
def pushFlagEvaluationOn (h : Q.ordinary.larger ⊆ O.larger) (S : PacketFlagEvaluation (sectionCore C) T) :
    PacketFlagEvaluation C (sectionPacketTest (T.retype h)) where
  lift := S.lift
  root_lifts := S.root_lifts
  background sign j l :=
    pushSectionLiftedEvaluation (funext (sectionPacketTest_input (T.retype h)))
      (show LiftedEvaluation ((pullbackCore C).background sign j l)
          ((sectionPacketTest (T.retype h)).geometry.room sign j).domain (T.retype h).input from S.background sign j l)
  logarithm sign j l :=
    pushSectionLiftedEvaluation (funext (sectionPacketTest_input (T.retype h)))
      (show LiftedEvaluation ((pullbackCore C).logarithm sign j l)
          ((sectionPacketTest (T.retype h)).geometry.room sign j).domain (T.retype h).input from S.logarithm sign j l)
  background_lift := by
    intro sign j l
    simpa [pushSectionLiftedEvaluation, realignLiftedEvaluation, pushLiftedEvaluation] using S.background_lift sign j l
  logarithm_lift := by
    intro sign j l
    simpa [pushSectionLiftedEvaluation, realignLiftedEvaluation, pushLiftedEvaluation] using S.logarithm_lift sign j l
  background_identity := by
    intro sign j l z hz
    have h' := pushSectionLiftedEvaluation_jet_embed (funext (sectionPacketTest_input (T.retype h)))
      (show LiftedEvaluation ((pullbackCore C).background sign j l)
          ((sectionPacketTest (T.retype h)).geometry.room sign j).domain (T.retype h).input from S.background sign j l)
      [] hz
    simp only [List.map_nil] at h'
    rw [h']
    exact S.background_identity sign j l z hz
  logarithm_identity := by
    intro sign j l z hz
    have h' := pushSectionLiftedEvaluation_jet_embed (funext (sectionPacketTest_input (T.retype h)))
      (show LiftedEvaluation ((pullbackCore C).logarithm sign j l)
          ((sectionPacketTest (T.retype h)).geometry.room sign j).domain (T.retype h).input from S.logarithm sign j l)
      [] hz
    simp only [List.map_nil] at h'
    rw [h']
    exact S.logarithm_identity sign j l z hz
  cutoffDomain _ := ∅
  cutoff c :=
    { lift := (S.cutoff c).lift
      jet := fun _ _ => 0
      locally_represented := fun _ hz => hz.elim }

end Reads

/-- A scalar read at the marks of a served chart is read at the marks of its served chart on the section.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,141–158,223–241,663–694,927–939`. -/
theorem readsAtMarks_section (V : ServedChart C) {K : PacketCore Tag F (n + 1) 0}
    (h : ReadsAtMarks V.carrier V.mark K) : ReadsAtMarks (sectionServedChart V).carrier V.mark (sectionCore K) := by
  intro W ι A hrooms hcarry seed
  have hc' := (sectionServedChart V).carrier_carries.mp hcarry
  have hcarry' : (sectionServedChart V).carrier.Carries (A.retype (subset_refl W.ordinary.larger)) :=
    (sectionServedChart V).carrier_carries.mpr ⟨hc'.tuned, hc'.side_power, hc'.references, hc'.taylor⟩
  have hold : V.carrier.Carries (thickenFamily A (subset_refl W.ordinary.larger)) :=
    carries_push (sectionServedChart_chart V) rfl hcarry'
  obtain ⟨far, hfar, hsame⟩ := h (thickenFamily A (subset_refl W.ordinary.larger))
    (inAngularRooms_push (A := A.retype (subset_refl W.ordinary.larger)) hrooms) hold
    (fun i => pushFlagEvaluationOn (subset_refl W.ordinary.larger) (seed i))
  refine ⟨far, hfar, fun i sign j z hz hready => ?_⟩
  have g := hsame i sign j z hz hready
  rw [thickenFamily_input] at g
  exact sameGerms_section g

/-! ### The law of a list and the record -/

/-- The law of a finite list restricts to the zero section. -/
theorem finiteListLaw_section {v : ℕ} {V : ServedChart C} {near : Set (ComplexSpace (n + 1))} {order : ℕ}
    {L : Fin v → FrameAtom C} (h : FiniteListLaw V near order L) :
    FiniteListLaw (sectionServedChart V) (complexOrdinarySection n ⁻¹' near) order (fun e => sectionFrameAtom (L e)) where
  service := roomService_section V h.service
  background_marks l := terminalMarksFree_section (h.background_marks l)
  marks e := terminalMarksFree_section (h.marks e)
  reads := ⟨readsAtMarks_section V h.reads.1, fun e => readsAtMarks_section V (h.reads.2 e)⟩
  coherent e := coherence_section (h.coherent e)
  answered := by
    obtain ⟨G, shape, ⟨X⟩⟩ := h.answered
    exact ⟨fun e Q' => G e (thickenPacketRequest Q'), sectionAnswers_shape shape,
      ⟨sectionAnswers X shape (sectionServedChart V) rfl rfl rfl⟩⟩
  inside e := preimage_mono (h.inside e)
  zero_pruned e := zeroPrefixPruned_section (h.zero_pruned e)

/-- The law of a list restricts to the law of the restricted list over the section core.
Source: `04-calculus.tex:34–77,95–134,223–241,1068–1105`; `05-elimination.tex:723–748`. -/
theorem listedLaw_section {v : ℕ} {Y : Fin v → FrameAtom C} (h : ListedLaw C Y) :
    ListedLaw (sectionCore C) (fun e => sectionFrameAtom (Y e)) := by
  obtain ⟨V, near, order, law, rooms, regime, c₀, hc₀⟩ := h
  obtain ⟨A⟩ := regime
  exact ⟨sectionServedChart V, _, order, finiteListLaw_section law, serviceRooms_section V rooms, sectionRegime A, c₀,
    congrArg sectionCore hc₀⟩

/-- The joint law of the restricted list, from the law of the list and the joint law of a list with answers.
Source: `04-calculus.tex:34–77,95–134,223–241,1068–1105`. -/
theorem jointLaw_section (joint : AnsweredJointLaw) {v : ℕ} {Y : Fin v → FrameAtom C} (h : ListedLaw C Y)
    (room : ∀ e, C.realDomain ⊆ (Y e).core.realDomain) :
    JointLaw (sectionCore C) (fun e => sectionFrameAtom (Y e)) := by
  obtain ⟨V, near, order, law, -, regime, -⟩ := h
  exact sectionJointLaw_of_served joint V Y regime room (fun e => ⟨order, law.coherent e⟩) law.answered

/-- The record of a list passes to the record of the pulled list on the zero section: the hidden list is restricted
member by member, with the same indices, and it keeps the law of a list and the joint law.
Source: `04-calculus.tex:95–122,185–241,1068–1105`; `05-elimination.tex:723–748`. -/
theorem record_section (joint : AnsweredJointLaw) {s : ℕ} {X : Fin s → PacketCore Tag F (n + 1) 0}
    (h : ∃ (t : ℕ) (Y : Fin t → FrameAtom C) (index : Fin s → Fin t), (∀ e, (Y (index e)).core = X e) ∧
      (∀ e, C.realDomain ⊆ (Y e).core.realDomain) ∧ ListedLaw C Y ∧ JointLaw C Y) :
    ∃ (t : ℕ) (Y : Fin t → FrameAtom (sectionCore C)) (index : Fin s → Fin t),
      (∀ e, (Y (index e)).core = sectionCore (X e)) ∧ (∀ e, (sectionCore C).realDomain ⊆ (Y e).core.realDomain) ∧
      ListedLaw (sectionCore C) Y ∧ JointLaw (sectionCore C) Y := by
  obtain ⟨t, Y, index, same, room, law, -⟩ := h
  exact ⟨t, fun e => sectionFrameAtom (Y e), index, fun e => congrArg sectionCore (same e),
    fun e => preimage_mono (room e), listedLaw_section law, jointLaw_section joint law room⟩

#print axioms slowBackgroundsIn_section
#print axioms servesRoomsAt_section
#print axioms serviceRooms_section
#print axioms readsAtMarks_section
#print axioms finiteListLaw_section
#print axioms listedLaw_section
#print axioms jointLaw_section
#print axioms record_section

end Hilbert16.CleanRoom.SectionLaw
