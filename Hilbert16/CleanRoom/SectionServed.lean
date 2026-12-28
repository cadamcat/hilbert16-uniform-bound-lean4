import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorGerms
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftCompare
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthCompare
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.ListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.SectionCurves
import Hilbert16.CleanRoom.SectionEvaluations
import Hilbert16.CleanRoom.SectionJoint
import Hilbert16.CleanRoom.SectionRoomFits
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OrdinaryProducers.SectionEval
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionResponse
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.OrdinaryProducers.SectionTest
import Hilbert16.RequestRooms.AngularRooms
/-! # The served chart of the zero section

A served chart of a core restricts to a served chart of the section core, with the section chart, the marks, the order
and the power of the old one. Trials of the section chart push to trials of the old chart through the section: the
strip tests take zero in the inserted coordinate, the boxes are their section images, and the real inputs over a free
path are the section images of the real inputs. The old chart serves the pushed trials at the thickened request; its
serving projects back. The family of the serving has the free paths, the rooms and the geometry of the old family, and
its ordinary tests are the section tests of the trials, since the old tests are their thickenings. Its flag evaluations
are the old ones read through the section, with the visible cutoff. The own logarithm of a band, read through the
section, grows with the old constant: the section is linear, keeps the free directions and does not increase norms.
The slow backgrounds restrict in the same way. So the restricted list of a list with answers over a served chart has
its joint law over the section core.
Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:91–112`;
`04-calculus.tex:36–77,95–127,223–241,663–694,795–855,1089–1105`; `05-elimination.tex:723–748`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Hilbert16.Blueprint Hilbert16.OrdinaryProducers Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-! ### Curves through the section -/

theorem section_coordinate_last (x : ℝ → Space n) :
    (fun v => ((ordinaryZeroSection n (x v)) (Fin.last n) : ℂ)) = fun _ => (0 : ℂ) := by
  funext v
  rw [ordinaryZeroSection_apply]
  simp [Fin.snoc_last]

theorem section_coordinate_cast (x : ℝ → Space n) (c : Fin n) :
    (fun v => ((ordinaryZeroSection n (x v)) c.castSucc : ℂ)) = fun v => (x v c : ℂ) := by
  funext v
  rw [ordinaryZeroSection_apply]
  simp [Fin.snoc_castSucc]

theorem norm_complexZeroSection_le (v : ComplexSpace (n + k)) : ‖complexZeroSection n k v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [complexZeroSection_apply]
  refine Fin.addCases (fun a => ?_) (fun l => ?_) i
  · refine Fin.lastCases ?_ (fun a => ?_) a
    · rw [Fin.append_left, Fin.snoc_last, norm_zero]
      exact norm_nonneg _
    · rw [Fin.append_left, Fin.snoc_castSucc]
      exact norm_le_pi_norm v (Fin.castAdd k a)
  · rw [Fin.append_right]
    exact norm_le_pi_norm v (Fin.natAdd n l)

/-- A function which grows at the section image of an input, read through the section, grows at the input with the
same constant. Source: `04-calculus.tex:110–127,944–963`. -/
theorem growthAt_section {h : ComplexSpace ((n + 1) + k) → ℂ} {x : ComplexSpace (n + k)} {j : Fin m} {K f : ℝ}
    (hK : 0 ≤ K) (g : GrowthAt F h (complexZeroSection n k x) j K f) :
    GrowthAt F (fun y => h (complexZeroSection n k y)) x j K f := by
  obtain ⟨hd, hzero, hbound⟩ := g
  let L : ComplexSpace (n + k) →L[ℝ] ComplexSpace ((n + 1) + k) := (complexZeroSection n k).restrictScalars ℝ
  have hcomp : HasFDerivAt (fun y => h (complexZeroSection n k y))
      ((fderiv ℝ h (complexZeroSection n k x)).comp L) x :=
    hd.hasFDerivAt.comp x L.hasFDerivAt
  refine ⟨hcomp.differentiableAt, fun v hv hfree => ?_, fun v hfree => ?_⟩
  · rw [hcomp.fderiv]
    change fderiv ℝ h (complexZeroSection n k x) (complexZeroSection n k v) = 0
    refine hzero _ (fun a => ?_) (fun l hl => ?_)
    · rw [complexZeroSection_apply]
      refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [Fin.append_left, Fin.snoc_last]
      · rw [Fin.append_left, Fin.snoc_castSucc]
        exact hv a
    · rw [complexZeroSection_apply, Fin.append_right]
      exact hfree l hl
  · rw [hcomp.fderiv]
    change ‖fderiv ℝ h (complexZeroSection n k x) (complexZeroSection n k v)‖ ≤ _
    refine (hbound _ fun l hl => ?_).trans ?_
    · rw [complexZeroSection_apply, Fin.append_right]
      exact hfree l hl
    · exact mul_le_mul_of_nonneg_left (norm_complexZeroSection_le v)
        (mul_nonneg hK (Real.exp_pos _).le)

/-! ### Strip tests and trials pushed through the section -/

/-- Strip tests pushed through the section: zero in the inserted coordinate. -/
def _root_.Hilbert16.CleanRoom.StripTests.sectionPush {ι : Type} (O : StripTests n (0 : Space n) ι) :
    StripTests (n + 1) (0 : Space (n + 1)) ι where
  width := O.width
  width_positive := O.width_positive
  value i z := complexOrdinarySection n (O.value i z)
  reference i s := ordinaryZeroSection n (O.reference i s)
  start := O.start
  test N i := thickenOrdinaryTest (O.test N i)
  test_value N i := by
    change (fun z => complexOrdinarySection n ((O.test N i).value z)) = _
    rw [O.test_value N i]
  test_reference N i := by
    change (fun u => ordinaryZeroSection n ((O.test N i).real_reference u)) = _
    rw [O.test_reference N i]
  test_start N i := O.test_start N i
  test_domain N i := O.test_domain N i
  test_width N i := O.test_width N i
  bound := O.bound
  bound_positive := O.bound_positive
  value_bound i z hz := (complexOrdinarySection_norm n _).trans_le (O.value_bound i z hz)
  slope_bound i z hz := by
    have hdom : z ∈ (O.test 0 i).domain := by
      rw [O.test_domain 0 i]
      exact hz
    have hd : DifferentiableAt ℂ (O.value i) z := by
      rw [← O.test_value 0 i]
      exact ((O.test 0 i).holomorphic z hdom).differentiableAt
    have hcomp : HasDerivAt (complexOrdinarySection n ∘ O.value i)
        (complexOrdinarySection n (deriv (O.value i) z)) z :=
      (complexOrdinarySection n).hasFDerivAt.comp_hasDerivAt z hd.hasDerivAt
    change ‖deriv (complexOrdinarySection n ∘ O.value i) z‖ ≤ O.bound
    rw [hcomp.deriv, complexOrdinarySection_norm]
    exact O.slope_bound i z hz
  jetBound a := max (O.jetBound a) 0
  jet_bound i j a u := by
    refine Fin.lastCases ?_ (fun c => ?_) j
    · change ‖realJet a (fun v => ((ordinaryZeroSection n (O.reference i v)) (Fin.last n) : ℂ)) u‖ ≤ _
      rw [section_coordinate_last, realJet_const_zero]
      simpa using le_max_right (O.jetBound a) 0
    · change ‖realJet a (fun v => ((ordinaryZeroSection n (O.reference i v)) c.castSucc : ℂ)) u‖ ≤ _
      rw [section_coordinate_cast]
      exact (O.jet_bound i c a u).trans (le_max_left _ _)

theorem _root_.Hilbert16.CleanRoom.StripTests.SlowAfter.sectionPush {ι : Type} {O : StripTests n (0 : Space n) ι}
    {start : ι → ℝ} (h : O.SlowAfter start) : O.sectionPush.SlowAfter start := by
  intro a positive
  obtain ⟨small, bound⟩ := h a positive
  refine ⟨small, fun i j u hu => ?_⟩
  refine Fin.lastCases ?_ (fun c => ?_) j
  · change ‖realJet a (fun v => ((ordinaryZeroSection n (O.reference i v)) (Fin.last n) : ℂ)) u‖ ≤ _
    rw [section_coordinate_last, realJet_const_zero]
    simpa using small.nonnegative u
  · change ‖realJet a (fun v => ((ordinaryZeroSection n (O.reference i v)) c.castSucc : ℂ)) u‖ ≤ _
    rw [section_coordinate_cast]
    exact bound i c u hu

variable {C : PacketCore Tag F (n + 1) 0}

/-- Trials of the section chart pushed to trials of the old chart through the section. -/
def _root_.Hilbert16.CleanRoom.FrameTrials.sectionPush {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁}
    {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    (X : FrameTrials (sectionCore C) near order A) :
    FrameTrials C (complexOrdinarySection n '' near) order A where
  tests := X.tests.sectionPush
  box := complexOrdinarySection n '' X.box
  box_compact := X.box_compact.image (complexOrdinarySection n).continuous
  box_near := image_mono X.box_near
  range i := fun z hz => mem_image_of_mem _ (X.range i hz)
  sign := X.sign
  band := X.band
  point := X.point
  usable := X.usable
  upward := X.upward
  start := X.start
  start_before := X.start_before
  start_after := X.start_after
  tests_started := X.tests_started
  slow := X.slow.sectionPush
  real_room i t ht := by
    change freePathInput (A.test i).path (fun s => ordinaryZeroSection n (X.tests.reference i s)) t ∈ C.realDomain
    rw [freePathInput_section]
    exact X.real_room i t ht
  background_jets i l a ha := by
    change realJet a (fun t => (C.realBackgroundFunction (freePathInput (A.test i).path
      (fun s => ordinaryZeroSection n (X.tests.reference i s)) t) l : ℂ)) (X.point i).re = _
    simp only [freePathInput_section]
    exact X.background_jets i l a ha

section Trials

variable {near : Set (ComplexSpace n)} {order n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
  {A : ControlledPacketTests F b₁ R₁ ι} {X : FrameTrials (sectionCore C) near order A}

theorem _root_.Hilbert16.CleanRoom.FrameTrials.sectionPush_input (X : FrameTrials (sectionCore C) near order A)
    (i : ι) : X.sectionPush.input i = complexZeroSection n k (X.input i) := by
  funext a
  rw [show X.sectionPush.input i = Fin.append (complexOrdinarySection n (X.tests.value i (X.point i)))
      (fun l => Complex.exp ((A.test i).path.freeLog (X.point i) l)) from rfl]
  rw [show X.input i = Fin.append (X.tests.value i (X.point i))
      (fun l => Complex.exp ((A.test i).path.freeLog (X.point i) l)) from rfl]
  rw [complexOrdinarySection_apply, complexZeroSection_apply]
  refine Fin.addCases (fun j => ?_) (fun t => ?_) a
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.append_left, Fin.append_left, Fin.snoc_last, Fin.snoc_last]
    · rw [Fin.append_left, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right, Fin.append_right]

theorem _root_.Hilbert16.CleanRoom.FrameTrials.LeadsBy.sectionPush {far : RateThreshold m} {step : ℝ} {i : ι}
    (h : X.LeadsBy far step i) : X.sectionPush.LeadsBy far step i := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4.sectionPush, fun t ht => ?_⟩
  change freePathInput (A.test i).path (fun s => ordinaryZeroSection n (X.tests.reference i s)) t ∈ C.realDomain
  rw [freePathInput_section]
  exact h5 t ht

theorem _root_.Hilbert16.CleanRoom.FrameTrials.ServedWith.sectionPush {far : RateThreshold m} {lead : ℝ} {i : ι}
    (h : X.ServedWith far lead i) : X.sectionPush.ServedWith far lead i := by
  obtain ⟨ready, early | ⟨step, longer, leads⟩⟩ := h
  · exact ⟨ready, Or.inl early⟩
  · exact ⟨ready, Or.inr ⟨step, longer, leads.sectionPush⟩⟩

end Trials

/-! ### The served family read on the section -/

section Family

variable {W : PacketRequest m n k (0 : Space n)}

/-- A test of the thickened request whose ordinary test is a thickening, read on the section. -/
def sectionOf (U : PacketTest F (n + 1) (0 : Space (n + 1)) (thickenPacketRequest W))
    (T : OrdinaryTest n (0 : Space n) W.jetOrder) (same : U.ordinary = thickenOrdinaryTest T) :
    PacketTest F n (0 : Space n) W where
  path := U.path
  ordinary := T
  workingAnchor := U.workingAnchor
  working_anchor_after_tuning := U.working_anchor_after_tuning
  geometry := U.geometry
  geometry_order := U.geometry_order
  side_weight_guard := U.side_weight_guard
  join_epsilon_guard := U.join_epsilon_guard
  full_ordinary_range sign j z hz hcut := by
    obtain ⟨hdom, hval⟩ := U.full_ordinary_range sign j z hz hcut
    rw [same] at hdom hval
    refine ⟨hdom, ?_⟩
    have hpull : T.value z ∈ (pullbackOrdinaryRoom (thickenOrdinaryRoom W.ordinary)).larger := hval
    rwa [pullback_thicken_larger] at hpull
  backstep_room := by
    have h := U.backstep_room
    rw [same] at h
    exact h
  path_backstep := U.path_backstep
  geometry_backstep := U.geometry_backstep

theorem sectionOf_input (U : PacketTest F (n + 1) (0 : Space (n + 1)) (thickenPacketRequest W))
    (T : OrdinaryTest n (0 : Space n) W.jetOrder) (same : U.ordinary = thickenOrdinaryTest T) (z : ℂ) :
    U.input z = complexZeroSection n k ((sectionOf U T same).input z) := by
  change Fin.append (U.ordinary.value z) (fun j => Complex.exp (U.path.freeLog z j)) = _
  rw [same]
  exact thickenPacketTest_input (sectionOf U T same) z

theorem sectionOf_source (U : PacketTest F (n + 1) (0 : Space (n + 1)) (thickenPacketRequest W))
    (T : OrdinaryTest n (0 : Space n) W.jetOrder) (same : U.ordinary = thickenOrdinaryTest T) (t : ℝ) :
    packetRealSourcePath U t = sectionInputMap (packetRealSourcePath (sectionOf U T same) t) := by
  change Fin.append (U.ordinary.real_reference t) (fun j => (Complex.exp (U.path.freeLog t j)).re) = _
  rw [same]
  exact freePathInput_section U.path T.real_reference t

theorem deriv_le_of_thicken {N : ℕ} {U : OrdinaryTest (n + 1) (0 : Space (n + 1)) N} {T : OrdinaryTest n (0 : Space n) N}
    (same : U = thickenOrdinaryTest T) {z : ℂ} (hz : z ∈ U.domain) : ‖deriv T.value z‖ ≤ ‖deriv U.value z‖ := by
  subst same
  have hd : DifferentiableAt ℂ T.value z := (T.holomorphic z hz).differentiableAt
  have hcomp : HasDerivAt (complexOrdinarySection n ∘ T.value)
      (complexOrdinarySection n (deriv T.value z)) z :=
    (complexOrdinarySection n).hasFDerivAt.comp_hasDerivAt z hd.hasDerivAt
  change ‖deriv T.value z‖ ≤ ‖deriv (complexOrdinarySection n ∘ T.value) z‖
  rw [hcomp.deriv, complexOrdinarySection_norm]

theorem drift_le_of_thicken {N : ℕ} {U : OrdinaryTest (n + 1) (0 : Space (n + 1)) N} {T : OrdinaryTest n (0 : Space n) N}
    (same : U = thickenOrdinaryTest T) (z : ℂ) (u : ℝ) :
    ‖T.value z - fun l => (T.real_reference u l : ℂ)‖ ≤ ‖U.value z - fun l => (U.real_reference u l : ℂ)‖ := by
  subst same
  have e : (thickenOrdinaryTest T).value z - (fun l => ((thickenOrdinaryTest T).real_reference u l : ℂ)) =
      complexOrdinarySection n (T.value z - fun l => (T.real_reference u l : ℂ)) := by
    rw [map_sub, thickenOrdinaryTest_value, complexOrdinarySection_ofReal]
    try rfl
  rw [e, complexOrdinarySection_norm]

theorem realJet_of_thicken {N : ℕ} {U : OrdinaryTest (n + 1) (0 : Space (n + 1)) N} {T : OrdinaryTest n (0 : Space n) N}
    (same : U = thickenOrdinaryTest T) (c : Fin n) (a : ℕ) :
    realJet a (fun v => (U.real_reference v c.castSucc : ℂ)) = realJet a (fun v => (T.real_reference v c : ℂ)) := by
  subst same
  exact thickenOrdinary_realJet_cast T c a

/-- A controlled family of the thickened request whose ordinary tests are thickenings, read on the section: the free
paths, the rooms, the geometry and all constants are kept. -/
def sectionFamily {ι : Type} (B : ControlledPacketTests F (0 : Space (n + 1)) (thickenPacketRequest W) ι)
    (O : ι → OrdinaryTest n (0 : Space n) W.jetOrder) (same : ∀ i, (B.test i).ordinary = thickenOrdinaryTest (O i)) :
    ControlledPacketTests F (0 : Space n) W ι where
  test i := sectionOf (B.test i) (O i) (same i)
  ordinary_forward_strip i z h1 h2 h3 := by
    have h := B.ordinary_forward_strip i z h1 h2 (by rw [same i]; exact h3)
    rw [same i] at h
    exact h
  ordinary_room_width i sign j z hz := by
    have h := B.ordinary_room_width i sign j z hz
    rw [same i] at h
    exact h
  anchorFloor := B.anchorFloor
  anchor_floor := B.anchor_floor
  startFloor := B.startFloor
  start_floor := B.start_floor
  polylogBound := B.polylogBound
  polylog_bound := B.polylog_bound
  bufferBound := B.bufferBound
  buffer_bound := B.buffer_bound
  free_rules := B.free_rules
  cap_control := B.cap_control
  commonBound := B.commonBound
  commonBound_positive := B.commonBound_positive
  smallJets := B.smallJets
  threshold := B.threshold
  logarithm_comparisons := B.logarithm_comparisons
  speed_comparisons := B.speed_comparisons
  gap_comparisons := B.gap_comparisons
  speed_gap_comparisons := B.speed_gap_comparisons
  comparisons_diverge := B.comparisons_diverge
  ordinary_jet_bound i j a ha u hu hcut := by
    have h := B.ordinary_jet_bound i j.castSucc a ha u (by rw [same i]; exact hu) hcut
    rwa [realJet_of_thicken (same i)] at h
  positive_jet_small L i j a ha hN u hu hcut hL := by
    have h := B.positive_jet_small L i j.castSucc a ha hN u (by rw [same i]; exact hu) hcut hL
    rwa [realJet_of_thicken (same i)] at h
  backgroundControl := B.backgroundControl
  background_domain := B.background_domain
  background_value := B.background_value
  background_reference := B.background_reference
  background_bound := B.background_bound
  geometry_bound := B.geometry_bound
  geometry_error := B.geometry_error
  geometry_error_bound := B.geometry_error_bound
  individual_return U hU hb i := by
    obtain ⟨start, hstart⟩ := B.individual_return (realOrdinaryProjection n ⁻¹' U)
      (hU.preimage (realOrdinaryProjection n).continuous)
      (by rw [Set.mem_preimage, realOrdinaryProjection_zero]; exact hb) i
    refine ⟨start, fun u hu => ?_⟩
    have h := hstart u hu
    rw [same i] at h
    have e : realOrdinaryProjection n ((thickenOrdinaryTest (O i)).real_reference u) = (O i).real_reference u := by
      funext j
      rw [realOrdinaryProjection_apply]
      change ordinaryZeroSection n ((O i).real_reference u) j.castSucc = _
      rw [ordinaryZeroSection_apply]
      simp [Fin.snoc_castSucc]
    rw [Set.mem_preimage, e] at h
    exact h
  ordinary_room_growth :=
    OrdinaryRoomGrowth.of_deriv_le B.ordinary_room_growth _ B.threshold id B.bufferBound
      B.buffer_bound 1 0 zero_le_one le_rfl (fun _ _ _ _ hz _ => hz) (fun _ _ _ _ _ h => h)
      (fun i sign j z hz _ _ => by
        rw [one_mul, add_zero]
        exact deriv_le_of_thicken (same i) ((B.test i).room_ordinary_range hz).1)
      (fun _ _ _ _ _ _ => le_rfl) (fun _ => le_rfl)
  ordinary_room_drift :=
    OrdinaryRoomDrift.of_le B.ordinary_room_drift _ id 1 zero_le_one (fun _ _ _ _ hz _ => hz)
      (fun i _ _ z _ _ => (drift_le_of_thicken (same i) z z.re).trans (one_mul _).symm.le) (fun _ => le_rfl)
  ordinary_derivative_taylor := B.ordinary_derivative_taylor.coordinates
    (fun _ _ _ => Set.Subset.rfl) le_rfl (fun i j => Or.inl ⟨j.castSucc, by
      funext z
      rw [same i]
      simp [sectionOf, thickenOrdinaryTest, complexOrdinarySection_apply, Fin.snoc_castSucc], by
      funext u
      rw [same i]
      simp [sectionOf, thickenOrdinaryTest, ordinaryZeroSection_apply, Fin.snoc_castSucc]⟩)

variable {ι : Type} {B : ControlledPacketTests F (0 : Space (n + 1)) (thickenPacketRequest W) ι}
  {O : ι → OrdinaryTest n (0 : Space n) W.jetOrder} {same : ∀ i, (B.test i).ordinary = thickenOrdinaryTest (O i)}

/-- The Taylor controls of the family hold on the section. -/
def taylorControl_section {M : ℕ} (T : OrdinaryTaylorControl B M) :
    OrdinaryTaylorControl (sectionFamily B O same) M where
  constant := T.constant
  constant_positive := T.constant_positive
  smallJets := T.smallJets
  real_jet_bound i j a ha u hu hf := by
    have h := T.real_jet_bound i j.castSucc a ha u (by rw [same i]; exact hu) hf
    rwa [realJet_of_thicken (same i)] at h
  positive_jet_small L i j a ha hM u hu hf hL := by
    have h := T.positive_jet_small L i j.castSucc a ha hM u (by rw [same i]; exact hu) hf hL
    rwa [realJet_of_thicken (same i)] at h
  comparison i sign band j u v huv hf := by
    have h := T.comparison i sign band j.castSucc u v huv hf
    have hval : (B.test i).ordinary.value ((u : ℂ) + Complex.I * v) j.castSucc =
        (O i).value ((u : ℂ) + Complex.I * v) j := by
      rw [same i]
      simp [thickenOrdinaryTest, complexOrdinarySection_apply, Fin.snoc_castSucc]
    have href : (fun w => ((B.test i).ordinary.real_reference w j.castSucc : ℂ)) =
        fun w => ((O i).real_reference w j : ℂ) := by
      funext w
      rw [same i]
      simp [thickenOrdinaryTest, ordinaryZeroSection_apply, Fin.snoc_castSucc]
    rw [hval, href] at h
    exact h

end Family

/-! ### Flag evaluations and servings read on the section -/

section Serving

variable {W : PacketRequest m n k (0 : Space n)} {U : PacketTest F (n + 1) (0 : Space (n + 1)) (thickenPacketRequest W)}
  {T : OrdinaryTest n (0 : Space n) W.jetOrder} {same : U.ordinary = thickenOrdinaryTest T}

/-- The flag evaluation of the old chart along a test on the section, read through the section; the cutoffs are the
visible rule on the old cutoff domains. -/
def sectionFlagEvaluation (E : PacketFlagEvaluation C U) : PacketFlagEvaluation (sectionCore C) (sectionOf U T same) where
  lift := E.lift
  root_lifts := E.root_lifts
  background sign j l := sectionLiftedEvaluation (funext (sectionOf_input U T same)) (E.background sign j l)
  logarithm sign j l := sectionLiftedEvaluation (funext (sectionOf_input U T same)) (E.logarithm sign j l)
  background_lift := by
    intro sign j l
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using E.background_lift sign j l
  logarithm_lift := by
    intro sign j l
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using E.logarithm_lift sign j l
  background_identity := by
    intro sign j l z hz
    exact (sectionLiftedEvaluation_jet (funext (sectionOf_input U T same)) (E.background sign j l) [] z).trans
      (E.background_identity sign j l z hz)
  logarithm_identity := by
    intro sign j l z hz
    exact (sectionLiftedEvaluation_jet (funext (sectionOf_input U T same)) (E.logarithm sign j l) [] z).trans
      (E.logarithm_identity sign j l z hz)
  cutoffDomain := E.cutoffDomain
  cutoff c := visibleEvaluation (E.cutoff c).lift (E.cutoffDomain c) (sectionOf U T same).input

theorem sectionFlagEvaluation_lift (E : PacketFlagEvaluation C U) :
    (sectionFlagEvaluation (same := same) E).lift = E.lift := rfl

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order n₁ : ℕ}
  {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}
  {X : FrameTrials (sectionCore C) near order A}

/-- A serving of the pushed trials by the old chart at the thickened request, read on the section. -/
def sectionServing {κ : Type} {index : κ → ι}
    (S : FrameServing C mark power (thickenPacketRequest W) (X.sectionPush.reindex index)) :
    FrameServing (sectionCore C) mark power W (X.reindex index) where
  actual := sectionFamily S.actual (fun a => X.tests.test W.jetOrder (index a)) S.ordinary
  free_log := S.free_log
  anchor := S.anchor
  marks := S.marks
  free_reference := S.free_reference
  joins := S.joins
  side_power := S.side_power
  buffers := S.buffers
  ordinary _ := rfl
  started := S.started
  before := S.before
  references i t ht := by
    have h := S.references i t ht
    rw [sectionOf_source (S.actual.test i) (X.tests.test W.jetOrder (index i)) (S.ordinary i) t] at h
    exact h
  logarithm_eq := S.logarithm_eq
  rate_eq := S.rate_eq
  usable := S.usable
  clear := S.clear
  ready := S.ready
  angular := S.angular
  taylor := S.taylor.map fun T => taylorControl_section T
  seed i := sectionFlagEvaluation (same := S.ordinary i) (S.seed i)
  lifts := S.lifts
  real_lift i sign t ht := by
    have h := S.real_lift i sign t ht
    rw [sectionOf_source (S.actual.test i) (X.tests.test W.jetOrder (index i)) (S.ordinary i) t] at h
    exact h
  growth := S.growth
  growth_pos := S.growth_pos
  grows i r := by
    have e : (X.sectionPush.reindex index).input i = complexZeroSection n k ((X.reindex index).input i) :=
      X.sectionPush_input (index i)
    have g : GrowthAt F ((C.logarithm ((X.reindex index).sign i) ((X.reindex index).band i)
        ((X.reindex index).band i)).value r.representative) ((X.sectionPush.reindex index).input i)
        ((X.reindex index).band i) S.growth
        (((A.reindex index).test i).path.referenceLog ((X.reindex index).band i) ((X.reindex index).point i).re) :=
      S.grows i ⟨r.representative, by rw [e]; exact r.contains, r.same_lift⟩
    rw [e] at g
    exact growthAt_section S.growth_pos.le g

end Serving

/-! ### The service of the frame on the section -/

theorem section_mem_larger (R : OrdinaryRoom n (0 : Space n)) {x : ComplexSpace n} (hx : x ∈ R.larger) :
    complexOrdinarySection n x ∈ (thickenOrdinaryRoom R).larger := by
  have h : x ∈ (pullbackOrdinaryRoom (thickenOrdinaryRoom R)).larger := by
    rw [pullback_thicken_larger]
    exact hx
  exact h

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}

theorem servesTrialsAt_section {near : Set (ComplexSpace (n + 1))} {jets : ℕ} {W : PacketRequest m n k (0 : Space n)}
    {side lead : ℝ} (h : ServesTrialsAt C mark order power near jets (thickenPacketRequest W) side lead) :
    ServesTrialsAt (sectionCore C) mark order power (complexOrdinarySection n ⁻¹' near) jets W side lead := by
  intro n₁ b₁ R₁ ι A hside hjoin hjet htaylor hback hrooms hexplicit inner hinner hpower near' X hnear hlarger
  obtain ⟨far, hfar, hserve⟩ := h A hside hjoin hjet htaylor hback hrooms hexplicit inner hinner hpower X.sectionPush
    (by rintro _ ⟨y, hy, rfl⟩; exact hnear hy) (by rintro _ ⟨y, hy, rfl⟩; exact section_mem_larger _ (hlarger hy))
  refine ⟨far, hfar, fun κ index hserved => ?_⟩
  obtain ⟨S, hstart, hlead⟩ := hserve κ index (fun a => (hserved a).sectionPush)
  refine ⟨sectionServing S, fun a => ?_, fun step hs a hl => ?_⟩
  · exact hstart a
  · exact hlead step hs a hl.sectionPush

theorem thicken_withBackstep (W : PacketRequest m n k (0 : Space n)) (back : ℝ) (longer : W.backstep ≤ back) :
    thickenPacketRequest (W.withBackstep back longer) = (thickenPacketRequest W).withBackstep back longer := rfl

theorem servesFrameAt_section {W : PacketRequest m n k (0 : Space n)}
    (h : ServesFrameAt C mark order power (thickenPacketRequest W)) :
    ServesFrameAt (sectionCore C) mark order power W := by
  obtain ⟨lead, hlead, hall⟩ := h
  refine ⟨lead, hlead, fun W' same below => ?_⟩
  obtain ⟨near, side, jets, hopen, hb, hs⟩ := hall (thickenPacketRequest W') (sameBeforeCeiling_thicken same) below
  refine ⟨complexOrdinarySection n ⁻¹' near, side, jets, hopen.preimage (complexOrdinarySection n).continuous, ?_,
    servesTrialsAt_section (W := W') hs⟩
  rw [Set.mem_preimage, complexify_zero_section]
  exact hb

theorem servesFrame_section (h : ServesFrame C mark order power) : ServesFrame (sectionCore C) mark order power := by
  intro T
  obtain ⟨ceiling, positive, all⟩ := h T
  exact ⟨ceiling, positive, fun W jet taylor below =>
    servesFrameAt_section (all (thickenPacketRequest W) jet taylor below)⟩

theorem firstMarks_section (h : FirstMarks C mark) : FirstMarks (sectionCore C) mark :=
  fun φ sign x hx => h φ sign (sectionInputMap x) hx

theorem chartFrameServed_section (h : ChartFrameServed C) : ChartFrameServed (sectionCore C) := by
  obtain ⟨mark, order, power, room, serves, first⟩ := h
  exact ⟨mark, order, power, room, (fun p low high => servesFrame_section (serves p low high)), firstMarks_section first⟩

/-! ### Slow backgrounds and the served chart -/

theorem slowBackgrounds_section (h : SlowBackgrounds C) : SlowBackgrounds (sectionCore C) := by
  intro J
  obtain ⟨near, jets, hnear, hall⟩ := h J
  refine ⟨complexOrdinarySection n ⁻¹' near, jets,
    ⟨hnear.opened.preimage (complexOrdinarySection n).continuous, ?_, fun x hx => ?_⟩, ?_⟩
  · rw [Set.mem_preimage, complexify_zero_section]
    exact hnear.contains
  · refine hnear.real (ordinaryZeroSection n x) ?_
    rw [complexify_ordinaryZeroSection]
    exact hx
  · intro n₁ b₁ R₁ ι A hj ht htuned O box hbox hsub hrange hslow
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

/-- The served chart of the zero section: the section chart with the marks, the order and the power of the old one.
Source: `04-calculus.tex:36–77,95–127,223–241,663–694,1089–1105`. -/
def sectionServedChart (V : ServedChart C) : ServedChart (sectionCore C) where
  chart := sectionCore V.chart
  background := congrArg (fun g sign j l => (g sign j l).linearPullback (complexZeroSection n k)) V.background
  logarithm := congrArg (fun g sign j l => (g sign j l).linearPullback (complexZeroSection n k)) V.logarithm
  lift x hx := V.lift (sectionInputMap x) hx
  level := V.level
  level_nonneg := V.level_nonneg
  region := V.region
  slow := slowBackgrounds_section V.slow
  served := chartFrameServed_section V.served
  mark := V.mark
  order := V.order
  power := V.power
  room := V.room
  serves_at_power p low high := servesFrame_section (V.serves_at_power p low high)
  first_mark := firstMarks_section V.first_mark

theorem sectionServedChart_chart (V : ServedChart C) : (sectionServedChart V).chart = sectionCore V.chart := rfl

/-- The zero section of a list with answers over a served chart has a joint law over the section core.
Source: `04-calculus.tex:34–77,95–134,223–241,1068–1105`; `05-elimination.tex:723–748`. -/
theorem sectionJointLaw_of_served (joint : AnsweredJointLaw) {s : ℕ} (V : ServedChart C)
    (Y : Fin s → FrameAtom C) (regime : Nonempty (PacketRegimeWitness C))
    (room : ∀ e, C.realDomain ⊆ (Y e).core.realDomain) (coherent : ∀ e, Coherent (Y e).core)
    (answers : ∃ G : Fin s → PacketRequest m (n + 1) k (0 : Space (n + 1)) → ℝ,
      (∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) ∧ Nonempty (ListAnswers V Y G)) :
    JointLaw (sectionCore C) (fun e => sectionFrameAtom (Y e)) :=
  sectionJointLaw_of_answers joint V Y regime room coherent answers (sectionServedChart V) rfl rfl rfl

#print axioms growthAt_section
#print axioms StripTests.sectionPush
#print axioms FrameTrials.sectionPush
#print axioms sectionFamily
#print axioms taylorControl_section
#print axioms sectionFlagEvaluation
#print axioms sectionServing
#print axioms servesTrialsAt_section
#print axioms servesFrame_section
#print axioms slowBackgrounds_section
#print axioms sectionServedChart
#print axioms sectionJointLaw_of_served

end Hilbert16.CleanRoom.SectionLaw
