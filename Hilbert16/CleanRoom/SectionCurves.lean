import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.SectionEstimates
import Hilbert16.CleanRoom.SectionRequests
import Hilbert16.CleanRoom.SectionRoomFits
import Hilbert16.CleanRoom.SectionSlab
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OrdinaryProducers.SectionBounds
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionTest
import Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplay.Blocks
import Hilbert16.RequestRooms.AngularRooms
/-! # Slow curves, carried families and Taylor controls on the zero section

A slow real curve of the section chart is a slow real curve of the old chart through its section, in
the section image of its box: the section is linear and does not increase norms, and the real input
of the curve over a free path is the section of the real input. So good inputs met by every old curve
are met, on the section, by every curve of the section chart. A pushed family has the paths, rooms and
geometry of the family; its ordinary tests are the thickened tests, whose inserted coordinate is zero.
So it is in the angular rooms and keeps the Taylor controls of the family.
Source: `03-separation.tex:149–172`; `04-calculus.tex:36–77,101–127,1089–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Hilbert16.Blueprint Hilbert16.OrdinaryProducers
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-! ### Curves -/

theorem freePathInput_section (P : FreePath F) (x : ℝ → Space n) (t : ℝ) :
    freePathInput P (fun s => ordinaryZeroSection n (x s)) t = sectionInputMap (freePathInput P x t) := by
  rw [sectionInputMap_apply]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [freePathInput, sectionInputPoint, ordinaryZeroSection_apply]
    · simp [freePathInput, sectionInputPoint, ordinaryZeroSection_apply]
  · simp [freePathInput, sectionInputPoint]

theorem norm_ordinaryZeroSection_le (y : Space n) : ‖ordinaryZeroSection n y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  rw [ordinaryZeroSection_apply]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simpa [Fin.snoc_castSucc] using norm_le_pi_norm y i

theorem complexify_ordinaryZeroSection (y : Space n) :
    complexify (ordinaryZeroSection n y) = complexOrdinarySection n (complexify y) :=
  (complexOrdinarySection_ofReal n y).symm

theorem iteratedDeriv_ordinaryZeroSection {x : ℝ → Space n} {u : ℝ} {a : ℕ} (h : ContDiffAt ℝ a x u) :
    iteratedDeriv a (fun s => ordinaryZeroSection n (x s)) u = ordinaryZeroSection n (iteratedDeriv a x u) := by
  have key := (ordinaryZeroSection n).iteratedFDeriv_comp_left h (i := a) le_rfl
  have value := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin a => ℝ) (Space (n + 1)) =>
    T fun _ => (1 : ℝ)) key
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at value
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  exact value

/-- A slow real curve of the section chart is a slow real curve of the chart through its section. -/
theorem realCurve_section {C : PacketCore Tag F (n + 1) 0} {P : FreePath F} {x : ℝ → Space n}
    {box : Set (ComplexSpace n)} {order : ℕ} {M u : ℝ} (h : RealCurveAt (sectionCore C) P x box order M u) :
    RealCurveAt C P (fun s => ordinaryZeroSection n (x s)) (complexOrdinarySection n '' box) order M u where
  smooth := (ordinaryZeroSection n).contDiff.contDiffAt.comp u h.smooth
  inside := ⟨complexify (x u), h.inside, (complexify_ordinaryZeroSection (x u)).symm⟩
  jets a ha hle := by
    rw [iteratedDeriv_ordinaryZeroSection (h.smooth.of_le (by exact_mod_cast hle))]
    exact (norm_ordinaryZeroSection_le _).trans (h.jets a ha hle)
  real_room := by
    rw [freePathInput_section]
    exact h.real_room
  background := by
    rw [freePathInput_section]
    exact h.background

/-- The sweeps of a chart read through its zero section, on a chart equal to the section chart: the same lattices on
the section inputs, the same owners, in the preimage of the neighbourhood. Every slow real curve of the section chart
is one of the chart through the section, so the floors and controls of the sweeps pass. -/
def sectionSweeps {C : PacketCore Tag F (n + 1) 0} {σ : Type} (S : CurveSweeps C σ) {C' : PacketCore Tag F n 0}
    (h : C' = sectionCore C) : CurveSweeps C' σ where
  value c x := S.value c (sectionInputMap x)
  owner := S.owner
  offset := S.offset
  period := S.period
  period_positive := S.period_positive
  near := complexOrdinarySection n ⁻¹' S.near
  near_open := S.near_open.preimage (complexOrdinarySection n).continuous
  near_mem := by
    change complexOrdinarySection n (complexify (0 : Space n)) ∈ S.near
    rw [complexify_zero_section]
    exact S.near_mem
  order := S.order
  far A hj ht htuned box hbox hsub M := by
    subst h
    obtain ⟨constant, hc, hcurves⟩ := S.far A hj ht htuned (complexOrdinarySection n '' box)
      (hbox.image (complexOrdinarySection n).continuous) (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy) M
    refine ⟨constant, hc, fun X V => ?_⟩
    obtain ⟨H, hH, hpaths⟩ := hcurves X V
    refine ⟨H, hH, fun i x a L hstart hcurve c s t hs ht' => ?_⟩
    obtain ⟨y, hy, hy', data⟩ := hpaths i (fun u => ordinaryZeroSection n (x u)) a L hstart
      (fun u hu => ⟨(hcurve u hu).1, realCurve_section (hcurve u hu).2⟩) c s t hs ht'
    refine ⟨y, hy, hy', fun u hu => ?_⟩
    obtain ⟨value, rest⟩ := data u hu
    refine ⟨?_, rest⟩
    rw [value, freePathInput_section]

/-- Good inputs which every old curve meets, band by band, are met, on the section, by every curve of the section
chart. -/
theorem meetsCurves_section {C : PacketCore Tag F (n + 1) 0}
    {Good : (ℂ → Fin k → ℂ) → Option (Fin m) → Set (Space ((n + 1) + k))}
    {near : Set (ComplexSpace (n + 1))} {order : ℕ} {length Cw : ℝ} (h : MeetsCurves C Good near order length Cw) :
    MeetsCurves (sectionCore C) (fun f o => sectionInputMap ⁻¹' Good f o) (complexOrdinarySection n ⁻¹' near) order
      length Cw := by
  intro n₁ b₁ R₁ ι A hj ht htuned box hbox hsub M
  obtain ⟨far, hfar, hmeet⟩ := h A hj ht htuned (complexOrdinarySection n '' box)
    (hbox.image (complexOrdinarySection n).continuous) (by rintro _ ⟨y, hy, rfl⟩; exact hsub hy) M
  refine ⟨far, hfar, fun i x a hstart hcurve => ?_⟩
  obtain ⟨u, hu, good⟩ := hmeet i (fun s => ordinaryZeroSection n (x s)) a hstart
    (fun v hv => ⟨(hcurve v hv).1, realCurve_section (hcurve v hv).2⟩)
  refine ⟨u, hu, ⟨?_, fun j hj active v hv window => ?_⟩⟩
  · have := good.column
    rw [freePathInput_section] at this
    exact this
  · have := good.window j hj active v hv window
    rw [freePathInput_section] at this
    exact this

/-! ### Pushed families -/

section Pushed

variable {W : PacketRequest m (n + 1) k (0 : Space (n + 1))} {ι : Type}

theorem inAngularRooms_push {A : ControlledPacketTests F (0 : Space n) (pullbackPacketRequest W) ι}
    (h : A.InAngularRooms) : (pushControlledTests A).InAngularRooms := h

theorem frameReferences_push {C : PacketCore Tag F (n + 1) 0}
    {A : ControlledPacketTests F (0 : Space n) (pullbackPacketRequest W) ι} (h : FrameReferences (sectionCore C) A) :
    FrameReferences C (pushControlledTests A) := by
  intro i t ht
  have hp := packetRealSourcePath_section (W := W) (reqs := (pullbackPacketRequest W).ordinaryDomainRequirements)
    (T := A.test i) t
  change packetRealSourcePath (sectionPacketTest (A.test i)) t ∈ C.realDomain ∧
    (A.test i).path.referenceBackground t = C.realBackgroundFunction (packetRealSourcePath (sectionPacketTest (A.test i)) t)
  rw [show packetRealSourcePath (sectionPacketTest (A.test i)) t = sectionInputMap (packetRealSourcePath (A.test i) t)
    from hp]
  exact h i t ht

theorem realTaylor_zero (M : ℕ) (u v : ℝ) : realTaylor M (fun _ : ℝ => (0 : ℂ)) u v = 0 := by
  unfold realTaylor
  simp [realJet_const_zero]

/-- The Taylor controls of a family hold for its push. -/
def taylorControl_push {A : ControlledPacketTests F (0 : Space n) (pullbackPacketRequest W) ι} {M : ℕ}
    (T : OrdinaryTaylorControl A M) : OrdinaryTaylorControl (pushControlledTests A) M where
  constant := T.constant
  constant_positive := T.constant_positive
  smallJets := T.smallJets
  real_jet_bound i j a ha u hu hf := by
    refine Fin.lastCases ?_ (fun c => ?_) j
    · change ‖realJet a (fun v => ((thickenOrdinaryTest (A.test i).ordinary).real_reference v (Fin.last n) : ℂ)) u‖ ≤ _
      rw [thickenOrdinary_realJet_last]
      simpa using T.constant_positive.le
    · change ‖realJet a (fun v => ((thickenOrdinaryTest (A.test i).ordinary).real_reference v c.castSucc : ℂ)) u‖ ≤ _
      rw [thickenOrdinary_realJet_cast]
      exact T.real_jet_bound i c a ha u hu hf
  positive_jet_small L i j a ha hM u hu hf hL := by
    refine Fin.lastCases ?_ (fun c => ?_) j
    · change ‖realJet a (fun v => ((thickenOrdinaryTest (A.test i).ordinary).real_reference v (Fin.last n) : ℂ)) u‖ ≤ _
      rw [thickenOrdinary_realJet_last]
      simpa using (T.smallJets L).nonnegative u
    · change ‖realJet a (fun v => ((thickenOrdinaryTest (A.test i).ordinary).real_reference v c.castSucc : ℂ)) u‖ ≤ _
      rw [thickenOrdinary_realJet_cast]
      exact T.positive_jet_small L i c a ha hM u hu hf hL
  comparison i sign band j u v huv hf := by
    refine Fin.lastCases ?_ (fun c => ?_) j
    · have hval : (thickenOrdinaryTest (A.test i).ordinary).value ((u : ℂ) + Complex.I * v) (Fin.last n) = 0 := by
        simp [thickenOrdinaryTest, complexOrdinarySection_apply]
      have href : (fun w => ((thickenOrdinaryTest (A.test i).ordinary).real_reference w (Fin.last n) : ℂ)) =
          fun _ => (0 : ℂ) := by
        funext w
        simp [thickenOrdinaryTest, ordinaryZeroSection_apply]
      change ‖(thickenOrdinaryTest (A.test i).ordinary).value ((u : ℂ) + Complex.I * v) (Fin.last n) -
        realTaylor M (fun w => ((thickenOrdinaryTest (A.test i).ordinary).real_reference w (Fin.last n) : ℂ)) u v‖ ≤ _
      rw [hval, href, realTaylor_zero, sub_zero, norm_zero]
      exact mul_nonneg T.constant_positive.le (pow_nonneg (abs_nonneg _) _)
    · have hval : (thickenOrdinaryTest (A.test i).ordinary).value ((u : ℂ) + Complex.I * v) c.castSucc =
          (A.test i).ordinary.value ((u : ℂ) + Complex.I * v) c := by
        simp [thickenOrdinaryTest, complexOrdinarySection_apply, Fin.snoc_castSucc]
      have href : (fun w => ((thickenOrdinaryTest (A.test i).ordinary).real_reference w c.castSucc : ℂ)) =
          fun w => ((A.test i).ordinary.real_reference w c : ℂ) := by
        funext w
        simp [thickenOrdinaryTest, ordinaryZeroSection_apply, Fin.snoc_castSucc]
      change ‖(thickenOrdinaryTest (A.test i).ordinary).value ((u : ℂ) + Complex.I * v) c.castSucc -
        realTaylor M (fun w => ((thickenOrdinaryTest (A.test i).ordinary).real_reference w c.castSucc : ℂ)) u v‖ ≤ _
      rw [hval, href]
      exact T.comparison i sign band c u v huv hf

end Pushed

#print axioms meetsCurves_section
#print axioms frameReferences_push
#print axioms taylorControl_push

end Hilbert16.CleanRoom.SectionLaw
