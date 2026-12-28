import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.ErrorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections.Analytic
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections.Presentation
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections.Slots
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotFactor
import Hilbert16.MixedLayers.Weighted.Pending.FastTrueAnalyticWide
import Hilbert16.MixedLayers.Weighted.Pending.RoomVerticalSegment
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioCorrections
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioCorrections.Identities
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioRegular
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioShape
import Hilbert16.MixedLayers.Weighted.Pending.SmallRatioUnitShape
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.MixedLayers.Weighted.PreChart
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem room_domain_isOpen {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hheight : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) hheight).inter
      (isOpen_lt hheight (B.continuous_upper.comp Complex.continuous_re)))

private theorem logarithm_differentiableAt {P : FreePath F} (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) (l : Fin m) :
    DifferentiableAt ℝ ((geometry.determination sign j).logarithm l) z := by
  have hdom := geometry.domain_inside sign j hz
  have hd := ((geometry.determination sign j).logarithm_smooth l).differentiableOn (by simp) z hdom
  exact hd.differentiableAt ((geometry.determination sign j).domain_open.mem_nhds hdom)

private theorem logarithms_eq_of_background {P : FreePath F} (geometry : AngularGeometry P)
    {sign sign' : Bool} {j j' : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) (hz' : z ∈ (geometry.room sign' j').domain)
    (hbackground : ∀ l, (geometry.determination sign j).background z l =
      (geometry.determination sign' j').background z l) (l : Fin m) :
    (geometry.determination sign j).logarithm l z =
      (geometry.determination sign' j').logarithm l z := by
  let V := geometry.determination sign j
  let W := geometry.determination sign' j'
  have hV := geometry.domain_inside sign j hz
  have hW := geometry.domain_inside sign' j' hz'
  have h : ∀ d : ℕ, ∀ r : Fin m, m - r.val = d → V.logarithm r z = W.logarithm r z := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r hr
      by_cases hfree : r ∈ Set.range F.freeNode
      · obtain ⟨t, rfl⟩ := hfree
        exact (V.free_identity z hV t).trans (W.free_identity z hW t).symm
      · rw [V.dependency_identity z hV r hfree, W.dependency_identity z hW r hfree, hbackground r]
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        by_cases hrs : r < s
        · have hs : m - s.val < d := by
            have := s.isLt
            change r.val < s.val at hrs
            omega
          rw [ih (m - s.val) hs s rfl]
        · simp only [F.triangular r s (le_of_not_gt hrs), Complex.ofReal_zero, zero_mul]
  exact h (m - l.val) l rfl

private theorem ordinaryPart_input {W : PacketRequest m n k b} (T : PacketTest F n b W) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext l
  simp [complexOrdinaryPart, PacketTest.input]

private theorem shiftFrom_zero (E : FlagChartExtension D) (ν : Space m) (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x = Complex.exp (-∑ l : Fin m, (ν l : ℂ) * flagScales E x l) := by
  unfold flagShiftFrom
  have hfun : (fun l : Fin m => if 0 ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) =
      fun l => (ν l : ℂ) * flagScales E x l := by
    funext l
    simp
  rw [hfun]

/-- The straight segment from a room point down to its real projection. -/
private def downSegment (z : ℂ) (t : ℝ) : ℂ :=
  (z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I

private theorem downSegment_zero (z : ℂ) : downSegment z 0 = (z.re : ℂ) := by
  apply Complex.ext <;> simp [downSegment]

private theorem downSegment_one (z : ℂ) : downSegment z 1 = z := by
  apply Complex.ext <;> simp [downSegment]

private theorem downSegment_re (z : ℂ) (t : ℝ) : (downSegment z t).re = z.re := by
  simp [downSegment]

private theorem downSegment_hasDeriv (z : ℂ) (t : ℝ) :
    HasDerivAt (downSegment z) ((z.im : ℂ) * Complex.I) t := by
  have hφ : HasDerivAt (fun s : ℝ => (z.re : ℂ) + ((s : ℂ) * (z.im : ℂ)) * Complex.I)
      ((z.im : ℂ) * Complex.I) t := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z.im : ℂ)).mul_const Complex.I).const_add
        (z.re : ℂ)
  have hfun : downSegment z = fun s : ℝ => (z.re : ℂ) + ((s : ℂ) * (z.im : ℂ)) * Complex.I := by
    funext s
    apply Complex.ext <;> simp [downSegment]
  exact hφ.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)

/-- One logarithm on the union of the rooms of one side. Background agreement makes the room irrelevant. -/
private def gluedLog {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) (l : Fin m) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ j, z ∈ (T.geometry.room sign j).domain then
    (T.geometry.determination sign h.choose).logarithm l z else 0

private theorem gluedLog_eq {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (l : Fin m) :
    gluedLog T sign l z = (T.geometry.determination sign j).logarithm l z := by
  have h : ∃ j, z ∈ (T.geometry.room sign j).domain := ⟨j, hz⟩
  rw [gluedLog, dite_eq_left h]
  exact logarithms_eq_of_background T.geometry h.choose_spec hz
    (fun r => (hrooms.1 sign h.choose z h.choose_spec r).trans
      (hrooms.1 sign j z hz r).symm) l

private theorem vertical_re_gap {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j l : Fin m}
    (hjl : j ≤ l) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    |(gluedLog T sign l z).re - (gluedLog T sign l (z.re : ℂ)).re| ≤
      |z.im| * T.geometry.error.value z.re * T.path.rate l z.re := by
  classical
  let G := T.geometry
  let f : ℝ → ℝ := fun t => (gluedLog T sign l (downSegment z t)).re
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f t ∧
      ‖deriv f t‖ ≤ |z.im| * G.error.value z.re * T.path.rate l z.re := by
    intro t ht
    obtain ⟨j', hj', hmem⟩ := room_vertical_segment G hz ht
    have hret : j' ≤ l := hj'.trans hjl
    let g : ℂ → ℝ := fun w => ((G.determination sign j').logarithm l w).re
    have hgd : DifferentiableAt ℝ g (downSegment z t) :=
      Complex.reCLM.differentiableAt.comp _ (logarithm_differentiableAt G hmem l)
    have hγ := downSegment_hasDeriv z t
    have hd := hgd.hasFDerivAt.comp_hasDerivAt t hγ
    have heq : f =ᶠ[𝓝 t] fun s => g (downSegment z s) := by
      have hopen := (room_domain_isOpen (G.room sign j')).mem_nhds hmem
      have hnear := hγ.continuousAt.tendsto.eventually hopen
      filter_upwards [hnear] with s hs
      exact congrArg Complex.re (gluedLog_eq E T hrooms hs l)
    have hdf : HasDerivAt f (fderiv ℝ g (downSegment z t) ((z.im : ℂ) * Complex.I)) t :=
      hd.congr_of_eventuallyEq heq
    refine ⟨hdf.differentiableAt, ?_⟩
    have hsmul : (z.im : ℂ) * Complex.I = z.im • Complex.I := by simp
    have hlin := (fderiv ℝ g (downSegment z t)).map_smul z.im Complex.I
    rw [hdf.deriv, hsmul, hlin, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hs := G.vertical_real_speed sign j' l (downSegment z t) hret hmem
    rw [downSegment_re] at hs
    have hfd : |fderiv ℝ g (downSegment z t) Complex.I| ≤
        G.error.value z.re * T.path.rate l z.re := by
      simpa [g] using hs
    have hmul := mul_le_mul_of_nonneg_left hfd (abs_nonneg z.im)
    rwa [← mul_assoc] at hmul
  have hvar := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hbound t ht).1) (fun t ht => (hbound t ht).2)
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
  rw [Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), mul_one] at hvar
  have hends : f 1 - f 0 = (gluedLog T sign l z).re - (gluedLog T sign l (z.re : ℂ)).re := by
    change (gluedLog T sign l (downSegment z 1)).re -
      (gluedLog T sign l (downSegment z 0)).re = _
    rw [downSegment_one, downSegment_zero]
  rw [hends] at hvar
  exact hvar

private def rootIndex (j : Fin m) (hj : 0 < j.val) : Fin m := ⟨0, by omega⟩

private theorem glued_im_lt_pi_div_two {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j l : Fin m}
    (hjl : j ≤ l) (hj : 0 < j.val) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(gluedLog T sign l (downSegment z t)).im| < Real.pi / 2 := by
  classical
  let G := T.geometry
  let f : ℝ → ℝ := fun s => (gluedLog T sign l (downSegment z s)).im
  have hcos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < Real.cos (f s) := by
    intro s hs
    obtain ⟨j', hj', hmem⟩ := room_vertical_segment G hz hs
    have hret : j' ≤ l := hj'.trans hjl
    have hlog : gluedLog T sign l (downSegment z s) =
        (G.determination sign j').logarithm l (downSegment z s) :=
      gluedLog_eq E T hrooms hmem l
    have hstart : (G.room sign j').start < z.re := by
      rw [G.common_start sign j', ← G.common_start sign j]
      exact hz.1
    have hposLog : 1 < T.path.referenceLog l z.re :=
      G.reference_positive sign j' l z.re hstart
    have hbuf := G.retained_buffer sign j' l (downSegment z s) hret hmem
    rw [downSegment_re] at hbuf
    have hden : 0 < 1 + T.path.referenceLog l z.re := by linarith
    have hscale : 0 < T.path.scale l z.re := by
      simpa [FreePath.scale] using Real.exp_pos (T.path.referenceLog l z.re)
    have hpos : 0 < ((G.determination sign j').scale l (downSegment z s)).re :=
      lt_of_lt_of_le (div_pos hscale (pow_pos hden _)) hbuf
    rw [BandDetermination.scale, Complex.exp_re] at hpos
    have hexp : 0 < Real.exp (((G.determination sign j').logarithm l (downSegment z s)).re) :=
      Real.exp_pos _
    have hmul := (mul_pos_iff_of_pos_left hexp).mp hpos
    have him : f s = ((G.determination sign j').logarithm l (downSegment z s)).im := by
      change (gluedLog T sign l (downSegment z s)).im = _
      exact congrArg Complex.im hlog
    rw [him]
    exact hmul
  have hf0 : f 0 = 0 := by
    let j0 : Fin m := rootIndex j hj
    have hstart : (G.room sign j0).start < z.re := by
      rw [G.common_start sign j0, ← G.common_start sign j]
      exact hz.1
    have hroot : (z.re : ℂ) ∈ (G.room sign j0).domain :=
      G.root_ray j0 rfl sign z.re hstart
    have h0le : j0 ≤ l := by
      have hval : j0.val = 0 := rfl
      rw [Fin.le_def, hval]
      exact Nat.zero_le _
    have hzero : ((G.determination sign j0).logarithm l (z.re : ℂ)).im = 0 := by
      have him := G.angular_imaginary sign j0 l (z.re : ℂ) h0le hroot
      have habs : |((G.determination sign j0).logarithm l (z.re : ℂ)).im| ≤ 0 := by
        simpa using him
      exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
    change (gluedLog T sign l (downSegment z 0)).im = 0
    rw [downSegment_zero, gluedLog_eq E T hrooms hroot l, hzero]
  have hcont : ContinuousOn f (Icc (0 : ℝ) 1) := by
    intro s hs
    obtain ⟨j', _, hmem⟩ := room_vertical_segment G hz hs
    let φ : ℝ → ℝ := fun u => ((G.determination sign j').logarithm l (downSegment z u)).im
    have hloc : f =ᶠ[𝓝 s] φ := by
      have hopen := (room_domain_isOpen (G.room sign j')).mem_nhds hmem
      have hnear := (downSegment_hasDeriv z s).continuousAt.tendsto.eventually hopen
      filter_upwards [hnear] with u hu
      exact congrArg Complex.im (gluedLog_eq E T hrooms hu l)
    have hdom : downSegment z s ∈ (G.determination sign j').domain :=
      G.domain_inside sign j' hmem
    have hlog : ContinuousAt ((G.determination sign j').logarithm l) (downSegment z s) :=
      ((G.determination sign j').logarithm_smooth l).continuousOn.continuousAt
        ((G.determination sign j').domain_open.mem_nhds hdom)
    have hφ : ContinuousAt φ s :=
      (Complex.continuous_im.continuousAt.comp hlog).comp (downSegment_hasDeriv z s).continuousAt
    exact (hφ.congr_of_eventuallyEq hloc).continuousWithinAt
  by_contra hbad
  have hge : Real.pi / 2 ≤ |f t| := not_lt.mp hbad
  have hpi : 0 ≤ Real.pi / 2 := div_nonneg Real.pi_nonneg zero_le_two
  rcases le_or_gt 0 (f t) with hnn | hneg
  · have hbig : Real.pi / 2 ≤ f t := by rwa [abs_of_nonneg hnn] at hge
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
    have hsurj := intermediate_value_Icc ht.1 (hcont.mono hsub)
    have hmem : Real.pi / 2 ∈ Icc (f 0) (f t) := ⟨by simp [hf0, hpi], hbig⟩
    obtain ⟨s, hs, hsval⟩ := hsurj hmem
    have hcos0 : Real.cos (f s) = 0 := by
      rw [hsval]
      exact Real.cos_pi_div_two
    exact (hcos s ⟨hs.1, hs.2.trans ht.2⟩).ne' hcos0
  · have hbig : f t ≤ -(Real.pi / 2) := by
      rw [abs_of_neg hneg] at hge
      linarith
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
    have hsurj := intermediate_value_Icc' ht.1 (hcont.mono hsub)
    have hmem : -(Real.pi / 2) ∈ Icc (f t) (f 0) := ⟨hbig, by simpa [hf0] using neg_nonpos.mpr hpi⟩
    obtain ⟨s, hs, hsval⟩ := hsurj hmem
    have hcos0 : Real.cos (f s) = 0 := by
      rw [hsval, Real.cos_neg, Real.cos_pi_div_two]
    exact (hcos s ⟨hs.1, hs.2.trans ht.2⟩).ne' hcos0

private theorem firstIndex_eq_find {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν = Nat.find h := by
  classical
  unfold flagFirstIndex
  exact dite_eq_left h

private theorem inverseExponent_eq {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) :
    (smallBasePres g (fastChartData A) ν hν).exponent
        (fastPoleRatio g (fastExtension D)).inverseSlot = F.coefficient g.ratioNode := by
  classical
  have hinv : (fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot) =
      (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g) := by
    change (fastSlotEquiv g).symm
        ((fastSlotEquiv g) (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g)) = _
    exact Equiv.symm_apply_apply (fastSlotEquiv g) _
  change smallSlotExponent g ν
      ((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1 = _
  rw [hinv]
  simp [smallSlotExponent, fastSlotExponent]

private theorem inverse_not_early {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) {j : ℕ}
    (hj : j ≤ g.ratioNode.val) :
    ¬ (smallBasePres g (fastChartData A) ν hν).Early j
        (fastPoleRatio g (fastExtension D)).inverseSlot := by
  classical
  let v : Space m := F.coefficient g.ratioNode
  have hex : ∃ l : ℕ, ∃ hl : l < m, v ⟨l, hl⟩ ≠ 0 :=
    ⟨g.retirementNode.val, g.retirementNode.isLt, by
      simpa [v] using ne_of_gt g.retirement_pos⟩
  have hfind : Nat.find hex = g.retirementNode.val := by
    have hle := (Nat.find_spec hex).1
    have hle' : Nat.find hex ≤ g.retirementNode.val :=
      Nat.find_min' hex ⟨g.retirementNode.isLt, by simpa [v] using ne_of_gt g.retirement_pos⟩
    have hnot : ¬ Nat.find hex < g.retirementNode.val := by
      intro hlt
      have hz : v ⟨Nat.find hex, hle⟩ = 0 := by
        simpa [v] using g.retirement_before ⟨Nat.find hex, hle⟩ hlt
      exact (Nat.find_spec hex).2 hz
    omega
  have hfirst : flagFirstIndex v = g.retirementNode.val := by
    rw [firstIndex_eq_find hex, hfind]
  unfold FlagPresentation.Early
  rw [inverseExponent_eq g ν hν, hfirst]
  have hrt : g.ratioNode.val < g.retirementNode.val :=
    Fin.lt_def.mp g.ratio_lt_retirement
  omega

/-- At a room point the inverse-slot argument is the reciprocal of the ratio-node scale. -/
private theorem inverse_argument_mul_scale {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b}
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hbg : ∀ l, (T.geometry.determination sign j).background z l =
      (fastExtension D).background (T.ordinary.value z) l) :
    (smallBasePres g (fastChartData A) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot (T.input z) *
      flagScales (fastExtension D) (T.input z) g.ratioNode = 1 := by
  classical
  let E : FlagChartExtension D := fastExtension D
  let i : Fin m := g.ratioNode
  let x : ComplexSpace (n + k) := T.input z
  let Z : Fin m → ℂ := flagScales E x
  let det := T.geometry.determination sign j
  have hdom : z ∈ det.domain := T.geometry.domain_inside sign j hz
  have hZ : ∀ l, Z l = det.scale l z := fun l => flagScales_input_eq_scale E T hz hbg l
  have hdepNode : i ∉ Set.range F.freeNode := g.ratio_dependent
  have hi' : Z i = Complex.exp (∑ l, (F.coefficient i l : ℂ) * Z l +
      E.background (complexOrdinaryPart x) i) := by
    rw [hZ i, BandDetermination.scale, det.dependency_identity z hdom i hdepNode]
    apply congrArg Complex.exp
    have hsum : ∑ l, (F.coefficient i l : ℂ) * Complex.exp (det.logarithm l z) =
        ∑ l, (F.coefficient i l : ℂ) * Z l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hZ l, BandDetermination.scale]
    have hbg' : det.background z i = E.background (complexOrdinaryPart x) i := by
      rw [ordinaryPart_input, hbg i]
    rw [hsum, hbg']
  have hinv : (fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot) =
      (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g) := by
    change (fastSlotEquiv g).symm
        ((fastSlotEquiv g) (⟨FastSlot.inverse, trivial⟩ : FastSlotIndex g)) = _
    exact Equiv.symm_apply_apply (fastSlotEquiv g) _
  have harg : (smallBasePres g (fastChartData A) ν hν).argument
        (fastPoleRatio g E).inverseSlot x =
      Complex.exp (-∑ l, (F.coefficient i l : ℂ) * Z l) *
        Complex.exp (-E.background (complexOrdinaryPart x) i) := by
    change flagShiftFrom E 0 (smallSlotExponent g ν
        ((fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot)).1) x *
      smallSlotFactor g (fastChartData A) ν
        ((fastSlotEquiv g).symm ((fastPoleRatio g E).inverseSlot)).1
        (complexOrdinaryPart x) = _
    rw [hinv, shiftFrom_zero]
    simp [smallSlotExponent, fastSlotExponent, smallSlotFactor, fastSlotFactor, E, i, Z]
  rw [harg]
  change Complex.exp (-∑ l, (F.coefficient i l : ℂ) * Z l) *
      Complex.exp (-E.background (complexOrdinaryPart x) i) * Z i = 1
  rw [hi']
  let Tsum : ℂ := ∑ l, (F.coefficient i l : ℂ) * Z l
  let B : ℂ := E.background (complexOrdinaryPart x) i
  have hcancel : Complex.exp (-Tsum) * Complex.exp (-B) * Complex.exp (Tsum + B) = 1 := by
    calc
      Complex.exp (-Tsum) * Complex.exp (-B) * Complex.exp (Tsum + B) =
          Complex.exp ((-Tsum) + (-B)) * Complex.exp (Tsum + B) := by rw [← Complex.exp_add]
      _ = Complex.exp (-(Tsum + B)) * Complex.exp (Tsum + B) := by
          rw [show (-Tsum) + (-B) = -(Tsum + B) by ring]
      _ = Complex.exp (-(Tsum + B) + (Tsum + B)) := by rw [← Complex.exp_add]
      _ = 1 := by simp
  simpa [Tsum, B, mul_assoc] using hcancel

/-- On a meromorphic band the retained ratio is the ratio-node scale times the unit and the correction quotient. -/
private theorem pole_value_at_room {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b}
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (hj : j ≤ g.ratioNode)
    (hbg : ∀ l, (T.geometry.determination sign j).background z l =
      (fastExtension D).background (T.ordinary.value z) l)
    (hreg : (fastPoleRatio g (fastExtension D)).Regular
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z))) :
    (fastPoleRatio g (fastExtension D)).value
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)) =
      flagScales (fastExtension D) (T.input z) g.ratioNode *
        ((fastPoleRatio g (fastExtension D)).unit (complexOrdinaryPart (T.input z)) *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
              (complexOrdinaryPart (T.input z)) *
              ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t) /
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
              (complexOrdinaryPart (T.input z)) *
              ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t)) := by
  classical
  let P := smallBasePres g (fastChartData A) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let Z := flagScales (fastExtension D) (T.input z) g.ratioNode
  let y := P.pointAt j.val (T.input z)
  have hnot : ¬ P.Early j.val Q.inverseSlot :=
    inverse_not_early g ν hν (Fin.le_iff_val_le_val.mp hj)
  have hslot : y.1 Q.inverseSlot = P.argument Q.inverseSlot (T.input z) := by
    simp [y, FlagPresentation.pointAt, hnot]
  have hmul : P.argument Q.inverseSlot (T.input z) * Z = 1 :=
    inverse_argument_mul_scale g ν hν T hz hbg
  have hZ : Z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    norm_num at hmul
  have harg : P.argument Q.inverseSlot (T.input z) = Z⁻¹ := by
    calc
      P.argument Q.inverseSlot (T.input z) =
          P.argument Q.inverseSlot (T.input z) * (Z * Z⁻¹) := by
            rw [mul_inv_cancel₀ hZ, mul_one]
      _ = (P.argument Q.inverseSlot (T.input z) * Z) * Z⁻¹ := by rw [← mul_assoc]
      _ = Z⁻¹ := by rw [hmul]; simp
  have hden : 1 + ∑ t, Q.denominator t y.2 * y.1 t ≠ 0 := hreg.2
  change Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t)) =
    Z * (Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (1 + ∑ t, Q.denominator t y.2 * y.1 t))
  rw [hslot, harg]
  field_simp [hZ, hden]

private theorem glued_arg_eq_im {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j l : Fin m}
    (hjl : j ≤ l) (hj : 0 < j.val) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Complex.arg (Complex.exp (gluedLog T sign l (downSegment z t))) =
      (gluedLog T sign l (downSegment z t)).im := by
  rw [Complex.arg_exp, toIocMod_eq_self]
  have him := glued_im_lt_pi_div_two E T hrooms hjl hj hz ht
  rw [abs_lt] at him
  refine ⟨?_, ?_⟩
  · linarith [him.1, Real.pi_pos]
  · linarith [him.2, Real.pi_pos]

private theorem abs_arg_le_abs_im_div_re {z : ℂ} (hre : 0 < z.re) :
    |Complex.arg z| ≤ |z.im| / z.re := by
  have harg : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [abs_lt] at harg
  have hrec : Complex.arg z = Real.arctan (z.im / z.re) := by
    rw [← Complex.tan_arg z, Real.arctan_tan harg.1 harg.2]
  rw [hrec]
  calc
    |Real.arctan (z.im / z.re)| ≤ |z.im / z.re| := Real.abs_arctan_le_abs
    _ = |z.im| / z.re := by rw [abs_div, abs_of_pos hre]

private theorem abs_arg_one_add_le {w : ℂ} (hw : ‖w‖ ≤ (1 : ℝ) / 8) :
    |Complex.arg (1 + w)| ≤ (8 / 7) * |w.im| := by
  have hre_abs : |w.re| ≤ (1 : ℝ) / 8 := (Complex.abs_re_le_norm w).trans hw
  have hlow : (7 : ℝ) / 8 ≤ (1 + w).re := by
    have hre : (1 + w).re = 1 + w.re := by simp
    rw [hre]
    linarith [(abs_le.mp hre_abs).1]
  have hpos : 0 < (1 + w).re := by linarith
  have harg := abs_arg_le_abs_im_div_re hpos
  have him : (1 + w).im = w.im := by simp
  rw [him] at harg
  have hquot : |w.im| / (1 + w).re ≤ |w.im| / ((7 : ℝ) / 8) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hlow
  have hmul : |w.im| / ((7 : ℝ) / 8) = (8 / 7) * |w.im| := by
    rw [div_eq_mul_inv, inv_div]
    exact mul_comm _ _
  exact harg.trans (hquot.trans_eq hmul)

private theorem arg_div_eq_sub {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.arg (x / y) = Complex.arg x - Complex.arg y := by
  have hx0 : x ≠ 0 := ne_of_apply_ne Complex.re hx.ne'
  have hy0 : y ≠ 0 := ne_of_apply_ne Complex.re hy.ne'
  have hax := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  have hay := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy)
  rw [abs_lt] at hax hay
  have hmem : Complex.arg x - Complex.arg y ∈ Ioc (-Real.pi) Real.pi := by
    constructor
    · linarith [hax.1, hay.2]
    · linarith [hax.2, hay.1]
  have hto : ((Complex.arg x - Complex.arg y : ℝ) : Real.Angle).toReal =
      Complex.arg x - Complex.arg y :=
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hmem
  have hangle : (Complex.arg (x / y) : Real.Angle) = (Complex.arg x - Complex.arg y : ℝ) := by
    rw [Complex.arg_div_coe_angle hx0 hy0, ← Real.Angle.coe_sub]
  exact (Complex.arg_coe_angle_eq_iff_eq_toReal.mp hangle).trans hto

private theorem arg_mul_eq_add {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.arg (x * y) = Complex.arg x + Complex.arg y := by
  have hx0 : x ≠ 0 := ne_of_apply_ne Complex.re hx.ne'
  have hy0 : y ≠ 0 := ne_of_apply_ne Complex.re hy.ne'
  have hax := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  have hay := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy)
  rw [abs_lt] at hax hay
  have hmem : Complex.arg x + Complex.arg y ∈ Ioc (-Real.pi) Real.pi := by
    constructor
    · linarith [hax.1, hay.1]
    · linarith [hax.2, hay.2]
  have hto : ((Complex.arg x + Complex.arg y : ℝ) : Real.Angle).toReal =
      Complex.arg x + Complex.arg y :=
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hmem
  have hangle : (Complex.arg (x * y) : Real.Angle) = (Complex.arg x + Complex.arg y : ℝ) := by
    rw [Complex.arg_mul_coe_angle hx0 hy0, ← Real.Angle.coe_add]
  exact (Complex.arg_coe_angle_eq_iff_eq_toReal.mp hangle).trans hto

private theorem abs_sin_ge_inv_pi {x : ℝ} (hx : (1 / 2 : ℝ) ≤ |x|)
    (hx' : |x| ≤ Real.pi / 2 + 1 / 2) : (1 : ℝ) / Real.pi ≤ |Real.sin x| := by
  suffices hsuff : ∀ y : ℝ, (1 / 2 : ℝ) ≤ |y| → |y| ≤ Real.pi / 2 + 1 / 2 → 0 ≤ y →
      (1 : ℝ) / Real.pi ≤ |Real.sin y| by
    by_cases hpos : 0 ≤ x
    · exact hsuff x hx hx' hpos
    · simpa [Real.sin_neg, abs_neg] using
        hsuff (-x) (by rwa [abs_neg]) (by rwa [abs_neg]) (neg_nonneg.2 (le_of_not_ge hpos))
  intro y hy hy' hpos
  rw [abs_of_nonneg hpos] at hy hy'
  have hy_pi : y ≤ Real.pi := by linarith [Real.two_le_pi]
  have hsin_nonneg : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hpos hy_pi
  rw [abs_of_nonneg hsin_nonneg]
  by_cases hle : y ≤ Real.pi / 2
  · have hmul : (2 : ℝ) / Real.pi * y ≤ Real.sin y := Real.mul_le_sin hpos hle
    have hlow : (1 : ℝ) / Real.pi ≤ (2 : ℝ) / Real.pi * y := by
      rw [div_le_iff₀ Real.pi_pos]
      have : Real.pi * ((2 : ℝ) / Real.pi * y) = 2 * y := by field_simp
      linarith
    exact hlow.trans hmul
  · have hge : Real.pi / 2 ≤ y := le_of_not_ge hle
    have hshift_nonneg : 0 ≤ y - Real.pi / 2 := by linarith
    have hshift_le : y - Real.pi / 2 ≤ 1 / 2 := by linarith
    have hcos : Real.cos (1 / 2) ≤ Real.cos (y - Real.pi / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hshift_nonneg (by linarith [Real.two_le_pi]) hshift_le
    have hsin : Real.sin y = Real.cos (y - Real.pi / 2) := by
      rw [← Real.cos_sub_pi_div_two]
    have hlb : (7 : ℝ) / 8 ≤ Real.cos (1 / 2) := by
      have hpoly := Real.one_sub_sq_div_two_le_cos (x := (1 : ℝ) / 2)
      have heq : (1 : ℝ) - ((1 : ℝ) / 2) ^ 2 / 2 = 7 / 8 := by norm_num
      linarith
    have hpi : (1 : ℝ) / Real.pi ≤ (7 : ℝ) / 8 := by
      rw [div_le_div_iff₀ Real.pi_pos (by norm_num : (0 : ℝ) < 8)]
      nlinarith [Real.two_le_pi]
    rw [hsin]
    exact hpi.trans (hlb.trans hcos)

private theorem re_sub_norm_le_inv_norm {w : ℂ} (hre : 0 < w.re) (him : |w.im| ≤ 1)
    (hn : 1 ≤ ‖w‖) : |w.re - ‖w‖| ≤ 1 / ‖w‖ := by
  have hpos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hn
  have hre_le : w.re ≤ ‖w‖ := (abs_le.mp (Complex.abs_re_le_norm w)).2
  have habs : |w.re - ‖w‖| = ‖w‖ - w.re := by
    rw [abs_of_nonpos (sub_nonpos.mpr hre_le), neg_sub]
  have hr2 : (1 : ℝ) ≤ ‖w‖ ^ 2 := by
    have hmul : ‖w‖ * 1 ≤ ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    rw [mul_one, ← pow_two] at hmul
    exact hn.trans hmul
  have hy : 0 ≤ ‖w‖ ^ 2 - 1 := by linarith
  have himsq : w.im ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one w.im).mpr him
  have hre_sq : ‖w‖ ^ 2 - 1 ≤ w.re ^ 2 := by
    have hsq := Complex.sq_norm_sub_sq_im w
    linarith
  have hsqrt : Real.sqrt (‖w‖ ^ 2 - 1) ≤ w.re := (Real.sqrt_le_iff).2 ⟨hre.le, hre_sq⟩
  have hinv_sq : (1 / ‖w‖) ^ 2 ≤ 1 := by
    rw [div_pow, one_pow, div_le_one (pow_pos hpos 2)]
    exact hr2
  have hid : (‖w‖ - 1 / ‖w‖) ^ 2 = ‖w‖ ^ 2 - 2 + (1 / ‖w‖) ^ 2 := by
    field_simp [hpos.ne']
    ring
  have hsq_gap : (‖w‖ - 1 / ‖w‖) ^ 2 ≤ ‖w‖ ^ 2 - 1 := by linarith
  have ht : 0 ≤ ‖w‖ - 1 / ‖w‖ := by
    rw [sub_nonneg, div_le_iff₀ hpos, ← pow_two]
    exact hr2
  have hgap : ‖w‖ - 1 / ‖w‖ ≤ Real.sqrt (‖w‖ ^ 2 - 1) := (Real.le_sqrt ht hy).2 hsq_gap
  rw [habs]
  linarith

private theorem vertical_log_speed {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j l : Fin m}
    (hjl : j ≤ l) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖fderiv ℝ (gluedLog T sign l) (downSegment z t) Complex.I‖ ≤
      (1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re := by
  classical
  let G := T.geometry
  obtain ⟨j', hj', hmem⟩ := room_vertical_segment G hz ht
  have hret : j' ≤ l := hj'.trans hjl
  let L : ℂ → ℂ := (G.determination sign j').logarithm l
  let pt : ℂ := downSegment z t
  have hstart : (G.room sign l).start < z.re := by
    rw [G.common_start sign l, ← G.common_start sign j]
    exact hz.1
  have hrate : 0 < T.path.rate l z.re := G.rates_positive sign l z.re hstart
  have hd : DifferentiableAt ℝ L pt := logarithm_differentiableAt G hmem l
  have hloc : gluedLog T sign l =ᶠ[𝓝 pt] L := by
    have hopen := (room_domain_isOpen (G.room sign j')).mem_nhds hmem
    filter_upwards [hopen] with w hw
    exact gluedLog_eq E T hrooms hw l
  have hf : fderiv ℝ (gluedLog T sign l) pt = fderiv ℝ L pt :=
    (hd.hasFDerivAt.congr_of_eventuallyEq hloc).fderiv
  have hre : fderiv ℝ (fun w => (L w).re) pt Complex.I = (fderiv ℝ L pt Complex.I).re := by
    change fderiv ℝ (Complex.re ∘ L) pt Complex.I = _
    exact congrArg (fun T : ℂ →L[ℝ] ℝ => T Complex.I)
      (Complex.reCLM.hasFDerivAt.comp pt hd.hasFDerivAt).fderiv
  have him : fderiv ℝ (fun w => (L w).im) pt Complex.I = (fderiv ℝ L pt Complex.I).im := by
    change fderiv ℝ (Complex.im ∘ L) pt Complex.I = _
    exact congrArg (fun T : ℂ →L[ℝ] ℝ => T Complex.I)
      (Complex.imCLM.hasFDerivAt.comp pt hd.hasFDerivAt).fderiv
  have hsp := G.vertical_real_speed sign j' l pt hret hmem
  have hang := G.angular_speed sign j' l pt hret hmem
  rw [downSegment_re] at hsp hang
  have hfim : |fderiv ℝ (fun w => (L w).im) pt Complex.I| ≤
      T.path.rate l z.re + G.error.value z.re * T.path.rate l z.re := by
    have h := abs_le.mp hang
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, hrate]
  have hsum : |fderiv ℝ (fun w => (L w).re) pt Complex.I| +
      |fderiv ℝ (fun w => (L w).im) pt Complex.I| ≤
      (1 + 2 * G.error.value z.re) * T.path.rate l z.re := by
    linarith [hsp, hfim]
  calc
    ‖fderiv ℝ (gluedLog T sign l) pt Complex.I‖ = ‖fderiv ℝ L pt Complex.I‖ := by rw [hf]
    _ ≤ |(fderiv ℝ L pt Complex.I).re| + |(fderiv ℝ L pt Complex.I).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |fderiv ℝ (fun w => (L w).re) pt Complex.I| +
        |fderiv ℝ (fun w => (L w).im) pt Complex.I| := by rw [← hre, ← him]
    _ ≤ (1 + 2 * G.error.value z.re) * T.path.rate l z.re := hsum

private theorem vertical_exp_speed {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j l : Fin m}
    (hjl : j ≤ l) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖deriv (fun s : ℝ => Complex.exp (gluedLog T sign l (downSegment z s))) t‖ ≤
      ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
        (|z.im| * ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re)) := by
  classical
  let G := T.geometry
  obtain ⟨j', _, hmem⟩ := room_vertical_segment G hz ht
  let L : ℂ → ℂ := (G.determination sign j').logarithm l
  have hd : DifferentiableAt ℝ L (downSegment z t) := logarithm_differentiableAt G hmem l
  have hloc : gluedLog T sign l =ᶠ[𝓝 (downSegment z t)] L := by
    have hopen := (room_domain_isOpen (G.room sign j')).mem_nhds hmem
    filter_upwards [hopen] with w hw
    exact gluedLog_eq E T hrooms hw l
  have hf : fderiv ℝ (gluedLog T sign l) (downSegment z t) = fderiv ℝ L (downSegment z t) :=
    (hd.hasFDerivAt.congr_of_eventuallyEq hloc).fderiv
  have hF : HasFDerivAt (gluedLog T sign l)
      (fderiv ℝ (gluedLog T sign l) (downSegment z t)) (downSegment z t) :=
    (hd.hasFDerivAt.congr_of_eventuallyEq hloc).congr_fderiv hf.symm
  have hcomp := hF.comp_hasDerivAt t (downSegment_hasDeriv z t)
  have hexp := hcomp.cexp
  have hderiv_eq := hexp.deriv
  simp only [Function.comp_def] at hderiv_eq
  rw [hderiv_eq, norm_mul]
  have hsmul : (z.im : ℂ) * Complex.I = z.im • Complex.I := by simp
  have hlin := (fderiv ℝ (gluedLog T sign l) (downSegment z t)).map_smul z.im Complex.I
  rw [hsmul, hlin, norm_smul, Real.norm_eq_abs]
  have hspeed := vertical_log_speed E T hrooms hjl hz ht
  have hmul := mul_le_mul_of_nonneg_left hspeed (abs_nonneg z.im)
  exact mul_le_mul_of_nonneg_left hmul (norm_nonneg _)

private theorem phase_small_of_large_scale {d : ℝ} {Z U : ℂ} (hd : 0 < d) (hZ : 0 < Z.re)
    (_hU : 0 < U.re) (harg : |Complex.arg U| ≤ (1 : ℝ) / 4)
    (hIm : |((d : ℂ) * (Z * U)).im| < 1) (hlarge : Real.pi ≤ d * ‖Z‖ * ‖U‖) :
    |Complex.arg Z + Complex.arg U| < (1 : ℝ) / 2 ∧
      |Complex.arg Z + Complex.arg U| < Real.pi / (2 * (d * ‖Z‖ * ‖U‖)) := by
  set ψ : ℝ := Complex.arg Z + Complex.arg U
  have hargZ : |Complex.arg Z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hZ)
  have hψ_wide : |ψ| ≤ Real.pi / 2 + 1 / 2 := by
    have hsum : |ψ| ≤ |Complex.arg Z| + |Complex.arg U| := abs_add_le _ _
    have hlt : |Complex.arg Z| + |Complex.arg U| < Real.pi / 2 + 1 / 4 := by
      linarith [hargZ, harg]
    exact (hsum.trans_lt hlt).le.trans (by linarith)
  have him_eq : |(Z * U).im| = ‖Z‖ * ‖U‖ * |Real.sin ψ| := by
    rw [im_mul_eq_norm_mul_sin Z U, abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg Z) (norm_nonneg U))]
  have hdim : |((d : ℂ) * (Z * U)).im| = d * |(Z * U).im| := by
    have him : ((d : ℂ) * (Z * U)).im = d * (Z * U).im := by simp [Complex.mul_im]
    rw [him, abs_mul, abs_of_pos hd]
  have hprod : d * ‖Z‖ * ‖U‖ * |Real.sin ψ| < 1 := by
    have hrew : d * ‖Z‖ * ‖U‖ * |Real.sin ψ| = d * |(Z * U).im| := by
      rw [him_eq]
      ring
    rw [hrew, ← hdim]
    exact hIm
  have hP : 0 < d * ‖Z‖ * ‖U‖ := lt_of_lt_of_le Real.pi_pos hlarge
  have hhalf : |ψ| < (1 : ℝ) / 2 := by
    by_contra hge
    have hge' : (1 : ℝ) / 2 ≤ |ψ| := not_lt.mp hge
    have hsin := abs_sin_ge_inv_pi hge' hψ_wide
    have hone : (1 : ℝ) ≤ d * ‖Z‖ * ‖U‖ / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      simpa using hlarge
    have hone' : (1 : ℝ) ≤ d * ‖Z‖ * ‖U‖ * (1 / Real.pi) := by
      simpa [div_eq_mul_inv, one_div] using hone
    have hsin_mul : d * ‖Z‖ * ‖U‖ * (1 / Real.pi) ≤ d * ‖Z‖ * ‖U‖ * |Real.sin ψ| :=
      mul_le_mul_of_nonneg_left hsin (le_of_lt hP)
    exact (lt_of_le_of_lt (hone'.trans hsin_mul) hprod).false
  have hψ_pi : |ψ| ≤ Real.pi / 2 := by
    have h12 : (1 : ℝ) / 2 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    exact hhalf.le.trans h12
  have hsin_low : (2 : ℝ) / Real.pi * |ψ| ≤ |Real.sin ψ| := Real.mul_abs_le_abs_sin hψ_pi
  have hmul : (2 : ℝ) / Real.pi * |ψ| * (d * ‖Z‖ * ‖U‖) < 1 := by
    calc
      (2 : ℝ) / Real.pi * |ψ| * (d * ‖Z‖ * ‖U‖) ≤
          |Real.sin ψ| * (d * ‖Z‖ * ‖U‖) :=
        mul_le_mul_of_nonneg_right hsin_low hP.le
      _ = d * ‖Z‖ * ‖U‖ * |Real.sin ψ| := by ring
      _ < 1 := hprod
  have hbound : |ψ| < Real.pi / (2 * (d * ‖Z‖ * ‖U‖)) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * (d * ‖Z‖ * ‖U‖))]
    calc
      |ψ| * (2 * (d * ‖Z‖ * ‖U‖)) =
          Real.pi * ((2 : ℝ) / Real.pi * |ψ| * (d * ‖Z‖ * ‖U‖)) := by field_simp
      _ < Real.pi * 1 := mul_lt_mul_of_pos_left hmul Real.pi_pos
      _ = Real.pi := mul_one _
  exact ⟨hhalf, hbound⟩

private theorem phase_height_bound {ψ height err coeff : ℝ} (_hheight : 0 ≤ height)
    (herr : err ≤ (1 : ℝ) / 4) (hcoeff : coeff ≤ (1 : ℝ) / 4)
    (htri : height ≤ |ψ| + coeff * height + err * height) : height ≤ 2 * |ψ| := by
  have hrest : height - coeff * height - err * height ≤ |ψ| := by linarith
  have hfac : height * (1 - coeff - err) = height - coeff * height - err * height := by ring
  have hle : height * (1 - coeff - err) ≤ |ψ| := by rwa [hfac]
  have hhalf : (1 : ℝ) / 2 ≤ 1 - coeff - err := by linarith
  have hpos : 0 < 1 - coeff - err := by linarith
  have hdiv : height ≤ |ψ| / (1 - coeff - err) := by
    rwa [le_div_iff₀ hpos]
  have hinv : (1 : ℝ) / (1 - coeff - err) ≤ 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  have htwo : |ψ| / (1 - coeff - err) ≤ 2 * |ψ| := by
    calc
      |ψ| / (1 - coeff - err) = |ψ| * ((1 : ℝ) / (1 - coeff - err)) := by ring
      _ ≤ |ψ| * 2 := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
      _ = 2 * |ψ| := by ring
  exact hdiv.trans htwo

private theorem exp_re_modulus_drift {a b : ℂ} (h : |a.re - b.re| ≤ 1) :
    |‖Complex.exp a‖ - ‖Complex.exp b‖| ≤ 2 * ‖Complex.exp b‖ * |a.re - b.re| := by
  rw [Complex.norm_exp, Complex.norm_exp]
  have hmul : Real.exp a.re = Real.exp b.re * Real.exp (a.re - b.re) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsub : |Real.exp a.re - Real.exp b.re| =
      Real.exp b.re * |Real.exp (a.re - b.re) - 1| := by
    rw [hmul]
    have hfactor : Real.exp b.re * Real.exp (a.re - b.re) - Real.exp b.re =
        Real.exp b.re * (Real.exp (a.re - b.re) - 1) := by ring
    rw [hfactor, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [hsub]
  have hle := Real.abs_exp_sub_one_le h
  exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq (by ring)

private theorem scale_modulus_drift {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j l : Fin m}
    (hjl : j ≤ l) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (hsmall : |z.im| * T.geometry.error.value z.re * T.path.rate l z.re ≤ 1) :
    |‖Complex.exp (gluedLog T sign l z)‖ - ‖Complex.exp (gluedLog T sign l (z.re : ℂ))‖| ≤
      2 * ‖Complex.exp (gluedLog T sign l (z.re : ℂ))‖ *
        (|z.im| * T.geometry.error.value z.re * T.path.rate l z.re) := by
  have hgap := vertical_re_gap E T hrooms hjl hz
  have hle : |(gluedLog T sign l z).re - (gluedLog T sign l (z.re : ℂ)).re| ≤ 1 := hgap.trans hsmall
  have hdrift := exp_re_modulus_drift hle
  exact hdrift.trans
    (mul_le_mul_of_nonneg_left hgap (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)))

private theorem one_add_norm_lower {w : ℂ} (hw : ‖w‖ ≤ (1 : ℝ) / 8) : (7 : ℝ) / 8 ≤ ‖1 + w‖ := by
  have hre_abs : |w.re| ≤ (1 : ℝ) / 8 := (Complex.abs_re_le_norm w).trans hw
  have hlow : (7 : ℝ) / 8 ≤ (1 + w).re := by
    have hre : (1 + w).re = 1 + w.re := by simp
    rw [hre]
    linarith [(abs_le.mp hre_abs).1]
  exact hlow.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

private theorem one_add_norm_upper {w : ℂ} (hw : ‖w‖ ≤ (1 : ℝ) / 8) : ‖1 + w‖ ≤ (9 : ℝ) / 8 := by
  calc
    ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
    _ = 1 + ‖w‖ := by simp
    _ ≤ 1 + (1 : ℝ) / 8 := by linarith
    _ = (9 : ℝ) / 8 := by norm_num

private theorem one_add_re_lower {w : ℂ} (hw : ‖w‖ ≤ (1 : ℝ) / 8) : (7 : ℝ) / 8 ≤ (1 + w).re := by
  have hre_abs : |w.re| ≤ (1 : ℝ) / 8 := (Complex.abs_re_le_norm w).trans hw
  have hre : (1 + w).re = 1 + w.re := by simp
  rw [hre]
  linarith [(abs_le.mp hre_abs).1]

private theorem quotient_close {a b a' b' : ℂ} (_ha : ‖a‖ ≤ (1 : ℝ) / 8) (hb : ‖b‖ ≤ (1 : ℝ) / 8)
    (ha' : ‖a'‖ ≤ (1 : ℝ) / 8) (hb' : ‖b'‖ ≤ (1 : ℝ) / 8) :
    ‖(1 + a) / (1 + b) - (1 + a') / (1 + b')‖ ≤
      (8 / 7) * ‖a - a'‖ + (72 / 49) * ‖b - b'‖ := by
  have hb0 : 1 + b ≠ 0 := by
    intro h
    have := one_add_norm_lower hb
    rw [h, norm_zero] at this
    norm_num at this
  have hb'0 : 1 + b' ≠ 0 := by
    intro h
    have := one_add_norm_lower hb'
    rw [h, norm_zero] at this
    norm_num at this
  have hsplit : (1 + a) / (1 + b) - (1 + a') / (1 + b') =
      (a - a') / (1 + b) + (1 + a') * (b' - b) / ((1 + b) * (1 + b')) := by
    field_simp [hb0, hb'0]
    ring
  have hlow := one_add_norm_lower hb
  have hlow' := one_add_norm_lower hb'
  have hup := one_add_norm_upper ha'
  have hfirst : ‖(a - a') / (1 + b)‖ ≤ (8 / 7) * ‖a - a'‖ := by
    rw [norm_div]
    have hden : 0 < ‖1 + b‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7 / 8) hlow
    rw [div_le_iff₀ hden]
    have hcoef : (1 : ℝ) ≤ (8 / 7) * ‖1 + b‖ := by
      calc
        (1 : ℝ) = (8 / 7) * ((7 : ℝ) / 8) := by norm_num
        _ ≤ (8 / 7) * ‖1 + b‖ := mul_le_mul_of_nonneg_left hlow (by norm_num)
    calc
      ‖a - a'‖ = ‖a - a'‖ * 1 := by ring
      _ ≤ ‖a - a'‖ * ((8 / 7) * ‖1 + b‖) :=
        mul_le_mul_of_nonneg_left hcoef (norm_nonneg _)
      _ = (8 / 7) * ‖a - a'‖ * ‖1 + b‖ := by ring
  have hsecond : ‖(1 + a') * (b' - b) / ((1 + b) * (1 + b'))‖ ≤ (72 / 49) * ‖b - b'‖ := by
    have hrev : ‖b' - b‖ = ‖b - b'‖ := norm_sub_rev b' b
    rw [norm_div, norm_mul, norm_mul, hrev]
    have hden : 0 < ‖1 + b‖ * ‖1 + b'‖ :=
      mul_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7 / 8) hlow)
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7 / 8) hlow')
    rw [div_le_iff₀ hden]
    have hprod : (7 : ℝ) / 8 * ((7 : ℝ) / 8) ≤ ‖1 + b‖ * ‖1 + b'‖ :=
      mul_le_mul hlow hlow' (by norm_num) (le_trans (by norm_num : (0 : ℝ) ≤ 7 / 8) hlow)
    have hnine : (72 / 49) * ((7 : ℝ) / 8 * ((7 : ℝ) / 8)) = (9 : ℝ) / 8 := by norm_num
    have hge : (9 : ℝ) / 8 ≤ (72 / 49) * (‖1 + b‖ * ‖1 + b'‖) := by
      calc
        (9 : ℝ) / 8 = (72 / 49) * ((7 : ℝ) / 8 * ((7 : ℝ) / 8)) := hnine.symm
        _ ≤ (72 / 49) * (‖1 + b‖ * ‖1 + b'‖) :=
          mul_le_mul_of_nonneg_left hprod (by norm_num)
    have hcoef : ‖1 + a'‖ ≤ (72 / 49) * (‖1 + b‖ * ‖1 + b'‖) := hup.trans hge
    calc
      ‖1 + a'‖ * ‖b - b'‖ ≤ ((72 / 49) * (‖1 + b‖ * ‖1 + b'‖)) * ‖b - b'‖ :=
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg (b - b'))
      _ = (72 / 49) * ‖b - b'‖ * (‖1 + b‖ * ‖1 + b'‖) := by ring
  calc
    ‖(1 + a) / (1 + b) - (1 + a') / (1 + b')‖ =
        ‖(a - a') / (1 + b) + (1 + a') * (b' - b) / ((1 + b) * (1 + b'))‖ := by rw [hsplit]
    _ ≤ ‖(a - a') / (1 + b)‖ + ‖(1 + a') * (b' - b) / ((1 + b) * (1 + b'))‖ := norm_add_le _ _
    _ ≤ (8 / 7) * ‖a - a'‖ + (72 / 49) * ‖b - b'‖ := add_le_add hfirst hsecond

private theorem real_product_gap {d A B C E : ℝ} (hd : 0 ≤ d) :
    |d * A * B - d * C * E| ≤ d * |A| * |B - E| + d * |E| * |A - C| := by
  have hsplit : A * B - C * E = A * (B - E) + E * (A - C) := by ring
  have habs : |A * B - C * E| ≤ |A| * |B - E| + |E| * |A - C| := by
    rw [hsplit]
    calc
      |A * (B - E) + E * (A - C)| ≤ |A * (B - E)| + |E * (A - C)| := abs_add_le _ _
      _ = |A| * |B - E| + |E| * |A - C| := by rw [abs_mul, abs_mul]
  have hfactor : d * A * B - d * C * E = d * (A * B - C * E) := by ring
  calc
    |d * A * B - d * C * E| = |d * (A * B - C * E)| := by rw [hfactor]
    _ = |d| * |A * B - C * E| := by rw [abs_mul]
    _ = d * |A * B - C * E| := by rw [abs_of_nonneg hd]
    _ ≤ d * (|A| * |B - E| + |E| * |A - C|) := mul_le_mul_of_nonneg_left habs hd
    _ = d * |A| * |B - E| + d * |E| * |A - C| := by ring

private theorem scaled_re_pos {d : ℝ} {Z U : ℂ} (hd : 0 < d) (hZ : Z ≠ 0) (hU : U ≠ 0)
    (hψ : |Complex.arg Z + Complex.arg U| < Real.pi / 2) :
    0 < ((d : ℂ) * (Z * U)).re := by
  set ψ : ℝ := Complex.arg Z + Complex.arg U
  rw [abs_lt] at hψ
  have hcos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨hψ.1, hψ.2⟩
  have hre : ((d : ℂ) * (Z * U)).re = d * (‖Z‖ * ‖U‖ * Real.cos ψ) := by
    have him : ((d : ℂ) * (Z * U)).re = d * (Z * U).re := by simp [Complex.mul_re]
    rw [him, re_mul_eq_norm_mul_cos Z U]
  rw [hre]
  exact mul_pos hd (mul_pos (mul_pos (norm_pos_iff.mpr hZ) (norm_pos_iff.mpr hU)) hcos)

private theorem scaled_re_gap {d : ℝ} {Z U : ℂ} (hd : 0 < d)
    (hIm : |((d : ℂ) * (Z * U)).im| ≤ 1) (hre : 0 < ((d : ℂ) * (Z * U)).re)
    (hn : 1 ≤ ‖(d : ℂ) * (Z * U)‖) :
    |((d : ℂ) * (Z * U)).re - d * ‖Z‖ * ‖U‖| ≤ 1 / (d * ‖Z‖ * ‖U‖) := by
  have hnorm : ‖(d : ℂ) * (Z * U)‖ = d * ‖Z‖ * ‖U‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le, norm_mul]
    ring
  have hgap := re_sub_norm_le_inv_norm hre hIm hn
  rwa [hnorm] at hgap

private theorem vertical_exp_hasDeriv {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j l : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => Complex.exp (gluedLog T sign l (downSegment z s)))
      (Complex.exp (gluedLog T sign l (downSegment z t)) *
        ((fderiv ℝ (gluedLog T sign l) (downSegment z t)) ((z.im : ℂ) * Complex.I))) t := by
  classical
  obtain ⟨j', _, hmem⟩ := room_vertical_segment T.geometry hz ht
  let L : ℂ → ℂ := (T.geometry.determination sign j').logarithm l
  have hd : DifferentiableAt ℝ L (downSegment z t) := logarithm_differentiableAt T.geometry hmem l
  have hloc : gluedLog T sign l =ᶠ[𝓝 (downSegment z t)] L := by
    have hopen := (room_domain_isOpen (T.geometry.room sign j')).mem_nhds hmem
    filter_upwards [hopen] with w hw
    exact gluedLog_eq E T hrooms hw l
  have hf : fderiv ℝ (gluedLog T sign l) (downSegment z t) = fderiv ℝ L (downSegment z t) :=
    (hd.hasFDerivAt.congr_of_eventuallyEq hloc).fderiv
  have hF : HasFDerivAt (gluedLog T sign l)
      (fderiv ℝ (gluedLog T sign l) (downSegment z t)) (downSegment z t) :=
    (hd.hasFDerivAt.congr_of_eventuallyEq hloc).congr_fderiv hf.symm
  have hexp := (hF.comp_hasDerivAt t (downSegment_hasDeriv z t)).cexp
  simp only [Function.comp_def] at hexp
  exact hexp

/-- The shift monomial along the segment from a room point down to the real axis. -/
private def pathShift {W : PacketRequest m n k b} (T : PacketTest F n b W) (sign : Bool)
    (ν : Space m) (z : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (-∑ l : Fin m, (ν l : ℂ) * Complex.exp (gluedLog T sign l (downSegment z s)))

private theorem pathShift_speed {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ν : Space m) (hlate : ∀ l : Fin m, ν l ≠ 0 → j ≤ l) :
    ‖deriv (pathShift T sign ν z) t‖ ≤ ‖pathShift T sign ν z t‖ *
      ∑ l : Fin m, |ν l| * ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
        (|z.im| * ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re)) := by
  classical
  let f : Fin m → ℝ → ℂ := fun l s => Complex.exp (gluedLog T sign l (downSegment z s))
  have hf (l : Fin m) : HasDerivAt (f l)
      (Complex.exp (gluedLog T sign l (downSegment z t)) *
        ((fderiv ℝ (gluedLog T sign l) (downSegment z t)) ((z.im : ℂ) * Complex.I))) t := by
    simpa [f] using vertical_exp_hasDeriv (l := l) E T hrooms hz ht
  have hmul (l : Fin m) : HasDerivAt (fun s => (ν l : ℂ) * f l s)
      ((ν l : ℂ) * deriv (f l) t) t := by
    have h := (hf l).const_mul (ν l : ℂ)
    rwa [← (hf l).deriv] at h
  have hsum : HasDerivAt (fun s => ∑ l, (ν l : ℂ) * f l s)
      (∑ l, (ν l : ℂ) * deriv (f l) t) t :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hmul l)
  have hneg : HasDerivAt (fun s => -∑ l, (ν l : ℂ) * f l s)
      (-∑ l, (ν l : ℂ) * deriv (f l) t) t :=
    hsum.neg.congr_of_eventuallyEq <| Filter.EventuallyEq.of_eq <| by
      funext s
      rfl
  have hexp := hneg.cexp
  have hfun : (fun s => Complex.exp (-∑ l, (ν l : ℂ) * f l s)) = pathShift T sign ν z := by
    funext s
    simp [pathShift, f]
  have hderiv := hexp.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun.symm)
  have hcoeff : Complex.exp (-∑ l, (ν l : ℂ) * f l t) = pathShift T sign ν z t :=
    congrFun hfun t
  rw [hderiv.deriv, hcoeff, norm_mul]
  have hpiece (l : Fin m) : ‖(ν l : ℂ) * deriv (f l) t‖ ≤
      |ν l| * ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
        (|z.im| * ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re)) := by
    by_cases hν : ν l = 0
    · simp [hν]
    · have hspeed := vertical_exp_speed E T hrooms (hlate l hν) hz ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa [f, mul_assoc] using mul_le_mul_of_nonneg_left hspeed (abs_nonneg (ν l))
  have hsum_le : ‖-∑ l, (ν l : ℂ) * deriv (f l) t‖ ≤
      ∑ l, |ν l| * ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
        (|z.im| * ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re)) := by
    rw [norm_neg]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => hpiece l))
  exact mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)

private theorem pathShift_differentiable {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ν : Space m) : DifferentiableAt ℝ (pathShift T sign ν z) t := by
  classical
  let f : Fin m → ℝ → ℂ := fun l s => Complex.exp (gluedLog T sign l (downSegment z s))
  have hf (l : Fin m) : HasDerivAt (f l)
      (Complex.exp (gluedLog T sign l (downSegment z t)) *
        ((fderiv ℝ (gluedLog T sign l) (downSegment z t)) ((z.im : ℂ) * Complex.I))) t := by
    simpa [f] using vertical_exp_hasDeriv (l := l) E T hrooms hz ht
  have hmul (l : Fin m) : HasDerivAt (fun s => (ν l : ℂ) * f l s)
      ((ν l : ℂ) * deriv (f l) t) t := by
    have h := (hf l).const_mul (ν l : ℂ)
    rwa [← (hf l).deriv] at h
  have hsum : HasDerivAt (fun s => ∑ l, (ν l : ℂ) * f l s)
      (∑ l, (ν l : ℂ) * deriv (f l) t) t :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hmul l)
  have hneg : HasDerivAt (fun s => -∑ l, (ν l : ℂ) * f l s)
      (-∑ l, (ν l : ℂ) * deriv (f l) t) t :=
    hsum.neg.congr_of_eventuallyEq <| Filter.EventuallyEq.of_eq <| by
      funext s
      rfl
  have hexp := hneg.cexp
  have hfun : (fun s => Complex.exp (-∑ l, (ν l : ℂ) * f l s)) = pathShift T sign ν z := by
    funext s
    simp [pathShift, f]
  exact (hexp.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun.symm)).differentiableAt

private theorem pathShift_variation {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) (ν : Space m) {B : ℝ}
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (pathShift T sign ν z) t‖ ≤ B) :
    ‖pathShift T sign ν z 1 - pathShift T sign ν z 0‖ ≤ B := by
  have hvar := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => pathShift_differentiable E T hrooms hz ht ν) hbound
    (convex_Icc (0 : ℝ) 1) (left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hvar
  exact hvar

private theorem pathShift_eq_flagShift {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ν : Space m) :
    pathShift T sign ν z s = flagShiftFrom E 0 ν (T.input (downSegment z s)) := by
  classical
  obtain ⟨j', _, hmem⟩ := room_vertical_segment T.geometry hz hs
  have hbg : ∀ l, (T.geometry.determination sign j').background (downSegment z s) l =
      E.background (T.ordinary.value (downSegment z s)) l :=
    fun l => hrooms.1 sign j' (downSegment z s) hmem l
  have hscale (l : Fin m) : flagScales E (T.input (downSegment z s)) l =
      Complex.exp (gluedLog T sign l (downSegment z s)) := by
    dsimp only [downSegment]
    rw [flagScales_input_eq_scale E T hmem hbg l, BandDetermination.scale,
      gluedLog_eq E T hrooms hmem l]
  simp only [pathShift, shiftFrom_zero]
  apply congrArg Complex.exp
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hscale l]

private theorem pathShift_norm {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (sign : Bool) (ν : Space m) (z : ℂ) (s : ℝ) :
    ‖pathShift T sign ν z s‖ =
      Real.exp (-(∑ l : Fin m, ν l * (Complex.exp (gluedLog T sign l (downSegment z s))).re)) := by
  rw [pathShift, Complex.norm_exp, Complex.neg_re, Complex.re_sum]
  apply congrArg Real.exp
  rw [neg_inj]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem pathShift_close {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j : Fin m}
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) (ν : Space m)
    (hlate : ∀ l : Fin m, ν l ≠ 0 → j ≤ l) {B : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖pathShift T sign ν z t‖ *
        ∑ l : Fin m, |ν l| * ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
          (|z.im| * ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re)) ≤ B) :
    ‖pathShift T sign ν z 1 - pathShift T sign ν z 0‖ ≤ B := by
  refine pathShift_variation E T hrooms hz ν ?_
  intro t ht
  exact (pathShift_speed E T hrooms hz ht ν hlate).trans (hB t ht)

private theorem box_subset_restrict_domain {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G) :
    κ.box ⊆ ((fastExtension D).restrict κ.radius κ.radius_pos).domain := by
  intro w hw
  have hmem := (κ.box_sub hw).1
  unfold MixedChartData.ordinaryDomain at hmem
  exact hmem.1.1.1

/-- At a ready room point the retained factor has norm comparable to the unit and argument at most
a quarter of the angular phase of the ratio node. -/
private theorem ratio_factor_bounds {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m)
    (hlj : g.leadingNode 0 < j) (hjk : j ≤ g.ratioNode)
    (W : PacketRequest m n k b)
    (hW : 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (T : PacketTest F n b W),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
              let unit := (fastPoleRatio g (fastExtension D)).unit
                (complexOrdinaryPart (T.input z))
              let θn := ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
                (complexOrdinaryPart (T.input z)) *
                  ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
              let θd := ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
                (complexOrdinaryPart (T.input z)) *
                  ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
              let U := unit * ((1 + θn) / (1 + θd))
              c₀ * ((7 : ℝ) / 9) ≤ ‖U‖ ∧ ‖U‖ ≤ c₀⁻¹ * ((9 : ℝ) / 7) ∧
                |Complex.arg U| ≤ (1 : ℝ) / 4 ∧
                |Complex.arg U| ≤ (1 : ℝ) / 4 * |z.im| * T.path.rate g.ratioNode z.re := by
  obtain ⟨c₀, hc₀, hunit⟩ := smallRatioUnit_shape g G κ j hjk
  set εu : ℝ := 1 / (8 * (|M| + 1))
  have hεu : 0 < εu := by
    dsimp [εu]
    positivity
  have hεle : εu ≤ (1 : ℝ) / 8 := by
    dsimp [εu]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg M]
  have hM8 : M / (8 * (|M| + 1)) ≤ (1 : ℝ) / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [le_abs_self M]
  obtain ⟨Hu, hHu, hu⟩ := hunit W M pw εm εu hεu
  obtain ⟨Hc, hHc, hc⟩ := smallRatioCorrections_small g G I κ ν hν j hlj hjk W hW M pw εm
    ((7 : ℝ) / 128) (by norm_num)
  refine ⟨c₀, hc₀, thresholdJoin Hu Hc, thresholdJoin_comparisons hHu hHc, ?_⟩
  intro T hT sign z hz hready hrooms
  have hsub := box_subset_restrict_domain g G κ
  have hT' := hT.mono hsub
  have hreadyPair := ready_thresholdJoin.mp hready
  obtain ⟨hunitLow, hunitUp, hunitArg⟩ := hu T hT' sign z hz hreadyPair.1
  obtain ⟨⟨hθn, hθnIm⟩, ⟨hθd, hθdIm⟩⟩ := hc T hT' sign z hz hreadyPair.2 hrooms
  set unit : ℂ := (fastPoleRatio g (fastExtension D)).unit (complexOrdinaryPart (T.input z))
  set θn : ℂ := ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
    (complexOrdinaryPart (T.input z)) *
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
  set θd : ℂ := ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
    (complexOrdinaryPart (T.input z)) *
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
  set U : ℂ := unit * ((1 + θn) / (1 + θd))
  have hunitEq : unit = g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input z)) := by
    simp [unit, fastPoleRatio]
  have hstart : (T.geometry.room sign j).start < z.re := hz.1
  have hratej : 0 < T.path.rate j z.re := T.geometry.rates_positive sign j z.re hstart
  have hconst : T.geometry.constant ≤ M := hT'.testControls.1
  have horder : T.path.rate g.ratioNode z.re ≤ T.path.rate j z.re := by
    by_cases hjeq : j = g.ratioNode
    · simp [hjeq]
    · have hlt : j < g.ratioNode := lt_of_le_of_ne hjk hjeq
      exact (T.geometry.real_rate_order sign j j g.ratioNode z.re hstart hlt).le
  have hphase : |z.im| * T.path.rate g.ratioNode z.re ≤ M := by
    calc
      |z.im| * T.path.rate g.ratioNode z.re
          ≤ |z.im| * T.path.rate j z.re :=
            mul_le_mul_of_nonneg_left horder (abs_nonneg _)
      _ ≤ (T.geometry.constant / T.path.rate j z.re) * T.path.rate j z.re :=
            mul_le_mul_of_nonneg_right (T.geometry.angular_width sign j z hz) hratej.le
      _ = T.geometry.constant := by field_simp [hratej.ne']
      _ ≤ M := hconst
  have hratek : 0 < T.path.rate g.ratioNode z.re := by
    have hlog := (T.geometry.real_rate_bounds sign j g.ratioNode z.re hstart).1
    have hpos := T.geometry.reference_positive sign j g.ratioNode z.re hstart
    exact lt_of_lt_of_le (div_pos (by linarith) T.geometry.constant_positive) hlog
  rw [← hunitEq] at hunitLow hunitUp hunitArg
  have hθn8 : ‖θn‖ ≤ (1 : ℝ) / 8 := hθn.trans (by norm_num)
  have hθd8 : ‖θd‖ ≤ (1 : ℝ) / 8 := hθd.trans (by norm_num)
  have hreN : (7 : ℝ) / 8 ≤ (1 + θn).re := one_add_re_lower hθn8
  have hreD : (7 : ℝ) / 8 ≤ (1 + θd).re := one_add_re_lower hθd8
  have hreNpos : 0 < (1 + θn).re := by linarith
  have hreDpos : 0 < (1 + θd).re := by linarith
  have hargN : |Complex.arg (1 + θn)| ≤ (8 / 7) * |θn.im| := abs_arg_one_add_le hθn8
  have hargD : |Complex.arg (1 + θd)| ≤ (8 / 7) * |θd.im| := abs_arg_one_add_le hθd8
  set φ : ℂ := (1 + θn) / (1 + θd)
  have hargφ : Complex.arg φ = Complex.arg (1 + θn) - Complex.arg (1 + θd) :=
    arg_div_eq_sub hreNpos hreDpos
  have hargφAbs : |Complex.arg φ| ≤ |Complex.arg (1 + θn)| + |Complex.arg (1 + θd)| := by
    rw [hargφ]
    calc
      |Complex.arg (1 + θn) - Complex.arg (1 + θd)|
          = |Complex.arg (1 + θn) + -Complex.arg (1 + θd)| := by ring
      _ ≤ |Complex.arg (1 + θn)| + |-Complex.arg (1 + θd)| := abs_add_le _ _
      _ = |Complex.arg (1 + θn)| + |Complex.arg (1 + θd)| := by rw [abs_neg]
  have hunitAbs : |Complex.arg unit| ≤ (1 : ℝ) / 8 := by
    have hscaled : εu * |z.im| * T.path.rate g.ratioNode z.re ≤ εu * M := by
      have hmul := mul_le_mul_of_nonneg_left hphase hεu.le
      simpa [mul_assoc] using hmul
    have hident : εu * M = M / (8 * (|M| + 1)) := by
      dsimp [εu]
      ring
    exact hunitArg.trans (hscaled.trans (hident.symm ▸ hM8))
  have hunitEighth : |Complex.arg unit| ≤ (1 : ℝ) / 8 * |z.im| * T.path.rate g.ratioNode z.re := by
    refine hunitArg.trans ?_
    calc
      εu * |z.im| * T.path.rate g.ratioNode z.re
          = εu * (|z.im| * T.path.rate g.ratioNode z.re) := by ring
      _ ≤ ((1 : ℝ) / 8) * (|z.im| * T.path.rate g.ratioNode z.re) :=
            mul_le_mul_of_nonneg_right hεle (mul_nonneg (abs_nonneg _) hratek.le)
      _ = (1 : ℝ) / 8 * |z.im| * T.path.rate g.ratioNode z.re := by ring
  have hcorrAbs (w : ℂ) (hw : ‖w‖ ≤ (7 : ℝ) / 128) :
      |Complex.arg (1 + w)| ≤ (1 : ℝ) / 16 := by
    have hw8 : ‖w‖ ≤ (1 : ℝ) / 8 := hw.trans (by norm_num)
    have him : |w.im| ≤ (7 : ℝ) / 128 := (Complex.abs_im_le_norm w).trans hw
    calc
      |Complex.arg (1 + w)| ≤ (8 / 7) * |w.im| := abs_arg_one_add_le hw8
      _ ≤ (8 / 7) * ((7 : ℝ) / 128) :=
            mul_le_mul_of_nonneg_left him (by norm_num)
      _ = (1 : ℝ) / 16 := by norm_num
  have hcorrRel (w : ℂ) (hw : ‖w‖ ≤ (1 : ℝ) / 8)
      (him : |w.im| ≤ (7 : ℝ) / 128 * |z.im| * T.path.rate g.ratioNode z.re) :
      |Complex.arg (1 + w)| ≤ (1 : ℝ) / 16 * |z.im| * T.path.rate g.ratioNode z.re := by
    calc
      |Complex.arg (1 + w)| ≤ (8 / 7) * |w.im| := abs_arg_one_add_le hw
      _ ≤ (8 / 7) * ((7 : ℝ) / 128 * |z.im| * T.path.rate g.ratioNode z.re) :=
            mul_le_mul_of_nonneg_left him (by norm_num)
      _ = (1 : ℝ) / 16 * |z.im| * T.path.rate g.ratioNode z.re := by ring
  have hφEighth : |Complex.arg φ| ≤ (1 : ℝ) / 8 := by
    have hsum : |Complex.arg (1 + θn)| + |Complex.arg (1 + θd)| ≤ (1 : ℝ) / 16 + (1 : ℝ) / 16 := by
      linarith [hcorrAbs θn hθn, hcorrAbs θd hθd]
    linarith
  have hφEighthRel : |Complex.arg φ| ≤
      (1 : ℝ) / 8 * |z.im| * T.path.rate g.ratioNode z.re := by
    have hn := hcorrRel θn hθn8 hθnIm
    have hd := hcorrRel θd hθd8 hθdIm
    linarith
  have hunitRe : 0 < unit.re := by
    have hlt : |Complex.arg unit| < Real.pi / 2 := by
      have hpi : (1 : ℝ) / 8 < Real.pi / 2 := by nlinarith [Real.two_le_pi]
      exact lt_of_le_of_lt hunitAbs hpi
    have hdisj := Complex.abs_arg_lt_pi_div_two_iff.mp hlt
    rcases hdisj with hpos | hzero
    · exact hpos
    · have hnorm : 0 < ‖unit‖ := lt_of_lt_of_le hc₀ hunitLow
      exact absurd hzero (norm_pos_iff.mp hnorm)
  have hφRe : 0 < φ.re := by
    have hlt : |Complex.arg φ| < Real.pi / 2 := by
      have hpi : (1 : ℝ) / 8 < Real.pi / 2 := by nlinarith [Real.two_le_pi]
      exact lt_of_le_of_lt hφEighth hpi
    have hdisj := Complex.abs_arg_lt_pi_div_two_iff.mp hlt
    rcases hdisj with hpos | hzero
    · exact hpos
    · have hden0 : 1 + θd ≠ 0 := ne_of_apply_ne Complex.re hreDpos.ne'
      have hφ0 : φ ≠ 0 := by
        intro h
        have hnum : 1 + θn = 0 := by
          have hquot : (1 + θn) / (1 + θd) = 0 := by simpa [φ] using h
          exact (div_eq_zero_iff.mp hquot).resolve_right hden0
        have hre0 := hreN
        rw [hnum] at hre0
        simp at hre0
        norm_num at hre0
      exact absurd hzero hφ0
  have hargU : Complex.arg U = Complex.arg unit + Complex.arg φ := by
    dsimp [U]
    exact arg_mul_eq_add hunitRe hφRe
  have htri : |Complex.arg U| ≤ |Complex.arg unit| + |Complex.arg φ| := by
    rw [hargU]
    exact abs_add_le _ _
  have hnormU : ‖U‖ = ‖unit‖ * ‖1 + θn‖ / ‖1 + θd‖ := by
    dsimp [U, φ]
    rw [norm_mul, norm_div, mul_div_assoc]
  have hlowN : (7 : ℝ) / 8 ≤ ‖1 + θn‖ := one_add_norm_lower hθn8
  have hupN : ‖1 + θn‖ ≤ (9 : ℝ) / 8 := one_add_norm_upper hθn8
  have hlowD : (7 : ℝ) / 8 ≤ ‖1 + θd‖ := one_add_norm_lower hθd8
  have hupD : ‖1 + θd‖ ≤ (9 : ℝ) / 8 := one_add_norm_upper hθd8
  have hquotLow : (7 : ℝ) / 9 ≤ ‖1 + θn‖ / ‖1 + θd‖ := by
    have h1 : (7 : ℝ) / 8 / ‖1 + θd‖ ≤ ‖1 + θn‖ / ‖1 + θd‖ :=
      div_le_div_of_nonneg_right hlowN (norm_nonneg _)
    have h2 : (7 : ℝ) / 8 / ((9 : ℝ) / 8) ≤ (7 : ℝ) / 8 / ‖1 + θd‖ :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hupD
    have h79 : (7 : ℝ) / 8 / ((9 : ℝ) / 8) = (7 : ℝ) / 9 := by norm_num
    exact h79 ▸ h2.trans h1
  have hquotUp : ‖1 + θn‖ / ‖1 + θd‖ ≤ (9 : ℝ) / 7 := by
    have h1 : ‖1 + θn‖ / ‖1 + θd‖ ≤ (9 : ℝ) / 8 / ‖1 + θd‖ :=
      div_le_div_of_nonneg_right hupN (norm_nonneg _)
    have h2 : (9 : ℝ) / 8 / ‖1 + θd‖ ≤ (9 : ℝ) / 8 / ((7 : ℝ) / 8) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlowD
    have h97 : (9 : ℝ) / 8 / ((7 : ℝ) / 8) = (9 : ℝ) / 7 := by norm_num
    exact (h1.trans h2).trans_eq h97
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnormU]
    have hmul : c₀ * ((7 : ℝ) / 9) ≤ ‖unit‖ * (‖1 + θn‖ / ‖1 + θd‖) :=
      mul_le_mul hunitLow hquotLow (by positivity) (norm_nonneg _)
    simpa [mul_div_assoc] using hmul
  · rw [hnormU]
    have hmul : ‖unit‖ * (‖1 + θn‖ / ‖1 + θd‖) ≤ c₀⁻¹ * ((9 : ℝ) / 7) :=
      mul_le_mul hunitUp hquotUp (div_nonneg (norm_nonneg _) (by linarith)) (inv_pos.mpr hc₀).le
    simpa [mul_div_assoc] using hmul
  · linarith
  · have hrel : |Complex.arg unit| + |Complex.arg φ| ≤
        (1 : ℝ) / 4 * |z.im| * T.path.rate g.ratioNode z.re := by
      linarith
    exact htri.trans hrel

/-- Beyond a logarithm threshold on the ratio node, one unit of imaginary part forces the angular
height of that node below twice the retained phase, and the phase below the reciprocal scale. -/
private theorem ratio_phase_small {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m)
    (hlj : g.leadingNode 0 < j) (hjk : j ≤ g.ratioNode)
    (W : PacketRequest m n k b)
    (hW : 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (T : PacketTest F n b W),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
              let Z := flagScales (fastExtension D) (T.input z) g.ratioNode
              let unit := (fastPoleRatio g (fastExtension D)).unit
                (complexOrdinaryPart (T.input z))
              let θn := ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
                (complexOrdinaryPart (T.input z)) *
                  ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
              let θd := ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
                (complexOrdinaryPart (T.input z)) *
                  ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
              let U := unit * ((1 + θn) / (1 + θd))
              c₀ * ((7 : ℝ) / 9) ≤ ‖U‖ ∧ ‖U‖ ≤ c₀⁻¹ * ((9 : ℝ) / 7) ∧
                |Complex.arg U| ≤ (1 : ℝ) / 4 ∧
                |Complex.arg U| ≤ (1 : ℝ) / 4 * |z.im| * T.path.rate g.ratioNode z.re ∧
                0 < Z.re ∧ 0 < U.re ∧
                Real.exp (T.path.referenceLog g.ratioNode z.re - 1) ≤ ‖Z‖ ∧
                ∀ d : ℝ, 1 ≤ d → |((d : ℂ) * (Z * U)).im| < 1 →
                  |z.im| * T.path.rate g.ratioNode z.re ≤
                      2 * |Complex.arg Z + Complex.arg U| ∧
                    |Complex.arg Z + Complex.arg U| < (1 : ℝ) / 2 ∧
                    |Complex.arg Z + Complex.arg U| <
                      Real.pi / (2 * (d * ‖Z‖ * ‖U‖)) ∧
                    Real.pi ≤ d * ‖Z‖ * ‖U‖ := by
  obtain ⟨c₀, hc₀, Hfac, hHfac, hfac⟩ :=
    ratio_factor_bounds g G I κ ν hν j hlj hjk W hW M pw εm
  have hj0 : 0 < j.val := by
    have hlt : (g.leadingNode 0).val < j.val := Fin.lt_def.mp hlj
    omega
  have hm : 0 < m := hj0.trans j.isLt
  obtain ⟨Herr, hHerr, herr⟩ :=
    vanishingModulus_le_of_ready hm εm ((1 : ℝ) / 4) (by norm_num)
  have hconstPos : 0 < Real.pi * 9 / (7 * c₀) := by positivity
  let floor : ℝ := 1 + Real.log (Real.pi * 9 / (7 * c₀))
  let Hlog : RateThreshold m := ⟨[(RateExpression.logarithm g.ratioNode, floor)]⟩
  have hHlog : ∀ e ∈ Hlog.comparisons, ChartComparison e := by
    intro e he
    have he' : e = (RateExpression.logarithm g.ratioNode, floor) := by
      simpa [Hlog] using he
    left
    exact ⟨g.ratioNode, congrArg Prod.fst he'⟩
  refine ⟨c₀, hc₀, thresholdJoin (thresholdJoin Hfac Herr) Hlog,
    thresholdJoin_comparisons (thresholdJoin_comparisons hHfac hHerr) hHlog, ?_⟩
  intro T hT sign z hz hready hrooms
  have hsplit := ready_thresholdJoin.mp hready
  have hinner := ready_thresholdJoin.mp hsplit.1
  set E : FlagChartExtension D := (fastExtension D).restrict κ.radius κ.radius_pos
  set unit : ℂ := (fastPoleRatio g (fastExtension D)).unit (complexOrdinaryPart (T.input z))
  set θn : ℂ := ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
    (complexOrdinaryPart (T.input z)) *
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
  set θd : ℂ := ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
    (complexOrdinaryPart (T.input z)) *
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
  set U : ℂ := unit * ((1 + θn) / (1 + θd))
  set Z : ℂ := flagScales (fastExtension D) (T.input z) g.ratioNode
  obtain ⟨hUlow, hUup, hUarg, hUrel⟩ := hfac T hT sign z hz hinner.1 hrooms
  have hbg := hrooms.1 sign j z hz
  have hZeq : Z = (T.geometry.determination sign j).scale g.ratioNode z :=
    flagScales_input_eq_scale (fastExtension D) T hz hbg g.ratioNode
  have hlogEq : gluedLog T sign g.ratioNode z =
      (T.geometry.determination sign j).logarithm g.ratioNode z :=
    gluedLog_eq E T hrooms hz g.ratioNode
  set lg : ℂ := gluedLog T sign g.ratioNode z
  have hZexp : Z = Complex.exp lg := by
    rw [hZeq, BandDetermination.scale, ← hlogEq]
  have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have himLt : |lg.im| < Real.pi / 2 := by
    have him := glued_im_lt_pi_div_two E T hrooms hjk hj0 hz ht1
    rw [downSegment_one] at him
    simpa [lg] using him
  have hargZ : Complex.arg Z = lg.im := by
    have harg := glued_arg_eq_im E T hrooms hjk hj0 hz ht1
    rw [downSegment_one] at harg
    rw [hZexp]
    simpa [lg] using harg
  have hZre : 0 < Z.re := by
    rw [hZexp, Complex.exp_re]
    have hcos : 0 < Real.cos lg.im := by
      rw [abs_lt] at himLt
      exact Real.cos_pos_of_mem_Ioo ⟨himLt.1, himLt.2⟩
    exact mul_pos (Real.exp_pos _) hcos
  have hUre : 0 < U.re := by
    have hlt : |Complex.arg U| < Real.pi / 2 := by
      have hpi : (1 : ℝ) / 4 < Real.pi / 2 := by nlinarith [Real.two_le_pi]
      exact lt_of_le_of_lt hUarg hpi
    rcases Complex.abs_arg_lt_pi_div_two_iff.mp hlt with hpos | hzero
    · exact hpos
    · have hnorm : 0 < ‖U‖ := lt_of_lt_of_le (by positivity) hUlow
      exact absurd hzero (norm_pos_iff.mp hnorm)
  have hstart : (T.geometry.room sign j).start < z.re := hz.1
  have hpath : T.path.start < z.re :=
    lt_of_le_of_lt T.geometry.path_start ((T.geometry.common_start sign j).symm ▸ hstart)
  have herr14 : T.geometry.error.value z.re ≤ (1 : ℝ) / 4 :=
    (hT.testControls.2.2.2 z.re
      ((T.geometry.common_start sign j).symm ▸ hstart).le).trans (herr T.path z.re hpath hinner.2)
  have hratek : 0 < T.path.rate g.ratioNode z.re := by
    have hlog := (T.geometry.real_rate_bounds sign j g.ratioNode z.re hstart).1
    have hpos := T.geometry.reference_positive sign j g.ratioNode z.re hstart
    exact lt_of_lt_of_le (div_pos (by linarith) T.geometry.constant_positive) hlog
  have hImLog : |lg.im - z.im * T.path.rate g.ratioNode z.re| ≤
      T.geometry.error.value z.re * |z.im| * T.path.rate g.ratioNode z.re := by
    have h := T.geometry.angular_imaginary sign j g.ratioNode z hjk hz
    rw [← hlogEq] at h
    simpa [lg] using h
  have hReLog : |lg.re - T.path.referenceLog g.ratioNode z.re| ≤
      T.geometry.error.value z.re := by
    have h := T.geometry.angular_real sign j g.ratioNode z hjk hz
    rw [← hlogEq] at h
    simpa [lg] using h
  have hL : floor ≤ T.path.referenceLog g.ratioNode z.re := by
    have h := hsplit.2 (RateExpression.logarithm g.ratioNode, floor) (by simp [Hlog])
    change floor ≤ T.path.referenceLog g.ratioNode z.re at h
    exact h
  have hReGe : T.path.referenceLog g.ratioNode z.re - 1 ≤ lg.re := by
    have herr1 : T.geometry.error.value z.re ≤ 1 := herr14.trans (by norm_num)
    have hside := (abs_le.mp (hReLog.trans herr1)).1
    linarith
  have hnormZ : ‖Z‖ = Real.exp lg.re := by rw [hZexp, Complex.norm_exp]
  have hExpLow : Real.exp (T.path.referenceLog g.ratioNode z.re - 1) ≤ ‖Z‖ := by
    rw [hnormZ]
    exact Real.exp_le_exp.mpr hReGe
  have hpiExp : Real.pi ≤
      Real.exp (T.path.referenceLog g.ratioNode z.re - 1) * (c₀ * ((7 : ℝ) / 9)) := by
    have hlogle : Real.log (Real.pi * 9 / (7 * c₀)) ≤
        T.path.referenceLog g.ratioNode z.re - 1 := by
      dsimp [floor] at hL
      linarith
    have hexp : Real.pi * 9 / (7 * c₀) ≤
        Real.exp (T.path.referenceLog g.ratioNode z.re - 1) := by
      rw [← Real.exp_log hconstPos]
      exact Real.exp_le_exp.mpr hlogle
    have hmul := mul_le_mul_of_nonneg_right hexp
      (mul_nonneg hc₀.le (by norm_num : (0 : ℝ) ≤ 7 / 9))
    have hident : Real.pi * 9 / (7 * c₀) * (c₀ * ((7 : ℝ) / 9)) = Real.pi := by
      field_simp
    rw [← hident]
    exact hmul
  have hpiZU : Real.pi ≤ ‖Z‖ * ‖U‖ := by
    have hstep1 : Real.exp (T.path.referenceLog g.ratioNode z.re - 1) * (c₀ * ((7 : ℝ) / 9)) ≤
        ‖Z‖ * (c₀ * ((7 : ℝ) / 9)) :=
      mul_le_mul_of_nonneg_right hExpLow (mul_nonneg hc₀.le (by norm_num))
    have hstep2 : ‖Z‖ * (c₀ * ((7 : ℝ) / 9)) ≤ ‖Z‖ * ‖U‖ :=
      mul_le_mul_of_nonneg_left hUlow (norm_nonneg _)
    exact hpiExp.trans (hstep1.trans hstep2)
  refine ⟨hUlow, hUup, hUarg, hUrel, hZre, hUre, hExpLow, ?_⟩
  intro d hd1 him
  have hd : 0 < d := by linarith
  have hlarge : Real.pi ≤ d * ‖Z‖ * ‖U‖ := by
    have hnonneg : 0 ≤ ‖Z‖ * ‖U‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      Real.pi ≤ ‖Z‖ * ‖U‖ := hpiZU
      _ ≤ d * (‖Z‖ * ‖U‖) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hd1 hnonneg
      _ = d * ‖Z‖ * ‖U‖ := (mul_assoc _ _ _).symm
  have hphase := phase_small_of_large_scale hd hZre hUre hUarg him hlarge
  set height : ℝ := |z.im| * T.path.rate g.ratioNode z.re
  set ψ : ℝ := Complex.arg Z + Complex.arg U
  have hsub : Complex.arg Z = ψ - Complex.arg U := by
    dsimp [ψ]
    exact (add_sub_cancel_right (Complex.arg Z) (Complex.arg U)).symm
  have hargAbs : |Complex.arg Z| ≤ |ψ| + |Complex.arg U| := by
    calc
      |Complex.arg Z| = |ψ - Complex.arg U| := by rw [hsub]
      _ = |ψ + -Complex.arg U| := by rw [sub_eq_add_neg]
      _ ≤ |ψ| + |-Complex.arg U| := abs_add_le _ _
      _ = |ψ| + |Complex.arg U| := by rw [abs_neg]
  have hrev : |z.im * T.path.rate g.ratioNode z.re| ≤
      |lg.im| + |lg.im - z.im * T.path.rate g.ratioNode z.re| := by
    have hsum : z.im * T.path.rate g.ratioNode z.re =
        lg.im + -(lg.im - z.im * T.path.rate g.ratioNode z.re) := by
      rw [← sub_eq_add_neg]
      exact (sub_sub_cancel lg.im _).symm
    conv_lhs => rw [hsum]
    calc
      |lg.im + -(lg.im - z.im * T.path.rate g.ratioNode z.re)|
          ≤ |lg.im| + |-(lg.im - z.im * T.path.rate g.ratioNode z.re)| := abs_add_le _ _
      _ = |lg.im| + |lg.im - z.im * T.path.rate g.ratioNode z.re| := by rw [abs_neg]
  have habsRate : |z.im * T.path.rate g.ratioNode z.re| = height := by
    dsimp [height]
    rw [abs_mul, abs_of_nonneg hratek.le]
  have hImBound : |lg.im - z.im * T.path.rate g.ratioNode z.re| ≤
      T.geometry.error.value z.re * height := by
    have h := hImLog
    dsimp [height]
    rw [mul_assoc] at h
    exact h
  have hstep : height ≤ |ψ| + |Complex.arg U| + T.geometry.error.value z.re * height := by
    have hdist : height ≤ |lg.im| + |lg.im - z.im * T.path.rate g.ratioNode z.re| := by
      rw [← habsRate]
      exact hrev
    have himAbs : |lg.im| = |Complex.arg Z| := by rw [hargZ]
    linarith
  have hrelHeight : |Complex.arg U| ≤ ((1 : ℝ) / 4) * height := by
    simpa [height, mul_assoc] using hUrel
  have herrMul : T.geometry.error.value z.re * height ≤ ((1 : ℝ) / 4) * height :=
    mul_le_mul_of_nonneg_right herr14 (mul_nonneg (abs_nonneg _) hratek.le)
  have htri : height ≤ |ψ| + ((1 : ℝ) / 4) * height + ((1 : ℝ) / 4) * height := by
    linarith
  have hheight : height ≤ 2 * |ψ| :=
    phase_height_bound (mul_nonneg (abs_nonneg _) hratek.le) le_rfl le_rfl htri
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [height, ψ] using hheight
  · simpa only [ψ] using hphase.1
  · simpa only [ψ] using hphase.2
  · exact hlarge

/-- One unit of imaginary part puts the real part of the scaled retained product within `eta`
of the product of the moduli. -/
private theorem ratio_phase_real_gap {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m)
    (hlj : g.leadingNode 0 < j) (hjk : j ≤ g.ratioNode)
    (W : PacketRequest m n k b)
    (hW : 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (eta : ℝ) (heta : 0 < eta) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (T : PacketTest F n b W),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
              let Z := flagScales (fastExtension D) (T.input z) g.ratioNode
              let unit := (fastPoleRatio g (fastExtension D)).unit
                (complexOrdinaryPart (T.input z))
              let θn := ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
                (complexOrdinaryPart (T.input z)) *
                  ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
              let θd := ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
                (complexOrdinaryPart (T.input z)) *
                  ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
              let U := unit * ((1 + θn) / (1 + θd))
              ∀ d : ℝ, 1 ≤ d → |((d : ℂ) * (Z * U)).im| < 1 →
                |((d : ℂ) * (Z * U)).re - d * ‖Z‖ * ‖U‖| ≤ eta := by
  obtain ⟨c₀, hc₀, Hphase, hHphase, hphase⟩ :=
    ratio_phase_small g G I κ ν hν j hlj hjk W hW M pw εm
  have harg : 0 < (1 / eta) * (9 : ℝ) / (7 * c₀) := by positivity
  let floor : ℝ := 1 + Real.log ((1 / eta) * (9 : ℝ) / (7 * c₀))
  let Heta : RateThreshold m := ⟨[(RateExpression.logarithm g.ratioNode, floor)]⟩
  have hHeta : ∀ e ∈ Heta.comparisons, ChartComparison e := by
    intro e he
    have he' : e = (RateExpression.logarithm g.ratioNode, floor) := by
      simpa [Heta] using he
    left
    exact ⟨g.ratioNode, congrArg Prod.fst he'⟩
  refine ⟨thresholdJoin Hphase Heta, thresholdJoin_comparisons hHphase hHeta, ?_⟩
  intro T hT sign z hz hready hrooms
  have hsplit := ready_thresholdJoin.mp hready
  set unit : ℂ := (fastPoleRatio g (fastExtension D)).unit (complexOrdinaryPart (T.input z))
  set θn : ℂ := ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
    (complexOrdinaryPart (T.input z)) *
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
  set θd : ℂ := ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
    (complexOrdinaryPart (T.input z)) *
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
  set U : ℂ := unit * ((1 + θn) / (1 + θd))
  set Z : ℂ := flagScales (fastExtension D) (T.input z) g.ratioNode
  obtain ⟨hUlow, _, _, _, _, _, hExp, hrest⟩ :=
    hphase T hT sign z hz hsplit.1 hrooms
  change ∀ d : ℝ, 1 ≤ d → |((d : ℂ) * (Z * U)).im| < 1 →
    |((d : ℂ) * (Z * U)).re - d * ‖Z‖ * ‖U‖| ≤ eta
  intro d hd1 him
  obtain ⟨_, hhalf, _, hpi⟩ := hrest d hd1 him
  have hd : 0 < d := by linarith
  have hL : floor ≤ T.path.referenceLog g.ratioNode z.re := by
    have h := hsplit.2 (RateExpression.logarithm g.ratioNode, floor) (by simp [Heta])
    change floor ≤ T.path.referenceLog g.ratioNode z.re at h
    exact h
  have hlogle : Real.log ((1 / eta) * (9 : ℝ) / (7 * c₀)) ≤
      T.path.referenceLog g.ratioNode z.re - 1 := by
    dsimp [floor] at hL
    linarith
  have hexp : (1 / eta) * (9 : ℝ) / (7 * c₀) ≤
      Real.exp (T.path.referenceLog g.ratioNode z.re - 1) := by
    rw [← Real.exp_log harg]
    exact Real.exp_le_exp.mpr hlogle
  have hident : (1 / eta) * (9 : ℝ) / (7 * c₀) * (c₀ * ((7 : ℝ) / 9)) = 1 / eta := by
    field_simp
  have hbase : 1 / eta ≤
      Real.exp (T.path.referenceLog g.ratioNode z.re - 1) * (c₀ * ((7 : ℝ) / 9)) := by
    have hmul : (1 / eta) * (9 : ℝ) / (7 * c₀) * (c₀ * ((7 : ℝ) / 9)) ≤
        Real.exp (T.path.referenceLog g.ratioNode z.re - 1) * (c₀ * ((7 : ℝ) / 9)) :=
      mul_le_mul_of_nonneg_right hexp (mul_nonneg hc₀.le (by norm_num))
    rw [← hident]
    exact hmul
  have hP : 1 / eta ≤ d * ‖Z‖ * ‖U‖ := by
    have hstep1 : Real.exp (T.path.referenceLog g.ratioNode z.re - 1) * (c₀ * ((7 : ℝ) / 9)) ≤
        ‖Z‖ * (c₀ * ((7 : ℝ) / 9)) :=
      mul_le_mul_of_nonneg_right hExp (mul_nonneg hc₀.le (by norm_num))
    have hstep2 : ‖Z‖ * (c₀ * ((7 : ℝ) / 9)) ≤ ‖Z‖ * ‖U‖ :=
      mul_le_mul_of_nonneg_left hUlow (norm_nonneg _)
    have hnonneg : 0 ≤ ‖Z‖ * ‖U‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      (1 : ℝ) / eta ≤
          Real.exp (T.path.referenceLog g.ratioNode z.re - 1) * (c₀ * ((7 : ℝ) / 9)) := hbase
      _ ≤ ‖Z‖ * ‖U‖ := hstep1.trans hstep2
      _ ≤ d * (‖Z‖ * ‖U‖) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right hd1 hnonneg
      _ = d * ‖Z‖ * ‖U‖ := (mul_assoc _ _ _).symm
  have hZ0 : Z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hExp)
  have hU0 : U ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hUlow)
  have hψ : |Complex.arg Z + Complex.arg U| < Real.pi / 2 := by
    have hhalfpi : (1 : ℝ) / 2 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    exact lt_of_lt_of_le hhalf hhalfpi
  have hre := scaled_re_pos hd hZ0 hU0 hψ
  have hPpos : 0 < d * ‖Z‖ * ‖U‖ := lt_of_lt_of_le Real.pi_pos hpi
  have hn : 1 ≤ ‖(d : ℂ) * (Z * U)‖ := by
    have hnorm : ‖(d : ℂ) * (Z * U)‖ = d * ‖Z‖ * ‖U‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le, norm_mul]
      ring
    rw [hnorm]
    exact le_trans (by linarith [Real.two_le_pi]) hpi
  have hgap := scaled_re_gap hd him.le hre hn
  have hle : 1 / (d * ‖Z‖ * ‖U‖) ≤ eta := by
    rw [div_le_iff₀ hPpos]
    have h1 : (1 : ℝ) ≤ (d * ‖Z‖ * ‖U‖) * eta := (div_le_iff₀ heta).mp hP
    rwa [mul_comm] at h1
  exact hgap.trans hle

/-- Beyond a vanishing-error threshold, one unit of imaginary part moves the ratio-node scale
modulus by at most `eta / d` between a room point and the real point of the same column. -/
private theorem ratio_scale_real_gap {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m)
    (hlj : g.leadingNode 0 < j) (hjk : j ≤ g.ratioNode)
    (W : PacketRequest m n k b)
    (hW : 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (eta : ℝ) (heta : 0 < eta) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (T : PacketTest F n b W),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
              let Z := flagScales (fastExtension D) (T.input z) g.ratioNode
              let unit := (fastPoleRatio g (fastExtension D)).unit
                (complexOrdinaryPart (T.input z))
              let θn := ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
                (complexOrdinaryPart (T.input z)) *
                  ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
              let θd := ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
                (complexOrdinaryPart (T.input z)) *
                  ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
              let U := unit * ((1 + θn) / (1 + θd))
              ∀ d : ℝ, 1 ≤ d → |((d : ℂ) * (Z * U)).im| < 1 →
                d * |‖Z‖ - ‖Complex.exp (gluedLog T sign g.ratioNode (z.re : ℂ))‖| ≤ eta := by
  obtain ⟨c₀, hc₀, Hphase, hHphase, hphase⟩ :=
    ratio_phase_small g G I κ ν hν j hlj hjk W hW M pw εm
  have hformula : 0 < eta * 7 * c₀ / (18 * Real.exp 1 * Real.pi) := by positivity
  let δ : ℝ := min 1 (eta * 7 * c₀ / (18 * Real.exp 1 * Real.pi))
  have hδ : 0 < δ := lt_min (by norm_num) hformula
  have hm : 0 < m := by
    have hj0 : 0 < j.val := by
      have hlt : (g.leadingNode 0).val < j.val := Fin.lt_def.mp hlj
      omega
    exact hj0.trans j.isLt
  obtain ⟨Herr, hHerr, herr⟩ := vanishingModulus_le_of_ready hm εm δ hδ
  refine ⟨thresholdJoin Hphase Herr, thresholdJoin_comparisons hHphase hHerr, ?_⟩
  intro T hT sign z hz hready hrooms
  have hsplit := ready_thresholdJoin.mp hready
  set E : FlagChartExtension D := (fastExtension D).restrict κ.radius κ.radius_pos
  set unit : ℂ := (fastPoleRatio g (fastExtension D)).unit (complexOrdinaryPart (T.input z))
  set θn : ℂ := ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
    (complexOrdinaryPart (T.input z)) *
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
  set θd : ℂ := ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
    (complexOrdinaryPart (T.input z)) *
      ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
  set U : ℂ := unit * ((1 + θn) / (1 + θd))
  set Z : ℂ := flagScales (fastExtension D) (T.input z) g.ratioNode
  set lg : ℂ := gluedLog T sign g.ratioNode z
  set lgr : ℂ := gluedLog T sign g.ratioNode (z.re : ℂ)
  set Zr : ℂ := Complex.exp lgr
  obtain ⟨hUlow, _, _, _, _, _, _, hrest⟩ :=
    hphase T hT sign z hz hsplit.1 hrooms
  have hbg := hrooms.1 sign j z hz
  have hZeq : Z = (T.geometry.determination sign j).scale g.ratioNode z :=
    flagScales_input_eq_scale (fastExtension D) T hz hbg g.ratioNode
  have hlogEq : lg = (T.geometry.determination sign j).logarithm g.ratioNode z :=
    gluedLog_eq E T hrooms hz g.ratioNode
  have hZexp : Z = Complex.exp lg := by
    rw [hZeq, BandDetermination.scale, ← hlogEq]
  have hstart : (T.geometry.room sign j).start < z.re := hz.1
  have hpath : T.path.start < z.re :=
    lt_of_le_of_lt T.geometry.path_start ((T.geometry.common_start sign j).symm ▸ hstart)
  have herrδ : T.geometry.error.value z.re ≤ δ :=
    (hT.testControls.2.2.2 z.re
      ((T.geometry.common_start sign j).symm ▸ hstart).le).trans (herr T.path z.re hpath hsplit.2)
  have hratek : 0 < T.path.rate g.ratioNode z.re := by
    have hlog := (T.geometry.real_rate_bounds sign j g.ratioNode z.re hstart).1
    have hpos := T.geometry.reference_positive sign j g.ratioNode z.re hstart
    exact lt_of_lt_of_le (div_pos (by linarith) T.geometry.constant_positive) hlog
  change ∀ d : ℝ, 1 ≤ d → |((d : ℂ) * (Z * U)).im| < 1 →
    d * |‖Z‖ - ‖Zr‖| ≤ eta
  intro d hd1 him
  obtain ⟨hheight, hhalf, hrecip, hpi⟩ := hrest d hd1 him
  have hd : 0 < d := by linarith
  set height : ℝ := |z.im| * T.path.rate g.ratioNode z.re
  set ψ : ℝ := Complex.arg Z + Complex.arg U
  set err : ℝ := T.geometry.error.value z.re
  have hheightψ : height ≤ 2 * |ψ| := by
    simpa only [height, ψ] using hheight
  have hrecipψ : |ψ| < Real.pi / (2 * (d * ‖Z‖ * ‖U‖)) := by
    simpa only [ψ] using hrecip
  have hheight1 : height ≤ 1 := by
    have htwo : 2 * |ψ| < 1 := by
      have hmul : 2 * |ψ| < 2 * ((1 : ℝ) / 2) :=
        mul_lt_mul_of_pos_left hhalf (by norm_num)
      simpa using hmul
    exact le_of_lt (lt_of_le_of_lt hheightψ htwo)
  have herr1 : err ≤ 1 := herrδ.trans (min_le_left _ _)
  have herrFormula : err ≤ eta * 7 * c₀ / (18 * Real.exp 1 * Real.pi) :=
    herrδ.trans (min_le_right _ _)
  have hheightErr : height * err ≤ 1 := by
    have hmul : height * err ≤ 1 * 1 :=
      mul_le_mul hheight1 herr1 (T.geometry.error.nonnegative z.re) (by norm_num)
    simpa using hmul
  have hprod : |z.im| * err * T.path.rate g.ratioNode z.re = height * err := by
    dsimp [height, err]
    ring
  have hsmall : |z.im| * T.geometry.error.value z.re * T.path.rate g.ratioNode z.re ≤ 1 := by
    rw [show T.geometry.error.value z.re = err from rfl, hprod]
    exact hheightErr
  have hre : |lg.re - lgr.re| ≤ height * err := by
    have hgap := vertical_re_gap E T hrooms hjk hz
    rw [show gluedLog T sign g.ratioNode z = lg from rfl,
      show gluedLog T sign g.ratioNode (z.re : ℂ) = lgr from rfl,
      show T.geometry.error.value z.re = err from rfl, hprod] at hgap
    exact hgap
  have hre1 : |lg.re - lgr.re| ≤ 1 := hre.trans hheightErr
  have hnZ : ‖Z‖ = Real.exp lg.re := by rw [hZexp, Complex.norm_exp]
  have hnZr : ‖Zr‖ = Real.exp lgr.re := by
    dsimp [Zr]
    exact Complex.norm_exp lgr
  have hZrZ : ‖Zr‖ ≤ ‖Z‖ * Real.exp 1 := by
    rw [hnZ, hnZr]
    have hmul : Real.exp lgr.re = Real.exp lg.re * Real.exp (lgr.re - lg.re) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmul]
    have habs_le : lgr.re - lg.re ≤ |lg.re - lgr.re| := by
      have hself : lgr.re - lg.re ≤ |lgr.re - lg.re| := le_abs_self _
      rwa [abs_sub_comm] at hself
    have hexp_le : Real.exp (lgr.re - lg.re) ≤ Real.exp |lg.re - lgr.re| :=
      Real.exp_le_exp.mpr habs_le
    have hexp1 : Real.exp |lg.re - lgr.re| ≤ Real.exp 1 := Real.exp_le_exp.mpr hre1
    exact mul_le_mul_of_nonneg_left (hexp_le.trans hexp1) (Real.exp_pos _).le
  have hPpos : 0 < d * ‖Z‖ * ‖U‖ := lt_of_lt_of_le Real.pi_pos hpi
  have htwoψ : 2 * |ψ| < Real.pi / (d * ‖Z‖ * ‖U‖) := by
    have hmul : 2 * |ψ| < 2 * (Real.pi / (2 * (d * ‖Z‖ * ‖U‖))) :=
      mul_lt_mul_of_pos_left hrecipψ (by norm_num)
    have hident : 2 * (Real.pi / (2 * (d * ‖Z‖ * ‖U‖))) =
        Real.pi / (d * ‖Z‖ * ‖U‖) := by
      field_simp
    exact hmul.trans_eq hident
  have hheightP : height ≤ Real.pi / (d * ‖Z‖ * ‖U‖) :=
    le_of_lt (lt_of_le_of_lt hheightψ htwoψ)
  have hUpos : 0 < ‖U‖ := lt_of_lt_of_le (by positivity) hUlow
  have hscale : d * ‖Z‖ * height ≤ Real.pi / ‖U‖ := by
    have hmul : height * (d * ‖Z‖ * ‖U‖) ≤ Real.pi := (le_div_iff₀ hPpos).mp hheightP
    have hrearr : d * ‖Z‖ * height * ‖U‖ = height * (d * ‖Z‖ * ‖U‖) := by ring
    have hmul' : d * ‖Z‖ * height * ‖U‖ ≤ Real.pi := by rwa [hrearr]
    exact (le_div_iff₀ hUpos).mpr hmul'
  have hinv : (1 : ℝ) / ‖U‖ ≤ 9 / (7 * c₀) := by
    have hbase : (1 : ℝ) / ‖U‖ ≤ 1 / (c₀ * ((7 : ℝ) / 9)) :=
      one_div_le_one_div_of_le (by positivity) hUlow
    have hident : (1 : ℝ) / (c₀ * ((7 : ℝ) / 9)) = 9 / (7 * c₀) := by field_simp
    exact hbase.trans_eq hident
  have hpiU : Real.pi / ‖U‖ ≤ Real.pi * 9 / (7 * c₀) := by
    have hmul := mul_le_mul_of_nonneg_left hinv Real.pi_nonneg
    have hleft : Real.pi * ((1 : ℝ) / ‖U‖) = Real.pi / ‖U‖ := by ring
    have hright : Real.pi * (9 / (7 * c₀)) = Real.pi * 9 / (7 * c₀) := by ring
    rw [← hleft, ← hright]
    exact hmul
  have hZrHeight : d * ‖Zr‖ * height ≤ Real.exp 1 * (Real.pi * 9 / (7 * c₀)) := by
    have hdh : 0 ≤ d * height := mul_nonneg hd.le (mul_nonneg (abs_nonneg _) hratek.le)
    calc
      d * ‖Zr‖ * height = d * height * ‖Zr‖ := by ring
      _ ≤ d * height * (‖Z‖ * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hZrZ hdh
      _ = Real.exp 1 * (d * ‖Z‖ * height) := by ring
      _ ≤ Real.exp 1 * (Real.pi / ‖U‖) :=
        mul_le_mul_of_nonneg_left hscale (Real.exp_pos _).le
      _ ≤ Real.exp 1 * (Real.pi * 9 / (7 * c₀)) :=
        mul_le_mul_of_nonneg_left hpiU (Real.exp_pos _).le
  have hdrift := scale_modulus_drift E T hrooms hjk hz hsmall
  have hdiff : |‖Z‖ - ‖Zr‖| ≤ 2 * ‖Zr‖ * (height * err) := by
    have hnormZ : ‖Complex.exp (gluedLog T sign g.ratioNode z)‖ = ‖Z‖ := by
      rw [← hZexp]
    have hnormZr : ‖Complex.exp (gluedLog T sign g.ratioNode (z.re : ℂ))‖ = ‖Zr‖ := by
      rw [show gluedLog T sign g.ratioNode (z.re : ℂ) = lgr from rfl]
    rw [hnormZ, hnormZr, hprod] at hdrift
    exact hdrift
  have hscaled : d * |‖Z‖ - ‖Zr‖| ≤
      err * (2 * Real.exp 1 * (Real.pi * 9 / (7 * c₀))) := by
    have hnonneg : 0 ≤ d := hd.le
    have hstep : d * |‖Z‖ - ‖Zr‖| ≤ d * (2 * ‖Zr‖ * (height * err)) :=
      mul_le_mul_of_nonneg_left hdiff hnonneg
    have hfactor : d * (2 * ‖Zr‖ * (height * err)) =
        err * (2 * (d * ‖Zr‖ * height)) := by ring
    have htwo : err * (2 * (d * ‖Zr‖ * height)) ≤
        err * (2 * (Real.exp 1 * (Real.pi * 9 / (7 * c₀)))) := by
      refine mul_le_mul_of_nonneg_left ?_ (T.geometry.error.nonnegative z.re)
      exact mul_le_mul_of_nonneg_left hZrHeight (by norm_num : (0 : ℝ) ≤ 2)
    have hconst : err * (2 * (Real.exp 1 * (Real.pi * 9 / (7 * c₀)))) =
        err * (2 * Real.exp 1 * (Real.pi * 9 / (7 * c₀))) := by ring
    exact hstep.trans (hfactor ▸ htwo.trans_eq hconst)
  have hident : (eta * 7 * c₀ / (18 * Real.exp 1 * Real.pi)) *
      (2 * Real.exp 1 * (Real.pi * 9 / (7 * c₀))) = eta := by
    field_simp
    norm_num
  have hbudget : err * (2 * Real.exp 1 * (Real.pi * 9 / (7 * c₀))) ≤ eta := by
    have hmul : err * (2 * Real.exp 1 * (Real.pi * 9 / (7 * c₀))) ≤
        (eta * 7 * c₀ / (18 * Real.exp 1 * Real.pi)) *
          (2 * Real.exp 1 * (Real.pi * 9 / (7 * c₀))) :=
      mul_le_mul_of_nonneg_right herrFormula (by positivity)
    rwa [hident] at hmul
  exact hscaled.trans hbudget

/-- Beyond logarithm thresholds on the room and the ratio node, one unit of imaginary part moves the
retained unit by at most `eta / (d ‖Z‖)` between a room point and the real point of the same column. -/
private theorem ratio_unit_real_gap {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m)
    (hlj : g.leadingNode 0 < j) (hjk : j ≤ g.ratioNode)
    (W : PacketRequest m n k b)
    (hW : 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (eta : ℝ) (heta : 0 < eta) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (T : PacketTest F n b W),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
              let Z := flagScales (fastExtension D) (T.input z) g.ratioNode
              let unit := (fastPoleRatio g (fastExtension D)).unit
                (complexOrdinaryPart (T.input z))
              let θn := ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
                (complexOrdinaryPart (T.input z)) *
                  ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
              let θd := ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
                (complexOrdinaryPart (T.input z)) *
                  ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
              let U := unit * ((1 + θn) / (1 + θd))
              ∀ d : ℝ, 1 ≤ d → |((d : ℂ) * (Z * U)).im| < 1 →
                d * ‖Z‖ *
                  ‖unit - (fastPoleRatio g (fastExtension D)).unit
                    (complexOrdinaryPart (T.input (z.re : ℂ)))‖ ≤ eta := by
  obtain ⟨c₀, hc₀, Hphase, hHphase, hphase⟩ :=
    ratio_phase_small g G I κ ν hν j hlj hjk W hW M pw εm
  by_cases hM : 0 < M
  · have hp0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
    have hp1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
    set p : ℝ := g.leadingCoeff 0 / g.leadingCoeff 1
    have hp : 0 < p := by
      dsimp [p]
      exact div_pos hp0 hp1
    set C : ℝ := p * Real.exp (3 * κ.backgroundBound) * 6 * M * Real.pi * 9 / (7 * c₀)
    have hC : 0 < C := by
      dsimp [C]
      positivity
    let floorJ : ℝ := 3 * (M + 1) * M * M
    let floorK : ℝ := M * C / eta
    have hfloorJ : 0 < floorJ := by
      dsimp [floorJ]
      positivity
    have hfloorK : 0 < floorK := by
      dsimp [floorK]
      positivity
    let Hj : RateThreshold m := ⟨[(RateExpression.logarithm j, floorJ)]⟩
    let Hk : RateThreshold m := ⟨[(RateExpression.logarithm g.ratioNode, floorK)]⟩
    have hHj : ∀ e ∈ Hj.comparisons, ChartComparison e := by
      intro e he
      have he' : e = (RateExpression.logarithm j, floorJ) := by simpa [Hj] using he
      left
      exact ⟨j, congrArg Prod.fst he'⟩
    have hHk : ∀ e ∈ Hk.comparisons, ChartComparison e := by
      intro e he
      have he' : e = (RateExpression.logarithm g.ratioNode, floorK) := by simpa [Hk] using he
      left
      exact ⟨g.ratioNode, congrArg Prod.fst he'⟩
    refine ⟨thresholdJoin Hphase (thresholdJoin Hj Hk),
      thresholdJoin_comparisons hHphase (thresholdJoin_comparisons hHj hHk), ?_⟩
    intro T hT sign z hz hready hrooms
    have hsplit := ready_thresholdJoin.mp hready
    have hlogs := ready_thresholdJoin.mp hsplit.2
    set unit : ℂ := (fastPoleRatio g (fastExtension D)).unit (complexOrdinaryPart (T.input z))
    set θn : ℂ := ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
      (complexOrdinaryPart (T.input z)) *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
    set θd : ℂ := ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
      (complexOrdinaryPart (T.input z)) *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)).1 t
    set U : ℂ := unit * ((1 + θn) / (1 + θd))
    set Z : ℂ := flagScales (fastExtension D) (T.input z) g.ratioNode
    obtain ⟨hUlow, _, _, _, _, _, _, hrest⟩ := hphase T hT sign z hz hsplit.1 hrooms
    have ⟨hbox, _, _, _, _, hdrift, _, hconst, _, _, _, _, _⟩ := hT
    have hstart : (T.geometry.room sign j).start < z.re := hz.1
    have hLj : floorJ ≤ T.path.referenceLog j z.re := by
      have h := hlogs.1 (RateExpression.logarithm j, floorJ) (by simp [Hj])
      change floorJ ≤ T.path.referenceLog j z.re at h
      exact h
    have hLk : floorK ≤ T.path.referenceLog g.ratioNode z.re := by
      have h := hlogs.2 (RateExpression.logarithm g.ratioNode, floorK) (by simp [Hk])
      change floorK ≤ T.path.referenceLog g.ratioNode z.re at h
      exact h
    have hratej : floorJ / M ≤ T.path.rate j z.re := by
      have hlow := (T.geometry.real_rate_bounds sign j j z.re hstart).1
      have hdiv : floorJ / M ≤ T.path.referenceLog j z.re / T.geometry.constant :=
        div_le_div₀ (hfloorJ.le.trans hLj) hLj T.geometry.constant_positive hconst
      exact hdiv.trans hlow
    have hratek : floorK / M ≤ T.path.rate g.ratioNode z.re := by
      have hlow := (T.geometry.real_rate_bounds sign j g.ratioNode z.re hstart).1
      have hdiv : floorK / M ≤ T.path.referenceLog g.ratioNode z.re / T.geometry.constant :=
        div_le_div₀ (hfloorK.le.trans hLk) hLk T.geometry.constant_positive hconst
      exact hdiv.trans hlow
    have hv : |z.im| ≤ 1 / (3 * (M + 1)) := by
      have hwidth := T.geometry.angular_width sign j z hz
      have hposj : 0 < T.path.rate j z.re :=
        lt_of_lt_of_le (div_pos hfloorJ hM) hratej
      have hle : T.geometry.constant / T.path.rate j z.re ≤ M / (floorJ / M) := by
        have hconstRate : T.geometry.constant / T.path.rate j z.re ≤ M / T.path.rate j z.re :=
          div_le_div_of_nonneg_right hconst hposj.le
        have hrateInv : M / T.path.rate j z.re ≤ M / (floorJ / M) :=
          div_le_div_of_nonneg_left hM.le (div_pos hfloorJ hM) hratej
        exact hconstRate.trans hrateInv
      have hident : M / (floorJ / M) = 1 / (3 * (M + 1)) := by
        dsimp [floorJ]
        field_simp
      exact hwidth.trans (hle.trans_eq hident)
    have hv1 : |z.im| ≤ 1 := by
      have hsmall : 1 / (3 * (M + 1)) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      exact hv.trans hsmall
    have hj0 : 0 < m := by
      have hlt : 0 < j.val := by
        have hval : (g.leadingNode 0).val < j.val := Fin.lt_def.mp hlj
        omega
      exact hlt.trans j.isLt
    let j0 : Fin m := ⟨0, hj0⟩
    have hstart0 : (T.geometry.room sign j0).start < z.re := by
      rw [T.geometry.common_start sign j0, ← T.geometry.common_start sign j]
      exact hstart
    have hroot : (z.re : ℂ) ∈ (T.geometry.room sign j0).domain :=
      T.geometry.root_ray j0 rfl sign z.re hstart0
    have hrealIm : |(z.re : ℂ).im| ≤ 1 := by simp
    change ∀ d : ℝ, 1 ≤ d → |((d : ℂ) * (Z * U)).im| < 1 →
      d * ‖Z‖ * ‖unit - (fastPoleRatio g (fastExtension D)).unit
        (complexOrdinaryPart (T.input (z.re : ℂ)))‖ ≤ eta
    intro d hd1 him
    obtain ⟨hheight, hhalf, hrecip, hpi⟩ := hrest d hd1 him
    have hd : 0 < d := by linarith
    have hratePos : 0 < T.path.rate g.ratioNode z.re :=
      lt_of_lt_of_le (div_pos hfloorK hM) hratek
    set height : ℝ := |z.im| * T.path.rate g.ratioNode z.re
    set ψ : ℝ := Complex.arg Z + Complex.arg U
    have hheightψ : height ≤ 2 * |ψ| := by simpa only [height, ψ] using hheight
    have hrecipψ : |ψ| < Real.pi / (2 * (d * ‖Z‖ * ‖U‖)) := by simpa only [ψ] using hrecip
    have hPpos : 0 < d * ‖Z‖ * ‖U‖ := lt_of_lt_of_le Real.pi_pos hpi
    have htwoψ : 2 * |ψ| < Real.pi / (d * ‖Z‖ * ‖U‖) := by
      have hmul : 2 * |ψ| < 2 * (Real.pi / (2 * (d * ‖Z‖ * ‖U‖))) :=
        mul_lt_mul_of_pos_left hrecipψ (by norm_num)
      have hident : 2 * (Real.pi / (2 * (d * ‖Z‖ * ‖U‖))) =
          Real.pi / (d * ‖Z‖ * ‖U‖) := by field_simp
      exact hmul.trans_eq hident
    have hheightP : height ≤ Real.pi / (d * ‖Z‖ * ‖U‖) :=
      le_of_lt (lt_of_le_of_lt hheightψ htwoψ)
    have hUpos : 0 < ‖U‖ := lt_of_lt_of_le (by positivity) hUlow
    have hscale : d * ‖Z‖ * height ≤ Real.pi / ‖U‖ := by
      have hmul : height * (d * ‖Z‖ * ‖U‖) ≤ Real.pi := (le_div_iff₀ hPpos).mp hheightP
      have hrearr : d * ‖Z‖ * height * ‖U‖ = height * (d * ‖Z‖ * ‖U‖) := by ring
      have hmul' : d * ‖Z‖ * height * ‖U‖ ≤ Real.pi := by rwa [hrearr]
      exact (le_div_iff₀ hUpos).mpr hmul'
    have hinv : Real.pi / ‖U‖ ≤ Real.pi * 9 / (7 * c₀) := by
      have hbase : (1 : ℝ) / ‖U‖ ≤ 1 / (c₀ * ((7 : ℝ) / 9)) :=
        one_div_le_one_div_of_le (by positivity) hUlow
      have hident : (1 : ℝ) / (c₀ * ((7 : ℝ) / 9)) = 9 / (7 * c₀) := by field_simp
      have hmul := mul_le_mul_of_nonneg_left (hbase.trans_eq hident) Real.pi_nonneg
      have hleft : Real.pi * ((1 : ℝ) / ‖U‖) = Real.pi / ‖U‖ := by ring
      have hright : Real.pi * (9 / (7 * c₀)) = Real.pi * 9 / (7 * c₀) := by ring
      rw [← hleft, ← hright]
      exact hmul
    have hcolumn : d * ‖Z‖ * |z.im| ≤ (Real.pi * 9 / (7 * c₀)) / T.path.rate g.ratioNode z.re := by
      have hdiv : d * ‖Z‖ * |z.im| = (d * ‖Z‖ * height) / T.path.rate g.ratioNode z.re := by
        dsimp [height]
        field_simp [hratePos.ne']
      rw [hdiv]
      exact div_le_div_of_nonneg_right (hscale.trans hinv) hratePos.le
    let B := (fastExtension D).background
    let x := T.ordinary.value z
    let xr := T.ordinary.value (z.re : ℂ)
    have hxbox : x ∈ κ.box := by
      simpa [x] using hbox sign j z hz
    have hrbox : xr ∈ κ.box := by
      simpa [xr] using hbox sign j0 (z.re : ℂ) hroot
    have hBz (l : Fin m) : ‖B x l‖ ≤ κ.backgroundBound := κ.box_background x hxbox l
    have hBr (l : Fin m) : ‖B xr l‖ ≤ κ.backgroundBound := κ.box_background xr hrbox l
    have hnear (l : Fin m) : ‖B x l - B xr l‖ ≤ M * |z.im| := by
      have hcomp := hdrift sign j z hz hv1 l
      have hray := hdrift sign j0 (z.re : ℂ) hroot hrealIm l
      have hzero : ‖B xr l - (T.path.referenceBackground z.re l : ℂ)‖ = 0 := by
        have hle : ‖B xr l - (T.path.referenceBackground z.re l : ℂ)‖ ≤ M * |(z.re : ℂ).im| := by
          simpa [B, xr, FlagChartExtension.restrict] using hray
        have hnn : 0 ≤ ‖B xr l - (T.path.referenceBackground z.re l : ℂ)‖ := norm_nonneg _
        have hmul : M * |(z.re : ℂ).im| = 0 := by simp
        rw [hmul] at hle
        exact le_antisymm hle hnn
      have hsplit : B x l - B xr l =
          (B x l - (T.path.referenceBackground z.re l : ℂ)) -
            (B xr l - (T.path.referenceBackground z.re l : ℂ)) := by
        ring
      have hray0 : B xr l - (T.path.referenceBackground z.re l : ℂ) = 0 :=
        norm_eq_zero.mp hzero
      calc
        ‖B x l - B xr l‖ = ‖B x l - (T.path.referenceBackground z.re l : ℂ)‖ := by
          rw [hsplit, hray0, sub_zero]
        _ ≤ M * |z.im| := by
          simpa [B, x, FlagChartExtension.restrict] using hcomp
    set w : ℂ := B x (g.leadingNode 0) - B x (g.leadingNode 1) - B x g.ratioNode
    set wr : ℂ := B xr (g.leadingNode 0) - B xr (g.leadingNode 1) - B xr g.ratioNode
    have hΔ : ‖w - wr‖ ≤ 3 * M * |z.im| := by
      have h0 := hnear (g.leadingNode 0)
      have h1 := hnear (g.leadingNode 1)
      have hk := hnear g.ratioNode
      have hsplit : w - wr =
          (B x (g.leadingNode 0) - B xr (g.leadingNode 0)) -
            (B x (g.leadingNode 1) - B xr (g.leadingNode 1)) -
            (B x g.ratioNode - B xr g.ratioNode) := by
        dsimp [w, wr]
        ring
      calc
        ‖w - wr‖ ≤ ‖B x (g.leadingNode 0) - B xr (g.leadingNode 0)‖ +
            ‖B x (g.leadingNode 1) - B xr (g.leadingNode 1)‖ +
            ‖B x g.ratioNode - B xr g.ratioNode‖ := by
          rw [hsplit]
          have hsub : ‖(B x (g.leadingNode 0) - B xr (g.leadingNode 0)) -
                (B x (g.leadingNode 1) - B xr (g.leadingNode 1)) -
                (B x g.ratioNode - B xr g.ratioNode)‖ ≤
              ‖(B x (g.leadingNode 0) - B xr (g.leadingNode 0)) -
                (B x (g.leadingNode 1) - B xr (g.leadingNode 1))‖ +
              ‖B x g.ratioNode - B xr g.ratioNode‖ := norm_sub_le _ _
          have hsub' : ‖(B x (g.leadingNode 0) - B xr (g.leadingNode 0)) -
                (B x (g.leadingNode 1) - B xr (g.leadingNode 1))‖ ≤
              ‖B x (g.leadingNode 0) - B xr (g.leadingNode 0)‖ +
              ‖B x (g.leadingNode 1) - B xr (g.leadingNode 1)‖ := norm_sub_le _ _
          linarith
        _ ≤ M * |z.im| + M * |z.im| + M * |z.im| := by linarith
        _ = 3 * M * |z.im| := by ring
    have hΔ1 : ‖w - wr‖ ≤ 1 := by
      have hthree : 3 * M * |z.im| ≤ 1 := by
        have hmul : 3 * M * |z.im| ≤ 3 * M * (1 / (3 * (M + 1))) :=
          mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ 3 * M)
        have hident : 3 * M * (1 / (3 * (M + 1))) = M / (M + 1) := by
          field_simp
        have hfrac : M / (M + 1) ≤ 1 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        exact hmul.trans (hident ▸ hfrac)
      exact hΔ.trans hthree
    have hre : wr.re ≤ 3 * κ.backgroundBound := by
      have h0 : (B xr (g.leadingNode 0)).re ≤ κ.backgroundBound :=
        (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hBr _))
      have h1 : -κ.backgroundBound ≤ (B xr (g.leadingNode 1)).re := by
        have habs := (Complex.abs_re_le_norm (B xr (g.leadingNode 1))).trans (hBr _)
        exact (abs_le.mp habs).1
      have hk : -κ.backgroundBound ≤ (B xr g.ratioNode).re := by
        have habs := (Complex.abs_re_le_norm (B xr g.ratioNode)).trans (hBr _)
        exact (abs_le.mp habs).1
      dsimp [wr]
      linarith
    have hexp : ‖Complex.exp w - Complex.exp wr‖ ≤
        Real.exp (3 * κ.backgroundBound) * (2 * ‖w - wr‖) := by
      have hfactor : Complex.exp w - Complex.exp wr =
          Complex.exp wr * (Complex.exp (w - wr) - 1) := by
        have hadd : wr + (w - wr) = w := by ring
        calc
          Complex.exp w - Complex.exp wr =
              Complex.exp (wr + (w - wr)) - Complex.exp wr := by rw [hadd]
          _ = Complex.exp wr * Complex.exp (w - wr) - Complex.exp wr := by
            rw [Complex.exp_add]
          _ = Complex.exp wr * (Complex.exp (w - wr) - 1) := by ring
      rw [hfactor, norm_mul, Complex.norm_exp]
      have hsub := Complex.norm_exp_sub_one_le hΔ1
      have hmul : Real.exp wr.re * ‖Complex.exp (w - wr) - 1‖ ≤
          Real.exp wr.re * (2 * ‖w - wr‖) :=
        mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
      have hexpRe : Real.exp wr.re ≤ Real.exp (3 * κ.backgroundBound) :=
        Real.exp_le_exp.mpr hre
      calc
        Real.exp wr.re * ‖Complex.exp (w - wr) - 1‖ ≤
            Real.exp wr.re * (2 * ‖w - wr‖) := hmul
        _ ≤ Real.exp (3 * κ.backgroundBound) * (2 * ‖w - wr‖) :=
          mul_le_mul_of_nonneg_right hexpRe (mul_nonneg (by norm_num) (norm_nonneg _))
    have hunitZ : unit = (p : ℂ) * Complex.exp w := by
      have hother : otherMixedClock (0 : Fin 2) = 1 := by simp [otherMixedClock]
      rw [show unit = g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input z)) by
        simp [unit, fastPoleRatio]]
      rw [ordinaryPart_input, MixedUnbalancedGeometry.ratioUnit, hother]
    have hunitR : (fastPoleRatio g (fastExtension D)).unit
        (complexOrdinaryPart (T.input (z.re : ℂ))) = (p : ℂ) * Complex.exp wr := by
      have hother : otherMixedClock (0 : Fin 2) = 1 := by simp [otherMixedClock]
      rw [show (fastPoleRatio g (fastExtension D)).unit
          (complexOrdinaryPart (T.input (z.re : ℂ))) =
          g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input (z.re : ℂ))) by
        simp [fastPoleRatio]]
      rw [ordinaryPart_input, MixedUnbalancedGeometry.ratioUnit, hother]
    have hdiff : ‖unit - (fastPoleRatio g (fastExtension D)).unit
        (complexOrdinaryPart (T.input (z.re : ℂ)))‖ ≤
        p * Real.exp (3 * κ.backgroundBound) * (6 * M * |z.im|) := by
      rw [hunitZ, hunitR]
      have hnorm : ‖(p : ℂ) * Complex.exp w - (p : ℂ) * Complex.exp wr‖ =
          p * ‖Complex.exp w - Complex.exp wr‖ := by
        have hfactor : (p : ℂ) * Complex.exp w - (p : ℂ) * Complex.exp wr =
            (p : ℂ) * (Complex.exp w - Complex.exp wr) := by ring
        rw [hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
      rw [hnorm]
      have hmul := mul_le_mul_of_nonneg_left hexp hp.le
      have hΔmul : p * (Real.exp (3 * κ.backgroundBound) * (2 * ‖w - wr‖)) ≤
          p * Real.exp (3 * κ.backgroundBound) * (6 * M * |z.im|) := by
        have hsix : 2 * ‖w - wr‖ ≤ 6 * M * |z.im| := by
          have htwo : 2 * ‖w - wr‖ ≤ 2 * (3 * M * |z.im|) :=
            mul_le_mul_of_nonneg_left hΔ (by norm_num)
          have hident : 2 * (3 * M * |z.im|) = 6 * M * |z.im| := by ring
          exact htwo.trans_eq hident
        calc
          p * (Real.exp (3 * κ.backgroundBound) * (2 * ‖w - wr‖)) =
              p * Real.exp (3 * κ.backgroundBound) * (2 * ‖w - wr‖) := by ring
          _ ≤ p * Real.exp (3 * κ.backgroundBound) * (6 * M * |z.im|) :=
            mul_le_mul_of_nonneg_left hsix (mul_nonneg hp.le (Real.exp_pos _).le)
      exact hmul.trans hΔmul
    have hbudget : d * ‖Z‖ * (p * Real.exp (3 * κ.backgroundBound) * (6 * M * |z.im|)) ≤ eta := by
      have hlin : d * ‖Z‖ * (p * Real.exp (3 * κ.backgroundBound) * (6 * M * |z.im|)) =
          (p * Real.exp (3 * κ.backgroundBound) * 6 * M) * (d * ‖Z‖ * |z.im|) := by ring
      rw [hlin]
      have hcoeff : (0 : ℝ) ≤ p * Real.exp (3 * κ.backgroundBound) * 6 * M := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left hcolumn hcoeff
      have hdiv : (p * Real.exp (3 * κ.backgroundBound) * 6 * M) *
          ((Real.pi * 9 / (7 * c₀)) / T.path.rate g.ratioNode z.re) =
          C / T.path.rate g.ratioNode z.re := by
        dsimp [C]
        field_simp
      have hCrate : C / T.path.rate g.ratioNode z.re ≤ eta := by
        have hge : C / eta ≤ T.path.rate g.ratioNode z.re := by
          have hident : floorK / M = C / eta := by
            dsimp [floorK]
            field_simp
          exact hident ▸ hratek
        have hmul' : C ≤ T.path.rate g.ratioNode z.re * eta := (div_le_iff₀ heta).mp hge
        rwa [div_le_iff₀ hratePos, mul_comm]
      exact hmul.trans (hdiv ▸ hCrate)
    have hscaleNonneg : (0 : ℝ) ≤ d * ‖Z‖ := mul_nonneg hd.le (norm_nonneg Z)
    exact (mul_le_mul_of_nonneg_left hdiff hscaleNonneg).trans hbudget
  · refine ⟨⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    · intro T hT sign z hz hready hrooms
      have hc : T.geometry.constant ≤ M := hT.testControls.1
      have hp : 0 < T.geometry.constant := T.geometry.constant_positive
      linarith

/-- `exp(L) * exp(-c · exp(L) / (1 + L) ^ N)` is eventually smaller than any positive target. -/
private theorem exp_mul_exp_div_pow_eventually_le (c : ℝ) (hc : 0 < c) (N : ℕ) (eta : ℝ)
    (heta : 0 < eta) :
    ∀ᶠ L : ℝ in atTop, Real.exp L * Real.exp (-c * Real.exp L / (1 + L) ^ N) ≤ eta := by
  have hpoly : Tendsto (fun L : ℝ => (1 + L) ^ (N + 1) * Real.exp (-(1 + L))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 1)).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
  have hden : Tendsto (fun L : ℝ => (1 + L) ^ (N + 1) * Real.exp (-L)) atTop (nhds 0) := by
    have hident : (fun L : ℝ => (1 + L) ^ (N + 1) * Real.exp (-L)) =
        fun L => Real.exp 1 * ((1 + L) ^ (N + 1) * Real.exp (-(1 + L))) := by
      funext L
      rw [show Real.exp (-L) = Real.exp 1 * Real.exp (-(1 + L)) by
        rw [← Real.exp_add]; ring_nf]
      ring
    rw [hident]
    have hmul := hpoly.const_mul (Real.exp 1)
    simpa [mul_zero] using hmul
  have hq : Tendsto (fun L : ℝ => L * (1 + L) ^ N * Real.exp (-L)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hden ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
      positivity
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
      have hle : L * (1 + L) ^ N ≤ (1 + L) ^ (N + 1) := by
        calc
          L * (1 + L) ^ N ≤ (1 + L) * (1 + L) ^ N := by
            gcongr
            linarith
          _ = (1 + L) ^ (N + 1) := by rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  have hR : Tendsto (fun L : ℝ => Real.exp L / (1 + L) ^ N) atTop atTop := by
    have hlow : Tendsto (fun L : ℝ => ((2 : ℝ) ^ N)⁻¹ * (Real.exp L / L ^ N)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (Real.tendsto_exp_div_pow_atTop N)
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    have hden' : (1 + L) ^ N ≤ ((2 : ℝ) * L) ^ N := by
      gcongr
      linarith
    rw [mul_pow] at hden'
    have hposE : 0 < Real.exp L := Real.exp_pos L
    have hdiv : Real.exp L / (((2 : ℝ) ^ N) * L ^ N) ≤ Real.exp L / (1 + L) ^ N :=
      div_le_div_of_nonneg_left hposE.le (by positivity) hden'
    have hident : ((2 : ℝ) ^ N)⁻¹ * (Real.exp L / L ^ N) =
        Real.exp L / (((2 : ℝ) ^ N) * L ^ N) := by
      field_simp
    exact hident ▸ hdiv
  have hqClose := (Metric.tendsto_nhds.mp hq) (c / 2) (by positivity)
  have hRbig := tendsto_atTop.mp hR ((2 / c) * (1 + |Real.log eta|))
  filter_upwards [hqClose, hRbig, eventually_ge_atTop (1 : ℝ)] with L hqL hRL hL1
  set R : ℝ := Real.exp L / (1 + L) ^ N
  set q : ℝ := L * (1 + L) ^ N * Real.exp (-L)
  have hqAbs : |q| < c / 2 := by simpa [q, Real.dist_eq] using hqL
  have hRpos : 0 < R := by
    dsimp [R]
    positivity
  have hquot : q = L / R := by
    dsimp [q, R]
    field_simp
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsub : c / 2 ≤ c - q := by
    have hqUpper : q < c / 2 := (abs_lt.mp hqAbs).2
    linarith
  have hhalf : (2 / c) * (1 + |Real.log eta|) * (c / 2) = 1 + |Real.log eta| := by
    field_simp
  have hprod : 1 + |Real.log eta| ≤ R * (c / 2) := by
    have hmul := mul_le_mul_of_nonneg_right hRL (by positivity : (0 : ℝ) ≤ c / 2)
    rwa [hhalf] at hmul
  have hgap : -Real.log eta ≤ c * R - L := by
    have hmul := mul_le_mul_of_nonneg_left hsub hRpos.le
    have hlogAbs : -Real.log eta ≤ 1 + |Real.log eta| := by
      linarith [neg_le_abs (Real.log eta)]
    calc
      -Real.log eta ≤ 1 + |Real.log eta| := hlogAbs
      _ ≤ R * (c / 2) := hprod
      _ ≤ R * (c - q) := hmul
      _ = c * R - L := by
        rw [hquot]
        field_simp [hRpos.ne']
  have hExp : Real.exp L * Real.exp (-c * R) = Real.exp (L - c * R) := by
    rw [← Real.exp_add]
    ring_nf
  have hle : L - c * R ≤ Real.log eta := by linarith
  have hfin : Real.exp (L - c * R) ≤ eta := by
    have h := Real.exp_le_exp.mpr hle
    rwa [Real.exp_log heta] at h
  have harg : -c * Real.exp L / (1 + L) ^ N = -c * R := by
    dsimp [R]
    ring
  rw [harg, hExp]
  exact hfin

/-- Half the leading real part of a primary combination makes the shift monomial exponentially small. -/
private theorem late_shift_norm {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hbg : ∀ l, (T.geometry.determination sign j).background z l =
      E.background (T.ordinary.value z) l)
    (ν : Space m) (i : Fin m)
    (hdom : ν i / 2 * ((T.geometry.determination sign j).scale i z).re ≤
      (∑ l, (ν l : ℂ) * (T.geometry.determination sign j).scale l z).re) :
    ‖flagShiftFrom E 0 ν (T.input z)‖ ≤
      Real.exp (-(ν i / 2) * (flagScales E (T.input z) i).re) := by
  rw [shiftFrom_zero, Complex.norm_exp, Complex.neg_re]
  refine Real.exp_le_exp.mpr ?_
  have hsum : (∑ l, (ν l : ℂ) * flagScales E (T.input z) l).re =
      (∑ l, (ν l : ℂ) * (T.geometry.determination sign j).scale l z).re := by
    apply congrArg Complex.re
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [flagScales_input_eq_scale E T hz hbg l]
  have hscale : (flagScales E (T.input z) i).re =
      ((T.geometry.determination sign j).scale i z).re := by
    rw [flagScales_input_eq_scale E T hz hbg i]
  rw [hsum, hscale]
  linarith

/-- Beyond a logarithm threshold, a late shift times the leading reference scale is smaller than any
positive target. -/
private theorem late_shift_scale_small (ν : Space m) (i : Fin m) (hpos : 0 < ν i)
    (hlow : ∀ l, l < i → ν l = 0) (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (eta : ℝ)
    (heta : 0 < eta) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {W : PacketRequest m n k b} (E : FlagChartExtension D) (T : PacketTest F n b W),
        ChartTestRooms E T →
        2 + 4 * ∑ l, |if l = i then 0 else ν l / ν i| ≤ T.geometry.sideWeight →
        T.geometry.constant ≤ M → T.geometry.bufferPower ≤ pw →
        T.geometry.polylogPower ≤ pw →
        (∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ εm.value u) →
        ∀ (sign : Bool) (j : Fin m) (z : ℂ), j ≤ i →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          ‖flagShiftFrom E 0 ν (T.input z)‖ * Real.exp (T.path.referenceLog i z.re) ≤ eta := by
  obtain ⟨Hdom, hHdom, hdom⟩ := chart_primary_dominance_of_start (C := D) ν i hpos hlow M pw εm
  have hdecay := exp_mul_exp_div_pow_eventually_le (ν i / 2) (by positivity) pw eta heta
  rw [eventually_atTop] at hdecay
  obtain ⟨Y, hY⟩ := hdecay
  let floor : ℝ := max Y 1
  let Hfloor : RateThreshold m := ⟨[(RateExpression.logarithm i, floor)]⟩
  have hHfloor : ∀ e ∈ Hfloor.comparisons, ChartComparison e := by
    intro e he
    have he' : e = (RateExpression.logarithm i, floor) := by simpa [Hfloor] using he
    left
    exact ⟨i, congrArg Prod.fst he'⟩
  refine ⟨thresholdJoin Hdom Hfloor, thresholdJoin_comparisons hHdom hHfloor, ?_⟩
  intro W E T hrooms hside hconst hbuf hpoly herr sign j z hji hz hready
  have hsplit := ready_thresholdJoin.mp hready
  have hdomIneq := hdom E T hrooms hside hconst hbuf hpoly herr sign j z hji hz hsplit.1
  have hbg := hrooms.1 sign j z hz
  have hnorm := late_shift_norm E T hz hbg ν i hdomIneq
  have hL : floor ≤ T.path.referenceLog i z.re := by
    have h := hsplit.2 (RateExpression.logarithm i, floor) (by simp [Hfloor])
    change floor ≤ T.path.referenceLog i z.re at h
    exact h
  have hYle : Y ≤ T.path.referenceLog i z.re := le_trans (le_max_left _ _) hL
  have hge1 : 1 ≤ T.path.referenceLog i z.re := le_trans (le_max_right _ _) hL
  set L : ℝ := T.path.referenceLog i z.re
  have hscale : (flagScales E (T.input z) i).re =
      ((T.geometry.determination sign j).scale i z).re := by
    rw [flagScales_input_eq_scale E T hz hbg i]
  have hpow : (1 + L) ^ T.geometry.bufferPower ≤ (1 + L) ^ pw :=
    pow_le_pow_right₀ (by dsimp [L]; linarith) hbuf
  have hlower : Real.exp L / (1 + L) ^ pw ≤ (flagScales E (T.input z) i).re := by
    have hdiv : Real.exp L / (1 + L) ^ pw ≤
        Real.exp L / (1 + L) ^ T.geometry.bufferPower :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hpow
    have hret : Real.exp L / (1 + L) ^ T.geometry.bufferPower ≤
        ((T.geometry.determination sign j).scale i z).re := by
      simpa [FreePath.scale, L] using T.geometry.retained_buffer sign j i z hji hz
    exact hdiv.trans (hscale.symm ▸ hret)
  have hExpLe : Real.exp (-(ν i / 2) * (flagScales E (T.input z) i).re) ≤
      Real.exp (-(ν i / 2) * (Real.exp L / (1 + L) ^ pw)) := by
    refine Real.exp_le_exp.mpr ?_
    have hcpos : (0 : ℝ) ≤ ν i / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlower hcpos
    linarith
  have hshift := hnorm.trans hExpLe
  have hnonneg : (0 : ℝ) ≤ Real.exp L := (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_right hshift hnonneg
  have hord : Real.exp (-(ν i / 2) * (Real.exp L / (1 + L) ^ pw)) * Real.exp L =
      Real.exp L * Real.exp (-(ν i / 2) * Real.exp L / (1 + L) ^ pw) := by
    rw [mul_comm]
    refine congrArg (fun t => Real.exp L * Real.exp t) ?_
    exact (mul_div_assoc (-(ν i / 2)) (Real.exp L) ((1 + L) ^ pw)).symm
  exact (hmul.trans_eq hord).trans (hY L hYle)

/-- An analytic ordinary factor is Lipschitz on the doubled chart ball, so on a controlled test it moves at most
linearly in the height between a room point and the real point of the same column. -/
private theorem ordinary_factor_close {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G)
    (f : ComplexSpace n → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius))) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ {W : PacketRequest m n k b} (T : PacketTest F n b W) (M : ℝ) (pw : ℕ)
        (εm : VanishingModulus),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ∀ (sign : Bool) (j : Fin m) (z : ℂ), 0 < j.val →
            z ∈ (T.geometry.room sign j).domain → |z.im| ≤ 1 →
              ‖f (T.ordinary.value z) - f (T.ordinary.value (z.re : ℂ))‖ ≤ L * M * |z.im| := by
  obtain ⟨L, hL0, hL⟩ := RatioCorrections.lipschitz_on_closedBall κ.radius_pos hf
  refine ⟨L, hL0, ?_⟩
  intro W T M pw εm hT sign j z hj hz hv
  have ⟨hbox, _, _, _, _, _, _, _, _, _, _, _, hord⟩ := hT
  have hreal : (z.re : ℂ) ∈ (T.geometry.room sign (rootIndex j hj)).domain := by
    have hstart : (T.geometry.room sign j).start < z.re := hz.1
    have hrootStart : (T.geometry.room sign (rootIndex j hj)).start < z.re := by
      rw [T.geometry.common_start sign j] at hstart
      rwa [T.geometry.common_start sign (rootIndex j hj)]
    exact T.geometry.root_ray (rootIndex j hj) rfl sign z.re hrootStart
  have hboxz : T.ordinary.value z ∈ κ.box := hbox sign j z hz
  have hboxr : T.ordinary.value (z.re : ℂ) ∈ κ.box :=
    hbox sign (rootIndex j hj) (z.re : ℂ) hreal
  have hball : κ.box ⊆ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) := by
    intro w hw
    have hdist : dist w (fun j => (b j : ℂ)) < κ.radius / 2 := Metric.mem_ball.mp (κ.box_inner hw)
    exact Metric.mem_closedBall.mpr (hdist.le.trans (by nlinarith [κ.radius_pos]))
  set ref : ComplexSpace n := fun i => (T.ordinary.real_reference z.re i : ℂ)
  have hordz : ‖T.ordinary.value z - ref‖ ≤ M * |z.im| := hord sign j z hz hv
  have hordr : ‖T.ordinary.value (z.re : ℂ) - ref‖ ≤ M * |(z.re : ℂ).im| :=
    hord sign (rootIndex j hj) (z.re : ℂ) hreal (by simp)
  have hordr0 : T.ordinary.value (z.re : ℂ) = ref := by
    have hzero : ‖T.ordinary.value (z.re : ℂ) - ref‖ ≤ 0 := by simpa using hordr
    exact eq_of_sub_eq_zero (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))
  have hdist : ‖T.ordinary.value z - T.ordinary.value (z.re : ℂ)‖ ≤ M * |z.im| := by
    rw [hordr0]
    exact hordz
  have hlip := hL (T.ordinary.value z) (hball hboxz) (T.ordinary.value (z.re : ℂ)) (hball hboxr)
  exact (hlip.trans (mul_le_mul_of_nonneg_left hdist hL0)).trans_eq (mul_assoc L M |z.im|).symm

/-- On the real ray a node scale is positive real and equals the modulus of the glued exponential. -/
private theorem real_ray_scale {W : PacketRequest m n k b} (E : FlagChartExtension D)
    (T : PacketTest F n b W) (hrooms : ChartTestRooms E T) {sign : Bool} {j l : Fin m}
    (hj : 0 < j.val) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    (gluedLog T sign l (z.re : ℂ)).im = 0 ∧
      flagScales E (T.input (z.re : ℂ)) l =
        (‖Complex.exp (gluedLog T sign l (z.re : ℂ))‖ : ℂ) ∧
      0 < (flagScales E (T.input (z.re : ℂ)) l).re ∧
      (flagScales E (T.input (z.re : ℂ)) l).im = 0 := by
  classical
  set zr : ℂ := (z.re : ℂ)
  let j0 : Fin m := rootIndex j hj
  have hstart : (T.geometry.room sign j0).start < z.re := by
    rw [T.geometry.common_start sign j0, ← T.geometry.common_start sign j]
    exact hz.1
  have hroot : zr ∈ (T.geometry.room sign j0).domain :=
    T.geometry.root_ray j0 rfl sign z.re hstart
  have h0le : j0 ≤ l := by
    rw [Fin.le_def]
    exact Nat.zero_le _
  have him0 : ((T.geometry.determination sign j0).logarithm l zr).im = 0 := by
    have him := T.geometry.angular_imaginary sign j0 l zr h0le hroot
    have habs : |((T.geometry.determination sign j0).logarithm l zr).im| ≤ 0 := by
      simpa [zr] using him
    exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
  have hglue : gluedLog T sign l zr = (T.geometry.determination sign j0).logarithm l zr :=
    gluedLog_eq E T hrooms hroot l
  have him : (gluedLog T sign l zr).im = 0 := by
    rw [hglue]
    exact him0
  have hrealLog : gluedLog T sign l zr = ((gluedLog T sign l zr).re : ℂ) := by
    refine Complex.ext ?_ ?_
    · simp
    · simp [him]
  have hbg : ∀ r, (T.geometry.determination sign j0).background zr r =
      E.background (T.ordinary.value zr) r := fun r => hrooms.1 sign j0 zr hroot r
  have hscale : flagScales E (T.input zr) l =
      (T.geometry.determination sign j0).scale l zr :=
    flagScales_input_eq_scale E T hroot hbg l
  have hlog : (T.geometry.determination sign j0).scale l zr = Complex.exp (gluedLog T sign l zr) := by
    rw [BandDetermination.scale, hglue]
  refine ⟨him, ?_, ?_, ?_⟩
  · rw [hscale, hlog, hrealLog, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  · rw [hscale, hlog, hrealLog, Complex.exp_ofReal_re]
    exact Real.exp_pos _
  · rw [hscale, hlog, hrealLog, Complex.exp_ofReal_im]

/-- At a room point the retained ratio, extracted at a band no later than the ratio node, is the
ratio-node scale times the unit and the correction quotient. -/
private theorem pole_value_at_index {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) {W : PacketRequest m n k b}
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (band : ℕ) (hband : band ≤ g.ratioNode.val)
    (hbg : ∀ l, (T.geometry.determination sign j).background z l =
      (fastExtension D).background (T.ordinary.value z) l)
    (hreg : (fastPoleRatio g (fastExtension D)).Regular
      ((smallBasePres g (fastChartData A) ν hν).pointAt band (T.input z))) :
    (fastPoleRatio g (fastExtension D)).value
        ((smallBasePres g (fastChartData A) ν hν).pointAt band (T.input z)) =
      flagScales (fastExtension D) (T.input z) g.ratioNode *
        ((fastPoleRatio g (fastExtension D)).unit (complexOrdinaryPart (T.input z)) *
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t
              (complexOrdinaryPart (T.input z)) *
              ((smallBasePres g (fastChartData A) ν hν).pointAt band (T.input z)).1 t) /
          (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t
              (complexOrdinaryPart (T.input z)) *
              ((smallBasePres g (fastChartData A) ν hν).pointAt band (T.input z)).1 t)) := by
  classical
  let P := smallBasePres g (fastChartData A) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let Z := flagScales (fastExtension D) (T.input z) g.ratioNode
  let y := P.pointAt band (T.input z)
  have hnot : ¬ P.Early band Q.inverseSlot := inverse_not_early g ν hν hband
  have hslot : y.1 Q.inverseSlot = P.argument Q.inverseSlot (T.input z) := by
    simp [y, FlagPresentation.pointAt, hnot]
  have hmul : P.argument Q.inverseSlot (T.input z) * Z = 1 :=
    inverse_argument_mul_scale g ν hν T hz hbg
  have hZ : Z ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    norm_num at hmul
  have harg : P.argument Q.inverseSlot (T.input z) = Z⁻¹ := by
    calc
      P.argument Q.inverseSlot (T.input z) =
          P.argument Q.inverseSlot (T.input z) * (Z * Z⁻¹) := by
            rw [mul_inv_cancel₀ hZ, mul_one]
      _ = (P.argument Q.inverseSlot (T.input z) * Z) * Z⁻¹ := by rw [← mul_assoc]
      _ = Z⁻¹ := by rw [hmul]; simp
  have hden : 1 + ∑ t, Q.denominator t y.2 * y.1 t ≠ 0 := hreg.2
  change Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (y.1 Q.inverseSlot * (1 + ∑ t, Q.denominator t y.2 * y.1 t)) =
    Z * (Q.unit y.2 * (1 + ∑ t, Q.numerator t y.2 * y.1 t) /
      (1 + ∑ t, Q.denominator t y.2 * y.1 t))
  rw [hslot, harg]
  field_simp [hZ, hden]

/-- On the real ray every correction sum, extracted at the original band, is real and at most one eighth. -/
private theorem real_correction_small {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G)
    (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (hj : 0 < j.val) (_hjk : j ≤ g.ratioNode)
    (W : PacketRequest m n k b)
    (hW : 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (T : PacketTest F n b W),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
              ∀ c : Fin 2,
                ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
                    ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
                      (T.input (z.re : ℂ))).1 t‖ ≤ (1 : ℝ) / 8 ∧
                  (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
                    ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
                      (T.input (z.re : ℂ))).1 t).im = 0 := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) 1 (by norm_num)
  let B : ℝ := 1 + ∑ t : Fin P.count,
    (‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ +
      ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖)
  have hB : 0 < B := by dsimp [B]; positivity
  set δ : ℝ := ((1 : ℝ) / 8) / B
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hBδ : B * δ = (1 : ℝ) / 8 := by
    dsimp [δ]
    field_simp
  have hreal : ∀ t x, x ∈ Metric.ball b (fastExtension D).radius →
      (P.factor t (complexify x)).im = 0 := by
    intro t x hx
    change (fastSlotFactor g (fastChartData A) (fastOmega S : ℝ) 1
      ((fastSlotEquiv g).symm t).1 (complexify x)).im = 0
    exact RatioCorrections.slot_factor_real g (fastChartData A) (fastOmega S) 1 _ x hx
  have hside (t : Fin P.count) (ht : flagFirstIndex (P.exponent t) < m) :
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), ht⟩ then 0
        else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), ht⟩| ≤
        W.minimumSideWeight := by
    have hh := RatioCorrections.slot_weight_bound g ((fastSlotEquiv g).symm t)
      ⟨flagFirstIndex (P.exponent t), ht⟩
    have hh' : 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), ht⟩ then 0
        else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), ht⟩| ≤
        fastExtraWeight g := hh
    linarith [smallSlopeWeight_nonneg g, hW]
  obtain ⟨H, hH, hsmall⟩ := RatioCorrections.presentation_small P κ.radius κ.radius_pos
    κ.ball_inside hreal g.ratioNode W hside M pw εm δ hδ
  refine ⟨H, hH, ?_⟩
  intro T hT sign z hz hready hrooms c
  have hT' := hT.mono (box_subset_restrict_domain g G κ)
  set zr : ℂ := (z.re : ℂ)
  let j0 : Fin m := rootIndex j hj
  have hstart : (T.geometry.room sign j0).start < z.re := by
    rw [T.geometry.common_start sign j0, ← T.geometry.common_start sign j]
    exact hz.1
  have hroot : zr ∈ (T.geometry.room sign j0).domain :=
    T.geometry.root_ray j0 rfl sign z.re hstart
  have hrootLe : j0 ≤ g.ratioNode := by
    rw [Fin.le_def]
    exact Nat.zero_le _
  have harg (t : Fin P.count) : ‖P.argument t (T.input zr)‖ ≤ δ ∧
      (P.argument t (T.input zr)).im = 0 := by
    have hnot : ¬ P.Early j0.val t := by
      intro hE
      simp [FlagPresentation.Early, j0] at hE
      exact Nat.not_lt_zero _ hE
    have hpair := hsmall T hT' hrooms sign j0 zr hrootLe hroot hready t hnot
    refine ⟨hpair.1, ?_⟩
    have himle : |(P.argument t (T.input zr)).im| ≤ 0 := by
      simpa [zr, mul_zero] using hpair.2
    exact abs_eq_zero.mp (le_antisymm himle (abs_nonneg _))
  have hcoord (t : Fin P.count) : ‖(P.pointAt j.val (T.input zr)).1 t‖ ≤ δ ∧
      ((P.pointAt j.val (T.input zr)).1 t).im = 0 := by
    by_cases he : P.Early j.val t
    · have h0 : (P.pointAt j.val (T.input zr)).1 t = 0 := by
        simp [FlagPresentation.pointAt, he]
      rw [h0]
      exact ⟨by simpa using hδ.le, by simp⟩
    · have h1 : (P.pointAt j.val (T.input zr)).1 t = P.argument t (T.input zr) := by
        simp [FlagPresentation.pointAt, he]
      rw [h1]
      exact harg t
  have hcoefreal (t : Fin P.count) : (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1).im = 0 := by
    cases ((fastSlotEquiv g).symm t).1 <;>
      simp [fastThetaCoeff, apply_ite]
  have hsumEq : ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input zr)).1 t =
      ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        (P.pointAt j.val (T.input zr)).1 t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    exact RatioCorrections.small_correction_coord_eq g (fastChartData A) ν hν c j.val
      (T.input zr) t
  have hcoeff : (∑ t : Fin P.count, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) ≤ B := by
    have hterm (t : Fin P.count) : ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ ≤
        ‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ +
          ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖ := by
      fin_cases c
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    have hs := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hterm t)
    dsimp [B]
    linarith
  rw [hsumEq]
  refine ⟨?_, ?_⟩
  · calc
      ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          (P.pointAt j.val (T.input zr)).1 t‖ ≤
          ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
            (P.pointAt j.val (T.input zr)).1 t‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * δ := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hcoord t).1 (norm_nonneg _)
      _ = (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) * δ := by
        rw [Finset.sum_mul]
      _ ≤ B * δ := mul_le_mul_of_nonneg_right hcoeff hδ.le
      _ = (1 : ℝ) / 8 := hBδ
  · rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [Complex.mul_im, hcoefreal t, (hcoord t).2]

/-- On the real ray the retained ratio is the positive real product of the ratio-node scale and a factor comparable to the unit. -/
private theorem real_endpoint_factor {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G)
    (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (hj : 0 < j.val) (hjk : j ≤ g.ratioNode)
    (W : PacketRequest m n k b)
    (hW : 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (T : PacketTest F n b W),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
            ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
              let P := smallBasePres g (fastChartData A) ν hν
              let Q := fastPoleRatio g (fastExtension D)
              let zr := (z.re : ℂ)
              let Zr := flagScales (fastExtension D) (T.input zr) g.ratioNode
              let unit := Q.unit (complexOrdinaryPart (T.input zr))
              let θn := ∑ t, Q.numerator t (complexOrdinaryPart (T.input zr)) *
                (P.pointAt j.val (T.input zr)).1 t
              let θd := ∑ t, Q.denominator t (complexOrdinaryPart (T.input zr)) *
                (P.pointAt j.val (T.input zr)).1 t
              let Ur := unit * ((1 + θn) / (1 + θd))
              Q.value (P.pointAt j.val (T.input zr)) = Zr * Ur ∧
                Zr = (‖Complex.exp (gluedLog T sign g.ratioNode zr)‖ : ℂ) ∧
                0 < Zr.re ∧ Zr.im = 0 ∧
                ‖θn‖ ≤ (1 : ℝ) / 8 ∧ θn.im = 0 ∧
                ‖θd‖ ≤ (1 : ℝ) / 8 ∧ θd.im = 0 ∧
                0 < unit.re ∧ unit.im = 0 ∧
                c₀ ≤ ‖unit‖ ∧ ‖unit‖ ≤ c₀⁻¹ ∧
                0 < Ur.re ∧ Ur.im = 0 ∧
                c₀ * ((7 : ℝ) / 9) ≤ ‖Ur‖ ∧ ‖Ur‖ ≤ c₀⁻¹ * ((9 : ℝ) / 7) := by
  classical
  obtain ⟨c₀, hc₀, hunit⟩ := smallRatioUnit_shape g G κ (rootIndex j hj)
    (by rw [Fin.le_def]; exact Nat.zero_le _)
  obtain ⟨Hu, hHu, hu⟩ := hunit W M pw εm 1 (by norm_num)
  obtain ⟨Hc, hHc, hc⟩ := real_correction_small g G κ ν hν j hj hjk W hW M pw εm
  refine ⟨c₀, hc₀, thresholdJoin Hu Hc, thresholdJoin_comparisons hHu hHc, ?_⟩
  intro T hT sign z hz hready hrooms
  have hsplit := ready_thresholdJoin.mp hready
  have hT' := hT.mono (box_subset_restrict_domain g G κ)
  set zr : ℂ := (z.re : ℂ)
  let j0 : Fin m := rootIndex j hj
  have hstart : (T.geometry.room sign j0).start < z.re := by
    rw [T.geometry.common_start sign j0, ← T.geometry.common_start sign j]
    exact hz.1
  have hroot : zr ∈ (T.geometry.room sign j0).domain :=
    T.geometry.root_ray j0 rfl sign z.re hstart
  obtain ⟨hlow0, hup0, harg0⟩ := hu T hT' sign zr hroot hsplit.1
  have hpair := hc T hT sign z hz hsplit.2 hrooms
  set P := smallBasePres g (fastChartData A) ν hν
  set Q := fastPoleRatio g (fastExtension D)
  set unit : ℂ := Q.unit (complexOrdinaryPart (T.input zr))
  set θn : ℂ := ∑ t, Q.numerator t (complexOrdinaryPart (T.input zr)) *
    (P.pointAt j.val (T.input zr)).1 t
  set θd : ℂ := ∑ t, Q.denominator t (complexOrdinaryPart (T.input zr)) *
    (P.pointAt j.val (T.input zr)).1 t
  set φ : ℂ := (1 + θn) / (1 + θd)
  set Ur : ℂ := unit * φ
  set Zr : ℂ := flagScales (fastExtension D) (T.input zr) g.ratioNode
  have hunitEq : unit = g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input zr)) := by
    simp [unit, Q, fastPoleRatio]
  rw [← hunitEq] at hlow0 hup0 harg0
  have hargUnit : Complex.arg unit = 0 := by
    have hle : |Complex.arg unit| ≤ 0 := by simpa [zr] using harg0
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have hunitSplit := Complex.arg_eq_zero_iff.mp hargUnit
  have hunitIm : unit.im = 0 := hunitSplit.2
  have hunitRe0 : 0 ≤ unit.re := hunitSplit.1
  have hunitPosNorm : 0 < ‖unit‖ := lt_of_lt_of_le hc₀ hlow0
  have hunitRe : 0 < unit.re := by
    apply lt_of_le_of_ne hunitRe0
    intro hzero
    exact norm_pos_iff.mp hunitPosNorm
      (Complex.ext (by simp [hzero]) (by simp [hunitIm]))
  have hθnEq : θn = ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
      (P.pointAt j.val (T.input zr)).1 t := by
    simp only [θn, Q, fastPoleRatio]
  have hθdEq : θd = ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
      (P.pointAt j.val (T.input zr)).1 t := by
    have hother : otherMixedClock (0 : Fin 2) = 1 := by simp [otherMixedClock]
    simp only [θd, Q, fastPoleRatio, hother]
  have hθnBound := hpair 0
  have hθdBound := hpair 1
  rw [← hθnEq] at hθnBound
  rw [← hθdEq] at hθdBound
  have hθn8 : ‖θn‖ ≤ (1 : ℝ) / 8 := hθnBound.1
  have hθnIm : θn.im = 0 := hθnBound.2
  have hθd8 : ‖θd‖ ≤ (1 : ℝ) / 8 := hθdBound.1
  have hθdIm : θd.im = 0 := hθdBound.2
  have hreN : (7 : ℝ) / 8 ≤ (1 + θn).re := one_add_re_lower hθn8
  have hreD : (7 : ℝ) / 8 ≤ (1 + θd).re := one_add_re_lower hθd8
  have himN : (1 + θn).im = 0 := by simp [hθnIm]
  have himD : (1 + θd).im = 0 := by simp [hθdIm]
  have hφIm : φ.im = 0 := by
    dsimp [φ]
    rw [Complex.div_im]
    simp [himN, himD]
  have hφRe : 0 < φ.re := by
    dsimp [φ]
    rw [Complex.div_re]
    simp [himN, himD]
    have ha : 0 < (1 + θn).re := by linarith
    have hb : 0 < (1 + θd).re := by linarith
    have hsq : Complex.normSq (1 + θd) = (1 + θd).re ^ 2 := by
      rw [Complex.normSq_apply]
      simp [himD]
      ring
    rw [hsq]
    exact div_pos (mul_pos ha hb) (pow_pos hb 2)
  have hUrIm : Ur.im = 0 := by
    dsimp [Ur]
    rw [Complex.mul_im]
    simp [hunitIm, hφIm]
  have hUrRe : 0 < Ur.re := by
    dsimp [Ur]
    rw [Complex.mul_re]
    simp [hunitIm, hφIm]
    exact mul_pos hunitRe hφRe
  have hlowN : (7 : ℝ) / 8 ≤ ‖1 + θn‖ := one_add_norm_lower hθn8
  have hupN : ‖1 + θn‖ ≤ (9 : ℝ) / 8 := one_add_norm_upper hθn8
  have hlowD : (7 : ℝ) / 8 ≤ ‖1 + θd‖ := one_add_norm_lower hθd8
  have hupD : ‖1 + θd‖ ≤ (9 : ℝ) / 8 := one_add_norm_upper hθd8
  have hquotLow : (7 : ℝ) / 9 ≤ ‖1 + θn‖ / ‖1 + θd‖ := by
    have h1 : (7 : ℝ) / 8 / ‖1 + θd‖ ≤ ‖1 + θn‖ / ‖1 + θd‖ :=
      div_le_div_of_nonneg_right hlowN (norm_nonneg _)
    have h2 : (7 : ℝ) / 8 / ((9 : ℝ) / 8) ≤ (7 : ℝ) / 8 / ‖1 + θd‖ :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hupD
    have h79 : (7 : ℝ) / 8 / ((9 : ℝ) / 8) = (7 : ℝ) / 9 := by norm_num
    exact h79 ▸ h2.trans h1
  have hquotUp : ‖1 + θn‖ / ‖1 + θd‖ ≤ (9 : ℝ) / 7 := by
    have h1 : ‖1 + θn‖ / ‖1 + θd‖ ≤ (9 : ℝ) / 8 / ‖1 + θd‖ :=
      div_le_div_of_nonneg_right hupN (norm_nonneg _)
    have h2 : (9 : ℝ) / 8 / ‖1 + θd‖ ≤ (9 : ℝ) / 8 / ((7 : ℝ) / 8) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlowD
    have h97 : (9 : ℝ) / 8 / ((7 : ℝ) / 8) = (9 : ℝ) / 7 := by norm_num
    exact (h1.trans h2).trans_eq h97
  have hnormUr : ‖Ur‖ = ‖unit‖ * ‖1 + θn‖ / ‖1 + θd‖ := by
    dsimp [Ur, φ]
    rw [norm_mul, norm_div, mul_div_assoc]
  obtain ⟨_, hZr0, hZrRe, hZrIm⟩ :=
    real_ray_scale (fastExtension D) T hrooms (l := g.ratioNode) hj hz
  have hZr : Zr = (‖Complex.exp (gluedLog T sign g.ratioNode zr)‖ : ℂ) := by
    simpa only [Zr, zr] using hZr0
  have hbg : ∀ l, (T.geometry.determination sign j0).background zr l =
      (fastExtension D).background (T.ordinary.value zr) l :=
    fun l => hrooms.1 sign j0 zr hroot l
  have hnot : ¬ P.Early j.val Q.inverseSlot :=
    inverse_not_early g ν hν (Fin.le_iff_val_le_val.mp hjk)
  have hslotNe : (P.pointAt j.val (T.input zr)).1 Q.inverseSlot ≠ 0 := by
    have hslot : (P.pointAt j.val (T.input zr)).1 Q.inverseSlot =
        P.argument Q.inverseSlot (T.input zr) := by
      simp [FlagPresentation.pointAt, hnot]
    have hmul := inverse_argument_mul_scale g ν hν T hroot hbg
    intro h0
    rw [hslot] at h0
    rw [h0, zero_mul] at hmul
    norm_num at hmul
  have hdenNe : 1 + θd ≠ 0 := by
    intro h
    have := one_add_norm_lower hθd8
    rw [h, norm_zero] at this
    norm_num at this
  have hreg : Q.Regular (P.pointAt j.val (T.input zr)) := by
    refine ⟨hslotNe, ?_⟩
    simpa [θd, FlagPresentation.pointAt] using hdenNe
  have hval := pole_value_at_index g ν hν T hroot j.val (Fin.le_iff_val_le_val.mp hjk) hbg hreg
  have hvalue : Q.value (P.pointAt j.val (T.input zr)) = Zr * Ur := by
    rw [mul_div_assoc] at hval
    exact hval
  refine ⟨hvalue, hZr, hZrRe, hZrIm, hθn8, hθnIm, hθd8, hθdIm, hunitRe, hunitIm,
    hlow0, hup0, hUrRe, hUrIm, ?_, ?_⟩
  · rw [hnormUr]
    have hmul : c₀ * ((7 : ℝ) / 9) ≤ ‖unit‖ * (‖1 + θn‖ / ‖1 + θd‖) :=
      mul_le_mul hlow0 hquotLow (by positivity) (norm_nonneg _)
    simpa [mul_div_assoc] using hmul
  · rw [hnormUr]
    have hmul : ‖unit‖ * (‖1 + θn‖ / ‖1 + θd‖) ≤ c₀⁻¹ * ((9 : ℝ) / 7) :=
      mul_le_mul hup0 hquotUp (div_nonneg (norm_nonneg _) (by linarith)) (inv_pos.mpr hc₀).le
    simpa [mul_div_assoc] using hmul

/-- Every ordinary slot factor moves at most linearly in the height between a room point and the real point. -/
private theorem slot_factor_column_close {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ {W : PacketRequest m n k b} (T : PacketTest F n b W) (M : ℝ) (pw : ℕ)
        (εm : VanishingModulus),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ∀ (sign : Bool) (j : Fin m) (z : ℂ), 0 < j.val →
            z ∈ (T.geometry.room sign j).domain → |z.im| ≤ 1 →
              ∀ t : Fin (Fintype.card (FastSlotIndex g)),
                ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) 1 (by norm_num)).factor t
                    (T.ordinary.value z) -
                  (fastBasePres g (fastChartData A) (fastOmega_pos S) 1 (by norm_num)).factor t
                    (T.ordinary.value (z.re : ℂ))‖ ≤ L * M * |z.im| := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) 1 (by norm_num)
  have hanal (t : Fin P.count) :
      AnalyticOnNhd ℂ (P.factor t) (Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius)) := by
    have hbase := fastSlotFactor_analytic g (fastChartData A) (fastOmega S) 1
      ((fastSlotEquiv g).symm t).1
    simpa [P, fastBasePres] using hbase.mono κ.ball_inside
  have hslot (t : Fin P.count) :
      ∃ Lt : ℝ, 0 ≤ Lt ∧
        ∀ {W : PacketRequest m n k b} (T : PacketTest F n b W) (M : ℝ) (pw : ℕ)
          (εm : VanishingModulus),
          ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
            ∀ (sign : Bool) (j : Fin m) (z : ℂ), 0 < j.val →
              z ∈ (T.geometry.room sign j).domain → |z.im| ≤ 1 →
                ‖P.factor t (T.ordinary.value z) - P.factor t (T.ordinary.value (z.re : ℂ))‖ ≤
                  Lt * M * |z.im| :=
    ordinary_factor_close g G κ (P.factor t) (hanal t)
  choose Lt hLt0 hclose using hslot
  refine ⟨∑ t, Lt t, Finset.sum_nonneg fun t _ => hLt0 t, ?_⟩
  intro W T M pw εm hT sign j z hj hz hv t
  have hle := hclose t T M pw εm hT sign j z hj hz hv
  have hone : Lt t ≤ ∑ s, Lt s :=
    Finset.single_le_sum (fun s _ => hLt0 s) (Finset.mem_univ t)
  have hM : (0 : ℝ) ≤ M := hT.testControls.1.trans' T.geometry.constant_positive.le
  calc
    ‖P.factor t (T.ordinary.value z) - P.factor t (T.ordinary.value (z.re : ℂ))‖ ≤
        Lt t * M * |z.im| := hle
    _ ≤ (∑ s, Lt s) * M * |z.im| := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right hone (mul_nonneg hM (abs_nonneg _))

/-- A polynomial prefactor does not stop the late exponential from becoming smaller than any
positive target. -/
private theorem pow_mul_exp_decay_eventually_le (c : ℝ) (hc : 0 < c) (P N : ℕ) (eta : ℝ)
    (heta : 0 < eta) :
    ∀ᶠ L : ℝ in atTop,
      (1 + L) ^ P * Real.exp L * Real.exp (-c * Real.exp L / (1 + L) ^ N) ≤ eta := by
  by_cases hP : P = 0
  · simpa [hP, pow_zero] using exp_mul_exp_div_pow_eventually_le c hc N eta heta
  · have hPpos : 0 < (P : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP)
    have hhalf : 0 < c / 2 := by positivity
    have hmain := exp_mul_exp_div_pow_eventually_le (c / 2) hhalf N eta heta
    have hpoly : Tendsto (fun L : ℝ => (1 + L) ^ (N + 1) * Real.exp (-(1 + L))) atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 1)).comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    have hden : Tendsto (fun L : ℝ => (1 + L) ^ (N + 1) * Real.exp (-L)) atTop (nhds 0) := by
      have hident : (fun L : ℝ => (1 + L) ^ (N + 1) * Real.exp (-L)) =
          fun L => Real.exp 1 * ((1 + L) ^ (N + 1) * Real.exp (-(1 + L))) := by
        funext L
        rw [show Real.exp (-L) = Real.exp 1 * Real.exp (-(1 + L)) by
          rw [← Real.exp_add]; ring_nf]
        ring
      rw [hident]
      simpa [mul_zero] using hpoly.const_mul (Real.exp 1)
    have hsmall := (Metric.tendsto_nhds.mp hden) (c / (2 * (P : ℝ))) (by positivity)
    filter_upwards [hmain, hsmall, eventually_ge_atTop (0 : ℝ)] with L hL hdenL hL0
    have hbase : 0 < 1 + L := by linarith
    have hlogBound : Real.log (1 + L) ≤ 1 + L := by
      linarith [Real.log_le_sub_one_of_pos hbase]
    have hpowN : (1 + L) ^ N * Real.log (1 + L) ≤ (1 + L) ^ (N + 1) := by
      calc
        (1 + L) ^ N * Real.log (1 + L) ≤ (1 + L) ^ N * (1 + L) :=
          mul_le_mul_of_nonneg_left hlogBound (pow_nonneg hbase.le _)
        _ = (1 + L) ^ (N + 1) := by rw [pow_succ, mul_comm]
    have hdenVal : (1 + L) ^ (N + 1) * Real.exp (-L) ≤ c / (2 * (P : ℝ)) := by
      have habs : |(1 + L) ^ (N + 1) * Real.exp (-L)| < c / (2 * (P : ℝ)) := by
        simpa [Real.dist_eq] using hdenL
      exact (le_abs_self _).trans habs.le
    have hlogExp : (1 + L) ^ N * Real.log (1 + L) * Real.exp (-L) ≤ c / (2 * (P : ℝ)) :=
      (mul_le_mul_of_nonneg_right hpowN (Real.exp_nonneg _)).trans hdenVal
    have hident : (1 + L) ^ N * Real.log (1 + L) =
        (1 + L) ^ N * Real.log (1 + L) * Real.exp (-L) * Real.exp L := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hclear : (1 + L) ^ N * Real.log (1 + L) ≤
        (c / (2 * (P : ℝ))) * Real.exp L := by
      rw [hident]
      exact mul_le_mul_of_nonneg_right hlogExp (Real.exp_pos _).le
    have hdiv : Real.log (1 + L) ≤ (c / (2 * (P : ℝ)) * Real.exp L) / (1 + L) ^ N := by
      rw [le_div_iff₀ (by positivity : 0 < (1 + L) ^ N), mul_comm]
      exact hclear
    have hphase : (P : ℝ) * Real.log (1 + L) ≤ (c / 2) * Real.exp L / (1 + L) ^ N := by
      have hmul := mul_le_mul_of_nonneg_left hdiv hPpos.le
      have hcoef : (P : ℝ) * (c / (2 * (P : ℝ))) = c / 2 := by field_simp
      calc
        (P : ℝ) * Real.log (1 + L) ≤
            (P : ℝ) * ((c / (2 * (P : ℝ))) * Real.exp L / (1 + L) ^ N) := hmul
        _ = (c / 2) * Real.exp L / (1 + L) ^ N := by rw [← hcoef]; ring
    have hpowEq : (1 + L) ^ P = Real.exp ((P : ℝ) * Real.log (1 + L)) := by
      have hexp := Real.exp_nat_mul (Real.log (1 + L)) P
      rw [Real.exp_log hbase] at hexp
      exact hexp.symm
    have hExpLe : (1 + L) ^ P ≤ Real.exp ((c / 2) * Real.exp L / (1 + L) ^ N) := by
      rw [hpowEq]
      exact Real.exp_le_exp.mpr hphase
    have hsumExp : (c / 2) * Real.exp L / (1 + L) ^ N +
        (-c * Real.exp L / (1 + L) ^ N) =
        -(c / 2) * Real.exp L / (1 + L) ^ N := by ring
    have hcancel : (1 + L) ^ P * Real.exp (-c * Real.exp L / (1 + L) ^ N) ≤
        Real.exp (-(c / 2) * Real.exp L / (1 + L) ^ N) := by
      calc
        (1 + L) ^ P * Real.exp (-c * Real.exp L / (1 + L) ^ N) ≤
            Real.exp ((c / 2) * Real.exp L / (1 + L) ^ N) *
              Real.exp (-c * Real.exp L / (1 + L) ^ N) :=
          mul_le_mul_of_nonneg_right hExpLe (Real.exp_pos _).le
        _ = Real.exp ((c / 2) * Real.exp L / (1 + L) ^ N +
            (-c * Real.exp L / (1 + L) ^ N)) := by rw [← Real.exp_add]
        _ = Real.exp (-(c / 2) * Real.exp L / (1 + L) ^ N) := by rw [hsumExp]
    have hord : (1 + L) ^ P * Real.exp L * Real.exp (-c * Real.exp L / (1 + L) ^ N) =
        Real.exp L * ((1 + L) ^ P * Real.exp (-c * Real.exp L / (1 + L) ^ N)) := by ring
    rw [hord]
    exact (mul_le_mul_of_nonneg_left hcancel (Real.exp_pos _).le).trans hL

/-- Beyond a logarithm threshold, a late shift changes by at most `eta` times the height between a
room point and the real point of the same column. -/
private theorem late_shift_column_small (ν : Space m) (i : Fin m) (hpos : 0 < ν i)
    (hlow : ∀ l, l < i → ν l = 0) (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (eta : ℝ)
    (heta : 0 < eta) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {W : PacketRequest m n k b} (E : FlagChartExtension D) (T : PacketTest F n b W),
        ChartTestRooms E T →
        2 + 4 * ∑ l, |if l = i then 0 else ν l / ν i| ≤ T.geometry.sideWeight →
        T.geometry.constant ≤ M → T.geometry.bufferPower ≤ pw →
        T.geometry.polylogPower ≤ pw →
        (∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ εm.value u) →
        ∀ (sign : Bool) (j : Fin m) (z : ℂ), j ≤ i →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          ‖flagShiftFrom E 0 ν (T.input z) -
              flagShiftFrom E 0 ν (T.input (z.re : ℂ))‖ ≤ eta * |z.im| := by
  classical
  by_cases hM : M ≤ 0
  · refine ⟨⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    · intro W E T _ _ hconst _ _ _ _ _ _ _ _
      have hp : 0 < T.geometry.constant := T.geometry.constant_positive
      linarith
  · have hMpos : 0 < M := lt_of_not_ge hM
    obtain ⟨Hdom, hHdom, hdom⟩ := chart_primary_dominance_of_start (C := D) ν i hpos hlow M pw εm
    obtain ⟨U, hU⟩ : ∃ U, ∀ u ≥ U, εm.value u ≤ 1 :=
      Filter.mem_atTop_sets.mp (εm.tends_zero (Iic_mem_nhds zero_lt_one))
    have hSi : |ν i| ≤ ∑ l, |ν l| :=
      Finset.single_le_sum (f := fun l => |ν l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hSpos : 0 < ∑ l, |ν l| := lt_of_lt_of_le (abs_pos.mpr (ne_of_gt hpos)) hSi
    let coef : ℝ := (∑ l, |ν l|) * 3 * M * Real.exp 1
    have hcoef : 0 < coef := by dsimp [coef]; positivity
    have hdecay := pow_mul_exp_decay_eventually_le (ν i / 2) (by positivity) (pw + 1) pw
      (eta / coef) (div_pos heta hcoef)
    rw [eventually_atTop] at hdecay
    obtain ⟨Y, hY⟩ := hdecay
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
    let last : Fin m := ⟨m - 1, by omega⟩
    let floor : ℝ := max Y 1
    let Hfloor : RateThreshold m :=
      ⟨[(RateExpression.logarithm i, floor), (RateExpression.logarithm last, Real.exp U)] ++
        allGapComparisons m 0⟩
    have hHfloor : ∀ e ∈ Hfloor.comparisons, ChartComparison e := by
      intro e he
      simp only [Hfloor, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (rfl | rfl) | he
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inl ⟨last, rfl⟩
      · obtain ⟨a, l, hal, rfl⟩ := mem_allGapComparisons.mp he
        exact Or.inr ⟨a, l, hal, rfl⟩
    refine ⟨thresholdJoin Hdom Hfloor, thresholdJoin_comparisons hHdom hHfloor, ?_⟩
    intro W E T hrooms hside hconst hbuf hpoly herr sign j z hji hz hready
    have hsplit := ready_thresholdJoin.mp hready
    set L : ℝ := T.path.referenceLog i z.re
    have hLfloor : floor ≤ L := by
      have h := hsplit.2 (RateExpression.logarithm i, floor) (by simp [Hfloor])
      change floor ≤ T.path.referenceLog i z.re at h
      simpa [L] using h
    have hYle : Y ≤ L := le_trans (le_max_left _ _) hLfloor
    have hge1 : 1 ≤ L := le_trans (le_max_right _ _) hLfloor
    have hstart : T.path.start < z.re := by
      have hs := hz.1
      rw [T.geometry.common_start] at hs
      exact lt_of_le_of_lt T.geometry.path_start hs
    have herr1 : T.geometry.error.value z.re ≤ 1 := by
      have hlog := hsplit.2 (RateExpression.logarithm last, Real.exp U) (by simp [Hfloor])
      change Real.exp U ≤ T.path.referenceLog last z.re at hlog
      have hlastEq : last = T.path.smallestNode := by
        apply Fin.ext
        have := T.path.smallest_last
        simp only [last]
        omega
      rw [hlastEq, T.path.smallest_log z.re hstart, Real.exp_le_exp] at hlog
      exact (herr z.re (by have hs := hz.1; rw [T.geometry.common_start] at hs; exact hs.le)).trans (hU z.re hlog)
    have hthree : 1 + 2 * T.geometry.error.value z.re ≤ 3 := by linarith
    have hratei : T.path.rate i z.re ≤ M * (1 + L) ^ (pw + 1) := by
      have hb := (T.geometry.real_rate_bounds sign j i z.re hz.1).2
      have hlogle : 1 + Real.log L ≤ 1 + L := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)]
      have hp : (1 + Real.log L) ^ T.geometry.polylogPower ≤ (1 + L) ^ pw :=
        (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith : 1 ≤ L)]) hlogle _).trans
          (pow_le_pow_right₀ (by linarith) hpoly)
      have hbL : T.path.rate i z.re ≤
          T.geometry.constant * L * (1 + Real.log L) ^ T.geometry.polylogPower := by
        simpa only [L] using hb
      have hlognn : (0 : ℝ) ≤ 1 + Real.log L := by
        linarith [Real.log_nonneg (by linarith : 1 ≤ L)]
      have hstep1 : T.geometry.constant * L * (1 + Real.log L) ^ T.geometry.polylogPower ≤
          M * L * (1 + L) ^ pw :=
        mul_le_mul (mul_le_mul_of_nonneg_right hconst (by linarith : 0 ≤ L)) hp
          (pow_nonneg hlognn _) (mul_nonneg hMpos.le (by linarith : 0 ≤ L))
      have hstep2 : M * L * (1 + L) ^ pw ≤ M * (1 + L) * (1 + L) ^ pw :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : L ≤ 1 + L) hMpos.le)
          (pow_nonneg (by linarith : 0 ≤ 1 + L) _)
      have hstep3 : M * (1 + L) * (1 + L) ^ pw = M * (1 + L) ^ (pw + 1) := by
        rw [mul_assoc, ← pow_succ']
      exact hbL.trans (hstep1.trans (hstep2.trans_eq hstep3))
    have hdecayL : (1 + L) ^ (pw + 1) * Real.exp L *
        Real.exp (-(ν i / 2) * Real.exp L / (1 + L) ^ pw) ≤ eta / coef := hY L hYle
    have hlate : ∀ l : Fin m, ν l ≠ 0 → j ≤ l := by
      intro l hνl
      have hil : i ≤ l := by
        by_contra hlt
        exact hνl (hlow l (lt_of_not_ge hlt))
      exact hji.trans hil
    have hB : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖pathShift T sign ν z t‖ *
          ∑ l : Fin m, |ν l| * ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
            (|z.im| * ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re)) ≤
          eta * |z.im| := by
      intro t ht
      obtain ⟨j', hj'j, hmem⟩ := room_vertical_segment T.geometry hz ht
      have hpt : downSegment z t ∈ (T.geometry.room sign j').domain := by
        simpa [downSegment] using hmem
      have hj'i : j' ≤ i := hj'j.trans hji
      have hbg := hrooms.1 sign j' (downSegment z t) hpt
      have hdomIneq := hdom E T hrooms hside hconst hbuf hpoly herr sign j' (downSegment z t)
        hj'i hpt (by simpa only [downSegment_re] using hsplit.1)
      have hnorm := late_shift_norm E T hpt hbg ν i hdomIneq
      have hpath : ‖pathShift T sign ν z t‖ =
          ‖flagShiftFrom E 0 ν (T.input (downSegment z t))‖ := by
        rw [pathShift_eq_flagShift E T hrooms hz ht ν]
      have hshift : ‖pathShift T sign ν z t‖ ≤
          Real.exp (-(ν i / 2) * (flagScales E (T.input (downSegment z t)) i).re) := by
        rw [hpath]
        exact hnorm
      have hscale : (flagScales E (T.input (downSegment z t)) i).re =
          ((T.geometry.determination sign j').scale i (downSegment z t)).re := by
        rw [flagScales_input_eq_scale E T hpt hbg i]
      have hpow : (1 + L) ^ T.geometry.bufferPower ≤ (1 + L) ^ pw :=
        pow_le_pow_right₀ (by linarith) hbuf
      have hlower : Real.exp L / (1 + L) ^ pw ≤
          (flagScales E (T.input (downSegment z t)) i).re := by
        have hdiv : Real.exp L / (1 + L) ^ pw ≤
            Real.exp L / (1 + L) ^ T.geometry.bufferPower :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hpow
        have hret : Real.exp L / (1 + L) ^ T.geometry.bufferPower ≤
            ((T.geometry.determination sign j').scale i (downSegment z t)).re := by
          have hbufb := T.geometry.retained_buffer sign j' i (downSegment z t) hj'i hpt
          simpa [FreePath.scale, L, downSegment_re] using hbufb
        exact hdiv.trans (hscale.symm ▸ hret)
      have hExpLe : Real.exp (-(ν i / 2) * (flagScales E (T.input (downSegment z t)) i).re) ≤
          Real.exp (-(ν i / 2) * (Real.exp L / (1 + L) ^ pw)) := by
        refine Real.exp_le_exp.mpr ?_
        have hcpos : (0 : ℝ) ≤ ν i / 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hlower hcpos
        linarith
      have hshiftLe := hshift.trans hExpLe
      have hpiece (l : Fin m) : |ν l| * ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
          ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re) ≤
          |ν l| * Real.exp (L + 1) * (3 * (M * (1 + L) ^ (pw + 1))) := by
        by_cases hil : i ≤ l
        · have hLl : T.path.referenceLog l z.re ≤ L := by
            rcases hil.eq_or_lt with rfl | hlt
            · rfl
            · have hmem : (gapExpression i l, 0) ∈ Hfloor.comparisons := by
                dsimp [Hfloor]
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (mem_allGapComparisons.mpr ⟨i, l, hlt, rfl⟩))
              have hgap := hsplit.2 (gapExpression i l, 0) hmem
              change 0 ≤ T.path.referenceLog i z.re + -1 * T.path.referenceLog l z.re at hgap
              have hgapL : 0 ≤ L + -1 * T.path.referenceLog l z.re := by
                simpa only [L] using hgap
              linarith
          have hjl' : j' ≤ l := hj'i.trans hil
          have hglue := gluedLog_eq E T hrooms hpt l
          have hre : (gluedLog T sign l (downSegment z t)).re ≤
              T.path.referenceLog l z.re + T.geometry.error.value z.re := by
            have hreal := T.geometry.angular_real sign j' l (downSegment z t) hjl' hpt
            have habs := (abs_le.mp hreal).2
            rw [← hglue, downSegment_re] at habs
            linarith
          have hExpNorm : ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ ≤
              Real.exp (L + 1) := by
            rw [Complex.norm_exp]
            refine Real.exp_le_exp.mpr ?_
            have herrL : T.geometry.error.value z.re ≤ 1 := herr1
            linarith [hre, hLl]
          have hrate : T.path.rate l z.re ≤ M * (1 + L) ^ (pw + 1) := by
            have horder : T.path.rate l z.re ≤ T.path.rate i z.re := by
              rcases hil.eq_or_lt with rfl | hlt
              · rfl
              · exact (T.geometry.real_rate_order sign j i l z.re hz.1 hlt).le
            exact horder.trans hratei
          have hnn : (0 : ℝ) ≤ T.path.rate l z.re := by
            have hlowb := (T.geometry.real_rate_bounds sign j l z.re hz.1).1
            have hposL : (0 : ℝ) < T.path.referenceLog l z.re :=
              lt_trans (by norm_num : (0 : ℝ) < 1)
                (T.geometry.reference_positive sign j l z.re hz.1)
            exact (div_pos hposL T.geometry.constant_positive).le.trans hlowb
          have hQ : (1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re ≤
              3 * (M * (1 + L) ^ (pw + 1)) :=
            mul_le_mul hthree hrate hnn (by norm_num)
          have hQnn : (0 : ℝ) ≤ (1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re :=
            mul_nonneg (by linarith [T.geometry.error.nonnegative z.re]) hnn
          have hnonnegExp : (0 : ℝ) ≤ ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ :=
            norm_nonneg _
          calc
            |ν l| * ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
                ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re) ≤
              |ν l| * Real.exp (L + 1) *
                ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hExpNorm (abs_nonneg _)) hQnn
            _ ≤ |ν l| * Real.exp (L + 1) * (3 * (M * (1 + L) ^ (pw + 1))) :=
              mul_le_mul_of_nonneg_left hQ
                (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        · have hzero : ν l = 0 := hlow l (lt_of_not_ge hil)
          simp [hzero]
      have hsumQ : ∑ l : Fin m, |ν l| * ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
          ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re) ≤
          (∑ l, |ν l|) * Real.exp (L + 1) * (3 * (M * (1 + L) ^ (pw + 1))) := by
        have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hpiece l
        have hfac : ∑ l : Fin m, |ν l| * Real.exp (L + 1) * (3 * (M * (1 + L) ^ (pw + 1))) =
            (∑ l, |ν l|) * Real.exp (L + 1) * (3 * (M * (1 + L) ^ (pw + 1))) := by
          calc
            ∑ l : Fin m, |ν l| * Real.exp (L + 1) * (3 * (M * (1 + L) ^ (pw + 1)))
                = ∑ l, |ν l| * (Real.exp (L + 1) * (3 * (M * (1 + L) ^ (pw + 1)))) := by
                  refine Finset.sum_congr rfl fun l _ => ?_
                  rw [mul_assoc]
            _ = (∑ l, |ν l|) * (Real.exp (L + 1) * (3 * (M * (1 + L) ^ (pw + 1)))) := by
                  rw [← Finset.sum_mul]
            _ = (∑ l, |ν l|) * Real.exp (L + 1) * (3 * (M * (1 + L) ^ (pw + 1))) := by
                  rw [mul_assoc]
        exact hsum.trans_eq hfac
      have hsumNn : (0 : ℝ) ≤ ∑ l : Fin m, |ν l| * ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
          ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re) := by
        refine Finset.sum_nonneg fun l _ => ?_
        by_cases hil : i ≤ l
        · have hrateNn : (0 : ℝ) ≤ T.path.rate l z.re := by
            have hlowb := (T.geometry.real_rate_bounds sign j l z.re hz.1).1
            have hposL : (0 : ℝ) < T.path.referenceLog l z.re :=
              lt_trans (by norm_num : (0 : ℝ) < 1)
                (T.geometry.reference_positive sign j l z.re hz.1)
            exact (div_pos hposL T.geometry.constant_positive).le.trans hlowb
          exact mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
            (mul_nonneg (by linarith [T.geometry.error.nonnegative z.re]) hrateNn)
        · simp [hlow l (lt_of_not_ge hil)]
      have hprod : ‖pathShift T sign ν z t‖ *
          ∑ l : Fin m, |ν l| * ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
            ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re) ≤
          Real.exp (-(ν i / 2) * (Real.exp L / (1 + L) ^ pw)) *
            ((∑ l, |ν l|) * Real.exp (L + 1) * (3 * (M * (1 + L) ^ (pw + 1)))) :=
        mul_le_mul hshiftLe hsumQ hsumNn (Real.exp_pos _).le
      have hExpOrd : Real.exp (-(ν i / 2) * (Real.exp L / (1 + L) ^ pw)) =
          Real.exp (-(ν i / 2) * Real.exp L / (1 + L) ^ pw) := by
        refine congrArg Real.exp ?_
        exact (mul_div_assoc (-(ν i / 2)) (Real.exp L) ((1 + L) ^ pw)).symm
      have hcoefEq : (∑ l, |ν l|) * Real.exp (L + 1) * (3 * (M * (1 + L) ^ (pw + 1))) =
          coef * ((1 + L) ^ (pw + 1) * Real.exp L) := by
        dsimp [coef]
        rw [Real.exp_add]
        ring
      have hbare : ‖pathShift T sign ν z t‖ *
          ∑ l : Fin m, |ν l| * ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
            ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re) ≤ eta := by
        have hrew := hprod
        rw [hExpOrd, hcoefEq] at hrew
        have hmul : Real.exp (-(ν i / 2) * Real.exp L / (1 + L) ^ pw) *
            (coef * ((1 + L) ^ (pw + 1) * Real.exp L)) =
            coef * ((1 + L) ^ (pw + 1) * Real.exp L *
              Real.exp (-(ν i / 2) * Real.exp L / (1 + L) ^ pw)) := by ring
        rw [hmul] at hrew
        have hcancel : coef * (eta / coef) = eta := by field_simp
        exact hrew.trans ((mul_le_mul_of_nonneg_left hdecayL hcoef.le).trans_eq hcancel)
      have hterm (l : Fin m) :
          |ν l| * ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
              (|z.im| * ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re)) =
            (|ν l| * ‖Complex.exp (gluedLog T sign l (downSegment z t))‖ *
              ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re)) * |z.im| := by
        rw [mul_comm |z.im| ((1 + 2 * T.geometry.error.value z.re) * T.path.rate l z.re), ← mul_assoc]
      have hpull := Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) => hterm l
      rw [← Finset.sum_mul] at hpull
      rw [hpull, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbare (abs_nonneg _)
    have hvar := pathShift_close E T hrooms hz ν hlate hB
    have h1 := pathShift_eq_flagShift E T hrooms hz (right_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) ν
    have h0 := pathShift_eq_flagShift E T hrooms hz (left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) ν
    rw [downSegment_one] at h1
    rw [downSegment_zero] at h0
    rw [← h1, ← h0]
    exact hvar

private theorem exponentOfCoordinates_neg_of_leading {v : Space m} {j : Fin m}
    (hj : v j < 0) (hzero : ∀ l, l < j → v l = 0) : exponentOfCoordinates m v < 0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex (v 0, exponentOfCoordinates m (Fin.tail v)) <
      toLex (0, exponentOfCoordinates m 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hj)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      have hzeroHead : v 0 = 0 := hzero 0 (by exact hjpos)
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        apply Fin.ext
        dsimp [j']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simp [hzeroHead]
      · rw [exponentOfCoordinates_zero m]
        exact ih (v := Fin.tail v) (j := j')
          (by simpa only [Fin.tail, hj'] using hj) (by
            intro l hl
            apply hzero l.succ
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl)

private theorem flagFirstIndex_eq_of_exists {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

private theorem flagFirstIndex_lt_of_exists {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [flagFirstIndex_eq_of_exists h]
  exact (Nat.find_spec h).1

private theorem flagFirstIndex_ne_zero_of_exists {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) {hf : flagFirstIndex ν < m} :
    ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin m) = ⟨Nat.find h, (Nat.find_spec h).1⟩ := by
    apply Fin.ext
    exact flagFirstIndex_eq_of_exists h
  intro hzero
  exact (Nat.find_spec h).2 (by rwa [hidx] at hzero)

private theorem flagFirstIndex_zero_of_lt {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [flagFirstIndex_eq_of_exists hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

private theorem flagFirstIndex_lt_of_pos {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  exact flagFirstIndex_lt_of_exists hex

private theorem flagFirstIndex_pos {ν : Space m} (hpos : 0 < exponentOfCoordinates m ν)
    {hf : flagFirstIndex ν < m} : 0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  have hnor : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := flagFirstIndex_ne_zero_of_exists hex
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hgt
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin m) → ν l = 0 := by
      intro l hl
      exact flagFirstIndex_zero_of_lt l.isLt (by simpa [Fin.lt_def] using hl)
    have := exponentOfCoordinates_neg_of_leading hneg hbefore
    exact absurd this (not_lt.mpr hpos.le)
  · exact absurd heq hnor
  · exact hgt

/-- One slot argument moves at most linearly in the height: the ordinary factor contributes its
Lipschitz constant times the shift modulus, and the shift monomial contributes a uniform factor bound. -/
private theorem argument_column_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ (L K : ℝ) (H : RateThreshold m), 0 ≤ L ∧ 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {W : PacketRequest m n k b} (T : PacketTest F n b W),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
        ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
        2 + fastExtraWeight g ≤ T.geometry.sideWeight →
        ∀ (sign : Bool) (j : Fin m) (z : ℂ), 0 < j.val →
          z ∈ (T.geometry.room sign j).domain → |z.im| ≤ 1 → H.Ready T.path z.re →
          ∀ (t : Fin (Fintype.card (FastSlotIndex g))) (i : Fin m),
            let P := fastBasePres g (fastChartData A) (fastOmega_pos S) 1 (by norm_num)
            let ν := P.exponent t
            0 < ν i → (∀ l, l < i → ν l = 0) → j ≤ i →
              ‖P.argument t (T.input z) - P.argument t (T.input (z.re : ℂ))‖ ≤
                (‖flagShiftFrom (fastExtension D) 0 ν (T.input z)‖ * L * M + K) * |z.im| := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) 1 (by norm_num)
  obtain ⟨L, hL0, hL⟩ := slot_factor_column_close g G κ
  let cb := Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius)
  have hcb : cb ⊆ Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) :=
    Metric.closedBall_subset_ball (by linarith [κ.radius_pos])
  choose B hB using fun t =>
    (isCompact_closedBall (fun j => (b j : ℂ)) (2 * κ.radius)).exists_bound_of_continuousOn
      (((P.factor_analytic t).mono κ.ball_inside).continuousOn.mono hcb)
  let K : ℝ := 1 + ∑ t, |B t|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKB (t : Fin P.count) : |B t| ≤ K := by
    have hb := Finset.single_le_sum (f := fun t => |B t|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
    dsimp [K]
    linarith
  by_cases hM : M ≤ 0
  · refine ⟨L, K, ⟨[]⟩, hL0, hK, ?_, ?_⟩
    · intro e he
      simp at he
    · intro W T hT
      have ⟨_, _, _, _, _, _, _, hconst, _, _, _, _, _⟩ := hT
      have hp : 0 < T.geometry.constant := T.geometry.constant_positive
      exfalso
      linarith
  · have _hMpos : 0 < M := lt_of_not_ge hM
    have hslot (t : Fin P.count) :
        ∃ Ht : RateThreshold m, (∀ e ∈ Ht.comparisons, ChartComparison e) ∧
          ∀ {W : PacketRequest m n k b} (E : FlagChartExtension D) (T : PacketTest F n b W),
            ChartTestRooms E T →
            2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos
              (P.exponent_positive t)⟩ then 0 else P.exponent t l /
                P.exponent t ⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos
                  (P.exponent_positive t)⟩| ≤ T.geometry.sideWeight →
            T.geometry.constant ≤ M → T.geometry.bufferPower ≤ pw →
            T.geometry.polylogPower ≤ pw →
            (∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ εm.value u) →
            ∀ (sign : Bool) (j : Fin m) (z : ℂ),
              j ≤ ⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ →
              z ∈ (T.geometry.room sign j).domain → Ht.Ready T.path z.re →
              ‖flagShiftFrom E 0 (P.exponent t) (T.input z) -
                  flagShiftFrom E 0 (P.exponent t) (T.input (z.re : ℂ))‖ ≤ |z.im| := by
      let i : Fin m := ⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩
      have hpos : 0 < P.exponent t i := flagFirstIndex_pos (P.exponent_positive t)
      have hlow : ∀ l, l < i → P.exponent t l = 0 := by
        intro l hl
        exact flagFirstIndex_zero_of_lt l.isLt (by simpa only [i, Fin.lt_def] using hl)
      simpa only [one_mul, i] using
        late_shift_column_small (P.exponent t) i hpos hlow M pw εm 1 zero_lt_one
    choose Ht hHt hshift using hslot
    let H : RateThreshold m := ⟨(List.finRange P.count).flatMap fun t => (Ht t).comparisons⟩
    have hH : ∀ e ∈ H.comparisons, ChartComparison e := by
      intro e he
      dsimp only [H] at he
      rcases List.mem_flatMap.mp he with ⟨t, _, he⟩
      exact hHt t e he
    refine ⟨L, K, H, hL0, hK, hH, ?_⟩
    intro W T hT hrooms hside sign j z hj hz hv hready t i
    dsimp only
    intro hposi hlowi hji
    set ν : Space m := P.exponent t
    have ⟨_, _, _, _, _, _, _, hconst, hbuf, hpoly, herr, _, _⟩ := hT
    have hi : i = ⟨flagFirstIndex ν, flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩ := by
      apply Fin.ext
      apply le_antisymm
      · by_contra hlt
        have hf : flagFirstIndex ν < m := flagFirstIndex_lt_of_pos (P.exponent_positive t)
        let f : Fin m := ⟨flagFirstIndex ν, hf⟩
        have hflt : f < i := by
          rw [Fin.lt_def]
          simpa only [f] using Nat.lt_of_not_ge hlt
        exact (ne_of_gt (flagFirstIndex_pos (P.exponent_positive t))) (hlowi f hflt)
      · by_contra hlt
        exact (ne_of_gt hposi) (flagFirstIndex_zero_of_lt i.isLt (Nat.lt_of_not_ge hlt))
    have hweight : 2 + 4 * ∑ l, |if l = i then 0 else ν l / ν i| ≤ T.geometry.sideWeight := by
      have hsw := RatioCorrections.slot_weight_bound g ((fastSlotEquiv g).symm t) i
      have hsw' : 4 * ∑ l, |if l = i then 0 else ν l / ν i| ≤ fastExtraWeight g := by
        simpa only [ν, P, fastBasePres] using hsw
      linarith
    have hreadyi : (Ht t).Ready T.path z.re := by
      intro e he
      exact hready e (by
        dsimp only [H]
        exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, he⟩)
    have hΔs := hshift t (fastExtension D) T hrooms (by simpa only [hi, ν] using hweight) hconst hbuf
      hpoly herr sign j z (by simpa only [hi] using hji) hz hreadyi
    have hΔf := hL T M pw εm hT sign j z hj hz hv t
    have hreal : (z.re : ℂ) ∈ (T.geometry.room sign (rootIndex j hj)).domain := by
      have hstart : (T.geometry.room sign j).start < z.re := hz.1
      have hrootStart : (T.geometry.room sign (rootIndex j hj)).start < z.re := by
        rw [T.geometry.common_start sign j] at hstart
        rwa [T.geometry.common_start sign (rootIndex j hj)]
      exact T.geometry.root_ray (rootIndex j hj) rfl sign z.re hrootStart
    have hboxr : T.ordinary.value (z.re : ℂ) ∈ κ.box := hT.1 sign (rootIndex j hj) (z.re : ℂ) hreal
    have hball : κ.box ⊆ cb := by
      intro w hw
      have hdist : dist w (fun j => (b j : ℂ)) < κ.radius / 2 := Metric.mem_ball.mp (κ.box_inner hw)
      exact Metric.mem_closedBall.mpr (hdist.le.trans (by nlinarith [κ.radius_pos]))
    have hfr : ‖P.factor t (T.ordinary.value (z.re : ℂ))‖ ≤ K :=
      (hB t _ (hball hboxr)).trans ((le_abs_self (B t)).trans (hKB t))
    set s : ℂ := flagShiftFrom (fastExtension D) 0 ν (T.input z)
    set sr : ℂ := flagShiftFrom (fastExtension D) 0 ν (T.input (z.re : ℂ))
    set f : ℂ := P.factor t (T.ordinary.value z)
    set fr : ℂ := P.factor t (T.ordinary.value (z.re : ℂ))
    have hargz : P.argument t (T.input z) = s * f := by
      unfold FlagPresentation.argument
      rw [ordinaryPart_input]
    have hargr : P.argument t (T.input (z.re : ℂ)) = sr * fr := by
      unfold FlagPresentation.argument
      rw [ordinaryPart_input]
    have hprod : ‖s * f - sr * fr‖ ≤ ‖s‖ * ‖f - fr‖ + ‖fr‖ * ‖s - sr‖ := by
      have hsub : s * f - sr * fr = s * (f - fr) + (s - sr) * fr := by ring
      rw [hsub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, mul_comm ‖s - sr‖ ‖fr‖]
    have hfactor : ‖f - fr‖ ≤ L * M * |z.im| := by
      simpa only [f, fr, P] using hΔf
    have hmonomial : ‖s - sr‖ ≤ |z.im| := by simpa only [s, sr, ν] using hΔs
    have hleft : ‖s‖ * ‖f - fr‖ ≤ ‖s‖ * (L * M * |z.im|) :=
      mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)
    have hright : ‖fr‖ * ‖s - sr‖ ≤ K * |z.im| :=
      mul_le_mul hfr hmonomial (norm_nonneg _) hK
    have hsum := add_le_add hleft hright
    have hord : ‖s‖ * (L * M * |z.im|) + K * |z.im| = (‖s‖ * L * M + K) * |z.im| := by ring
    rw [hargz, hargr]
    exact hprod.trans (hsum.trans_eq hord)

/-- A clock correction sum moves at most linearly in the height. Early coordinates agree, and every
later coordinate is a shift times a Lipschitz factor. Past the dominance threshold the shift has
norm at most one, so the sum is bounded by a constant multiple of `(M + 1) * |z.im|`. -/
private theorem correction_column_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ (C : ℝ) (H : RateThreshold m), 0 ≤ C ∧
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {W : PacketRequest m n k b} (T : PacketTest F n b W),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
        ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
        2 + fastExtraWeight g ≤ T.geometry.sideWeight →
        ∀ (sign : Bool) (j : Fin m) (z : ℂ), 0 < j.val →
          z ∈ (T.geometry.room sign j).domain → |z.im| ≤ 1 → H.Ready T.path z.re →
          ∀ c : Fin 2,
            let P := fastBasePres g (fastChartData A) (fastOmega_pos S) 1 (by norm_num)
            ‖(∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
                  (P.pointAt j.val (T.input z)).1 t) -
                (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
                  (P.pointAt j.val (T.input (z.re : ℂ))).1 t)‖ ≤
              C * (M + 1) * |z.im| := by
  classical
  let P := fastBasePres g (fastChartData A) (fastOmega_pos S) 1 (by norm_num)
  obtain ⟨L, K, Harg, hL0, hK0, hHarg, harg⟩ := argument_column_bound g G κ M pw εm
  let i : Fin P.count → Fin m := fun t =>
    ⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩
  have hpos (t : Fin P.count) : 0 < P.exponent t (i t) :=
    flagFirstIndex_pos (P.exponent_positive t)
  have hlow (t : Fin P.count) : ∀ l, l < i t → P.exponent t l = 0 := by
    intro l hl
    exact flagFirstIndex_zero_of_lt l.isLt (by simpa only [i, Fin.lt_def] using hl)
  choose Hdom hHdom hdomIneq using fun t =>
    chart_primary_dominance_of_start (C := D) (P.exponent t) (i t) (hpos t) (hlow t) M pw εm
  let HdomAll : RateThreshold m :=
    ⟨(List.finRange P.count).flatMap fun t => (Hdom t).comparisons⟩
  have hHdomAll : ∀ e ∈ HdomAll.comparisons, ChartComparison e := by
    intro e he
    dsimp only [HdomAll] at he
    rcases List.mem_flatMap.mp he with ⟨t, _, he⟩
    exact hHdom t e he
  let H := thresholdJoin Harg HdomAll
  let B : ℝ := 1 + ∑ t : Fin P.count,
    (‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ +
      ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C : ℝ := B * (L + K)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, H, hC, thresholdJoin_comparisons hHarg hHdomAll, ?_⟩
  intro W T hT hrooms hside sign j z hj hz hv hready c
  dsimp only
  have ⟨_, _, _, _, _, _, _, hconst, hbuf, hpoly, herr, _, _⟩ := hT
  have hM : 0 ≤ M := hconst.trans' T.geometry.constant_positive.le
  have hreadyArg : Harg.Ready T.path z.re := (ready_thresholdJoin.mp hready).1
  have hreadyDom : HdomAll.Ready T.path z.re := (ready_thresholdJoin.mp hready).2
  have hcoeff : (∑ t : Fin P.count, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) ≤ B := by
    have hterm (t : Fin P.count) : ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ ≤
        ‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ +
          ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖ := by
      fin_cases c
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)
    have hs := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hterm t)
    dsimp [B]
    linarith
  have hslot (t : Fin P.count) :
      ‖(P.pointAt j.val (T.input z)).1 t - (P.pointAt j.val (T.input (z.re : ℂ))).1 t‖ ≤
        (L * M + K) * |z.im| := by
    by_cases he : P.Early j.val t
    · have hz0 : (P.pointAt j.val (T.input z)).1 t = 0 := by
        simp [FlagPresentation.pointAt, he]
      have hr0 : (P.pointAt j.val (T.input (z.re : ℂ))).1 t = 0 := by
        simp [FlagPresentation.pointAt, he]
      rw [hz0, hr0]
      have hnn : 0 ≤ (L * M + K) * |z.im| := by positivity
      simpa using hnn
    · have hji : j ≤ i t := by
        rw [Fin.le_def]
        have hnot : ¬ flagFirstIndex (P.exponent t) < j.val := by
          simpa only [FlagPresentation.Early] using he
        simpa only [i] using not_lt.mp hnot
      have hweight : 2 + 4 * ∑ l, |if l = i t then 0 else P.exponent t l / P.exponent t (i t)| ≤
          T.geometry.sideWeight := by
        have hsw := RatioCorrections.slot_weight_bound g ((fastSlotEquiv g).symm t) (i t)
        have hsw' : 4 * ∑ l, |if l = i t then 0 else P.exponent t l / P.exponent t (i t)| ≤
            fastExtraWeight g := by
          simpa only [P, fastBasePres, i] using hsw
        linarith
      have hreadyi : (Hdom t).Ready T.path z.re := by
        intro e hee
        exact hreadyDom e (by
          dsimp only [HdomAll]
          exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hee⟩)
      have hineq := hdomIneq t (fastExtension D) T hrooms hweight hconst hbuf hpoly herr sign j z
        hji hz hreadyi
      have hbg := hrooms.1 sign j z hz
      have hnorm := late_shift_norm (fastExtension D) T hz hbg (P.exponent t) (i t) hineq
      have hscale : 0 < (flagScales (fastExtension D) (T.input z) (i t)).re := by
        rw [flagScales_input_eq_scale (fastExtension D) T hz hbg (i t)]
        refine lt_of_lt_of_le ?_ (T.geometry.retained_buffer sign j (i t) z hji hz)
        have hL := T.geometry.reference_positive sign j (i t) z.re hz.1
        exact div_pos (by simp only [FreePath.scale]; exact Real.exp_pos _)
          (pow_pos (by linarith) _)
      have hshift1 : ‖flagShiftFrom (fastExtension D) 0 (P.exponent t) (T.input z)‖ ≤ 1 := by
        refine hnorm.trans ?_
        rw [← Real.exp_zero]
        refine Real.exp_le_exp.mpr ?_
        have hcoef : 0 ≤ P.exponent t (i t) / 2 := div_nonneg (hpos t).le (by norm_num)
        have hre : 0 ≤ (flagScales (fastExtension D) (T.input z) (i t)).re := hscale.le
        nlinarith [hcoef, hre]
      have hraw := harg T hT hrooms hside sign j z hj hz hv hreadyArg t (i t)
      dsimp only at hraw
      have hΔ := hraw (hpos t) (hlow t) hji
      have hmul : ‖flagShiftFrom (fastExtension D) 0 (P.exponent t) (T.input z)‖ * L * M ≤
          L * M := by
        calc
          ‖flagShiftFrom (fastExtension D) 0 (P.exponent t) (T.input z)‖ * L * M =
              ‖flagShiftFrom (fastExtension D) 0 (P.exponent t) (T.input z)‖ * (L * M) := by ring
          _ ≤ 1 * (L * M) :=
            mul_le_mul_of_nonneg_right hshift1 (mul_nonneg hL0 hM)
          _ = L * M := by ring
      have hlin : ‖flagShiftFrom (fastExtension D) 0 (P.exponent t) (T.input z)‖ * L * M + K ≤
          L * M + K := by linarith [hmul]
      have hz1 : (P.pointAt j.val (T.input z)).1 t = P.argument t (T.input z) := by
        simp [FlagPresentation.pointAt, he]
      have hr1 : (P.pointAt j.val (T.input (z.re : ℂ))).1 t =
          P.argument t (T.input (z.re : ℂ)) := by
        simp [FlagPresentation.pointAt, he]
      rw [hz1, hr1]
      exact (hΔ.trans (mul_le_mul_of_nonneg_right hlin (abs_nonneg _)))
  have hsplit : (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        (P.pointAt j.val (T.input z)).1 t) -
      (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        (P.pointAt j.val (T.input (z.re : ℂ))).1 t) =
      ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
        ((P.pointAt j.val (T.input z)).1 t - (P.pointAt j.val (T.input (z.re : ℂ))).1 t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have hprod : 0 ≤ (L * M + K) * |z.im| := by positivity
  calc
    ‖(∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          (P.pointAt j.val (T.input z)).1 t) -
        (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          (P.pointAt j.val (T.input (z.re : ℂ))).1 t)‖ =
        ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          ((P.pointAt j.val (T.input z)).1 t -
            (P.pointAt j.val (T.input (z.re : ℂ))).1 t)‖ := by rw [hsplit]
    _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
          ((P.pointAt j.val (T.input z)).1 t -
            (P.pointAt j.val (T.input (z.re : ℂ))).1 t)‖ := norm_sum_le _ _
    _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ * ((L * M + K) * |z.im|) := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hslot t) (norm_nonneg _)
    _ ≤ B * ((L * M + K) * |z.im|) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hcoeff hprod
    _ ≤ C * (M + 1) * |z.im| := by
      have hlin : L * M + K ≤ (L + K) * (M + 1) := by nlinarith [hL0, hK0, hM]
      calc
        B * ((L * M + K) * |z.im|) = (B * (L * M + K)) * |z.im| := by ring
        _ ≤ (B * ((L + K) * (M + 1))) * |z.im| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin hB) (abs_nonneg _)
        _ = C * (M + 1) * |z.im| := by dsimp [C]; ring

/-- The retained quotient moves at most linearly in the height once both correction sums stay inside
the disk of radius `1/8`. -/
private theorem quotient_column_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G)
    (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (hj : 0 < j.val) (hjk : j ≤ g.ratioNode)
    (W : PacketRequest m n k b)
    (hW : 2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ (C : ℝ) (H : RateThreshold m), 0 ≤ C ∧
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (T : PacketTest F n b W),
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
          ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
          ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → |z.im| ≤ 1 →
            H.Ready T.path z.re →
              let P := smallBasePres g (fastChartData A) ν hν
              let Q := fastPoleRatio g (fastExtension D)
              let θn := ∑ t, Q.numerator t (complexOrdinaryPart (T.input z)) *
                (P.pointAt j.val (T.input z)).1 t
              let θd := ∑ t, Q.denominator t (complexOrdinaryPart (T.input z)) *
                (P.pointAt j.val (T.input z)).1 t
              let θnr := ∑ t, Q.numerator t (complexOrdinaryPart (T.input (z.re : ℂ))) *
                (P.pointAt j.val (T.input (z.re : ℂ))).1 t
              let θdr := ∑ t, Q.denominator t (complexOrdinaryPart (T.input (z.re : ℂ))) *
                (P.pointAt j.val (T.input (z.re : ℂ))).1 t
              ‖(1 + θn) / (1 + θd) - (1 + θnr) / (1 + θdr)‖ ≤ C * (M + 1) * |z.im| := by
  classical
  obtain ⟨C0, Hcol, hC0, hHcol, hcol⟩ := correction_column_bound g G κ M pw εm
  have hWfast : 2 + fastExtraWeight g ≤ W.minimumSideWeight := by
    linarith [smallSlopeWeight_nonneg g, hW]
  obtain ⟨Hcplx, hHcplx, hcplx⟩ := RatioCorrections.corrections_small g κ.radius κ.radius_pos
    κ.ball_inside W hWfast M pw εm ((1 : ℝ) / 8) (by norm_num)
  obtain ⟨Hreal, hHreal, hreal⟩ := real_correction_small g G κ ν hν j hj hjk W hW M pw εm
  let H := thresholdJoin (thresholdJoin Hcol Hcplx) Hreal
  have hH : ∀ e ∈ H.comparisons, ChartComparison e :=
    thresholdJoin_comparisons (thresholdJoin_comparisons hHcol hHcplx) hHreal
  let C : ℝ := C0 * ((8 : ℝ) / 7 + 72 / 49)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, H, hC, hH, ?_⟩
  intro T hT hrooms sign z hz hv hready
  dsimp only
  have hsplit := ready_thresholdJoin.mp hready
  have hsplit' := ready_thresholdJoin.mp hsplit.1
  have hside : 2 + fastExtraWeight g ≤ T.geometry.sideWeight :=
    hWfast.trans T.side_weight_guard
  have hTdom := hT.mono (box_subset_restrict_domain g G κ)
  let Pfast := fastBasePres g (fastChartData A) (fastOmega_pos S) 1 (by norm_num)
  let Ps := smallBasePres g (fastChartData A) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  have hnum (t : Fin (Fintype.card (FastSlotIndex g))) (w : ComplexSpace n) :
      Q.numerator t w = fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 := by
    simp [Q, fastPoleRatio]
  have hden (t : Fin (Fintype.card (FastSlotIndex g))) (w : ComplexSpace n) :
      Q.denominator t w = fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 := by
    have hother : otherMixedClock (0 : Fin 2) = 1 := by simp [otherMixedClock]
    simp [Q, fastPoleRatio, hother]
  have hbridge (c : Fin 2) (x : ComplexSpace (n + k)) :
      ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (Ps.pointAt j.val x).1 t =
        ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (Pfast.pointAt j.val x).1 t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    exact RatioCorrections.small_correction_coord_eq g (fastChartData A) ν hν c j.val x t
  have hcolc (c : Fin 2) :
      ‖(∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (Pfast.pointAt j.val (T.input z)).1 t) -
          (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
            (Pfast.pointAt j.val (T.input (z.re : ℂ))).1 t)‖ ≤
        C0 * (M + 1) * |z.im| := by
    have hbound := hcol T hT hrooms hside sign j z hj hz hv hsplit'.1 c
    simpa only [Pfast] using hbound
  set θn : ℂ := ∑ t, Q.numerator t (complexOrdinaryPart (T.input z)) *
    (Ps.pointAt j.val (T.input z)).1 t
  set θd : ℂ := ∑ t, Q.denominator t (complexOrdinaryPart (T.input z)) *
    (Ps.pointAt j.val (T.input z)).1 t
  set θnr : ℂ := ∑ t, Q.numerator t (complexOrdinaryPart (T.input (z.re : ℂ))) *
    (Ps.pointAt j.val (T.input (z.re : ℂ))).1 t
  set θdr : ℂ := ∑ t, Q.denominator t (complexOrdinaryPart (T.input (z.re : ℂ))) *
    (Ps.pointAt j.val (T.input (z.re : ℂ))).1 t
  have hθnFast : θn = ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
      (Pfast.pointAt j.val (T.input z)).1 t := by
    unfold θn
    rw [← hbridge 0 (T.input z)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hnum]
  have hθnrFast : θnr = ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
      (Pfast.pointAt j.val (T.input (z.re : ℂ))).1 t := by
    unfold θnr
    rw [← hbridge 0 (T.input (z.re : ℂ))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hnum]
  have hθdFast : θd = ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
      (Pfast.pointAt j.val (T.input z)).1 t := by
    unfold θd
    rw [← hbridge 1 (T.input z)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hden]
  have hθdrFast : θdr = ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
      (Pfast.pointAt j.val (T.input (z.re : ℂ))).1 t := by
    unfold θdr
    rw [← hbridge 1 (T.input (z.re : ℂ))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hden]
  have hΔn : ‖θn - θnr‖ ≤ C0 * (M + 1) * |z.im| := by
    rw [hθnFast, hθnrFast]
    exact hcolc 0
  have hΔd : ‖θd - θdr‖ ≤ C0 * (M + 1) * |z.im| := by
    rw [hθdFast, hθdrFast]
    exact hcolc 1
  have hcplxPair := hcplx T hTdom sign j z hjk hz hsplit'.2 hrooms
  have hrealPair := hreal T hT sign z hz hsplit.2 hrooms
  have hθnSmall : ‖θn‖ ≤ (1 : ℝ) / 8 := by
    rw [hθnFast]
    simpa only [Pfast] using (hcplxPair 0).1
  have hθdSmall : ‖θd‖ ≤ (1 : ℝ) / 8 := by
    rw [hθdFast]
    simpa only [Pfast] using (hcplxPair 1).1
  have hθnrSmall : ‖θnr‖ ≤ (1 : ℝ) / 8 := by
    have hΘ := (hrealPair 0).1
    rw [show θnr = ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
        (Ps.pointAt j.val (T.input (z.re : ℂ))).1 t by
      unfold θnr
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hnum]]
    exact hΘ
  have hθdrSmall : ‖θdr‖ ≤ (1 : ℝ) / 8 := by
    have hΘ := (hrealPair 1).1
    rw [show θdr = ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
        (Ps.pointAt j.val (T.input (z.re : ℂ))).1 t by
      unfold θdr
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hden]]
    exact hΘ
  have hquot := quotient_close hθnSmall hθdSmall hθnrSmall hθdrSmall
  have hcomb : (8 : ℝ) / 7 * ‖θn - θnr‖ + 72 / 49 * ‖θd - θdr‖ ≤
      C * (M + 1) * |z.im| := by
    calc
      (8 : ℝ) / 7 * ‖θn - θnr‖ + 72 / 49 * ‖θd - θdr‖ ≤
          (8 : ℝ) / 7 * (C0 * (M + 1) * |z.im|) + 72 / 49 * (C0 * (M + 1) * |z.im|) :=
        add_le_add (mul_le_mul_of_nonneg_left hΔn (by norm_num))
          (mul_le_mul_of_nonneg_left hΔd (by norm_num))
      _ = C * (M + 1) * |z.im| := by dsimp [C]; ring
  exact hquot.trans hcomb

/-- Real detuning persists at small imaginary parts on the rooms of tests with the chart rooms: where a fixed multiple of the retained ratio has imaginary part below one, its real part is within any prescribed distance of the real sweep at the same column, beyond common thresholds. Source: `08-mixed.tex:129–140,631–634`; `02-flags.tex:858–865`. -/
theorem smallPreChart_pole_complex_shift {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m),
      g.leadingNode 0 < j →
        j ≤ g.ratioNode →
          ∀ (W : PacketRequest m n k b),
            2 + (fastExtraWeight g + smallSlopeWeight g) ≤ W.minimumSideWeight →
              ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (eta : ℝ),
                0 < eta →
                  ∃ (H : RateThreshold m),
                    (∀ e ∈ H.comparisons, ChartComparison e) ∧
                      ∀ (T : PacketTest F n b W),
                        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
                          ∀ (sign : Bool),
                            ∀ z ∈ (T.geometry.room sign j).domain,
                              T.ordinary.start < z.re → |z.im| < T.ordinary.halfWidth → H.Ready T.path z.re →
                                ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                                  ∀ (i : Fin (smallPoleLattices S ν).count),
                                    |(Complex.ofReal ((smallPoleLattices S ν).multiple i) *
                                              (fastPoleRatio g (fastExtension D)).value
                                                ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
                                                  (T.input z))).im| <
                                        1 →
                                      |(Complex.ofReal ((smallPoleLattices S ν).multiple i) *
                                                (fastPoleRatio g (fastExtension D)).value
                                                  ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
                                                    (T.input z))).re -
                                            (smallPoleLattices S ν).multiple i *
                                              ((fastPoleRatio g (fastExtension D)).value
                                                  ((smallBasePres g (fastChartData A) ν hν).pointAt j.val
                                                    (T.input (Complex.ofReal z.re)))).re| ≤
                                        eta := by
  classical
  intro ν hν j hlj hjk W hW M pw εm eta heta
  by_cases hM : M ≤ 0
  · refine ⟨⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    · intro T hT sign z hz _ _ _ _
      have hconst : T.geometry.constant ≤ M := hT.testControls.1
      exfalso
      linarith [T.geometry.constant_positive, hconst, hM]
  · have hMpos : 0 < M := lt_of_not_ge hM
    have hj0 : 0 < j.val := by
      have hlt : (g.leadingNode 0).val < j.val := Fin.lt_def.mp hlj
      omega
    obtain ⟨c₀u, hc₀u, hunitAll⟩ := smallRatioUnit_shape g G κ j hjk
    obtain ⟨Hushape, hHushape, hunitS⟩ := hunitAll W M pw εm (1 : ℝ) (by norm_num)
    obtain ⟨c₀, hc₀, Hphase, hHphase, hphase⟩ :=
      ratio_phase_small g G I κ ν hν j hlj hjk W hW M pw εm
    obtain ⟨c₀r, hc₀r, Hend, hHend, hend⟩ :=
      real_endpoint_factor g G κ ν hν j hj0 hjk W hW M pw εm
    obtain ⟨Cquot, Hquot, hCquot, hHquot, hquot⟩ :=
      quotient_column_bound g G κ ν hν j hj0 hjk W hW M pw εm
    obtain ⟨Hcorr, hHcorr, hcorr⟩ :=
      smallRatioCorrections_small g G I κ ν hν j hlj hjk W hW M pw εm ((1 : ℝ) / 8) (by norm_num)
    have hetaP : 0 < eta / 4 := by positivity
    have hetaU : 0 < eta * ((7 : ℝ) / 9) / 4 := by positivity
    have hetaS : 0 < eta * c₀r * ((7 : ℝ) / 9) / 4 := by positivity
    obtain ⟨Hpgap, hHpgap, hpgap⟩ :=
      ratio_phase_real_gap g G I κ ν hν j hlj hjk W hW M pw εm (eta / 4) hetaP
    obtain ⟨HunitGap, hHunitGap, hunitGap⟩ :=
      ratio_unit_real_gap g G I κ ν hν j hlj hjk W hW M pw εm (eta * ((7 : ℝ) / 9) / 4) hetaU
    obtain ⟨Hscale, hHscale, hscale⟩ :=
      ratio_scale_real_gap g G I κ ν hν j hlj hjk W hW M pw εm
        (eta * c₀r * ((7 : ℝ) / 9) / 4) hetaS
    let Krate : ℝ :=
      36 * Cquot * (M + 1) * Real.pi / (7 * c₀u * c₀ * eta)
    let floor : ℝ := M * max 1 Krate
    let Hfloor : RateThreshold m := ⟨[(RateExpression.logarithm g.ratioNode, floor)]⟩
    have hHfloor : ∀ e ∈ Hfloor.comparisons, ChartComparison e := by
      intro e he
      have he' : e = (RateExpression.logarithm g.ratioNode, floor) := by
        simpa [Hfloor] using he
      left
      exact ⟨g.ratioNode, congrArg Prod.fst he'⟩
    let H : RateThreshold m :=
      thresholdJoin Hfloor
        (thresholdJoin (thresholdJoin Hphase Hpgap)
          (thresholdJoin (thresholdJoin Hscale HunitGap)
            (thresholdJoin (thresholdJoin (thresholdJoin Hend Hquot) Hcorr) Hushape)))
    have hH : ∀ e ∈ H.comparisons, ChartComparison e :=
      thresholdJoin_comparisons hHfloor
        (thresholdJoin_comparisons (thresholdJoin_comparisons hHphase hHpgap)
          (thresholdJoin_comparisons (thresholdJoin_comparisons hHscale hHunitGap)
            (thresholdJoin_comparisons
              (thresholdJoin_comparisons (thresholdJoin_comparisons hHend hHquot) hHcorr)
              hHushape)))
    refine ⟨H, hH, ?_⟩
    intro T hT sign z hz _ _ hready hrooms i him
    have h0 := ready_thresholdJoin.mp hready
    have h1 := ready_thresholdJoin.mp h0.2
    have h1a := ready_thresholdJoin.mp h1.1
    have h2 := ready_thresholdJoin.mp h1.2
    have h2a := ready_thresholdJoin.mp h2.1
    have h3 := ready_thresholdJoin.mp h2.2
    have h3a := ready_thresholdJoin.mp h3.1
    have h3b := ready_thresholdJoin.mp h3a.1
    have hTdom := hT.mono (box_subset_restrict_domain g G κ)
    let P := smallBasePres g (fastChartData A) ν hν
    let Q := fastPoleRatio g (fastExtension D)
    set d : ℝ := (smallPoleLattices S ν).multiple i
    set zr : ℂ := (z.re : ℂ)
    set Z : ℂ := flagScales (fastExtension D) (T.input z) g.ratioNode
    set unit : ℂ := Q.unit (complexOrdinaryPart (T.input z))
    set θn : ℂ := ∑ t, Q.numerator t (complexOrdinaryPart (T.input z)) *
      (P.pointAt j.val (T.input z)).1 t
    set θd : ℂ := ∑ t, Q.denominator t (complexOrdinaryPart (T.input z)) *
      (P.pointAt j.val (T.input z)).1 t
    set φ : ℂ := (1 + θn) / (1 + θd)
    set U : ℂ := unit * φ
    set unitr : ℂ := Q.unit (complexOrdinaryPart (T.input zr))
    set θnr : ℂ := ∑ t, Q.numerator t (complexOrdinaryPart (T.input zr)) *
      (P.pointAt j.val (T.input zr)).1 t
    set θdr : ℂ := ∑ t, Q.denominator t (complexOrdinaryPart (T.input zr)) *
      (P.pointAt j.val (T.input zr)).1 t
    set φr : ℂ := (1 + θnr) / (1 + θdr)
    set Ur : ℂ := unitr * φr
    set Zr : ℂ := flagScales (fastExtension D) (T.input zr) g.ratioNode
    have hd : 1 ≤ d := by
      dsimp [d, smallPoleLattices]
      exact le_add_of_nonneg_left (Nat.cast_nonneg i.val)
    have hd0 : 0 ≤ d := by linarith
    have hpair := hcorr T hTdom sign z hz h3a.2 hrooms
    have hθn8 : ‖θn‖ ≤ (1 : ℝ) / 8 := by
      simpa only [θn, Q, P] using hpair.1.1
    have hθd8 : ‖θd‖ ≤ (1 : ℝ) / 8 := by
      simpa only [θd, Q, P] using hpair.2.1
    have hunitEq : unit =
        g.ratioUnit (fastExtension D) (complexOrdinaryPart (T.input z)) := by
      simp [unit, Q, fastPoleRatio]
    have hunitLe : ‖unit‖ ≤ c₀u⁻¹ := by
      rw [hunitEq]
      exact (hunitS T hTdom sign z hz h3.2).2.1
    have hbg : ∀ l, (T.geometry.determination sign j).background z l =
        (fastExtension D).background (T.ordinary.value z) l :=
      fun l => hrooms.1 sign j z hz l
    have hnot : ¬ P.Early j.val Q.inverseSlot :=
      inverse_not_early g ν hν (Fin.le_iff_val_le_val.mp hjk)
    have hslotNe : (P.pointAt j.val (T.input z)).1 Q.inverseSlot ≠ 0 := by
      have hslot : (P.pointAt j.val (T.input z)).1 Q.inverseSlot =
          P.argument Q.inverseSlot (T.input z) := by
        simp [FlagPresentation.pointAt, hnot]
      have hmul := inverse_argument_mul_scale g ν hν T hz hbg
      intro h0
      rw [hslot] at h0
      rw [h0, zero_mul] at hmul
      norm_num at hmul
    have hdenNe : 1 + θd ≠ 0 := by
      intro h
      have := one_add_norm_lower hθd8
      rw [h, norm_zero] at this
      norm_num at this
    have hreg : Q.Regular (P.pointAt j.val (T.input z)) := by
      refine ⟨hslotNe, ?_⟩
      simpa [θd, FlagPresentation.pointAt] using hdenNe
    have hval := pole_value_at_room g ν hν T hz hjk hbg hreg
    have hvalue : Q.value (P.pointAt j.val (T.input z)) = Z * U := by
      rw [mul_div_assoc] at hval
      simpa only [Z, unit, θn, θd, φ, U, Q, P] using hval
    have himZU : |((d : ℂ) * (Z * U)).im| < 1 := by
      rw [← hvalue]
      simpa only [d, Q, P] using him
    obtain ⟨hUlow, _, _, _, _, _, hZexp, hrest⟩ :=
      hphase T hT sign z hz h1a.1 hrooms
    obtain ⟨hheight, hhalf, hpsi, _⟩ := hrest d hd himZU
    have hphaseIneq : |((d : ℂ) * (Z * U)).re - d * ‖Z‖ * ‖U‖| ≤ eta / 4 := by
      have hfun := hpgap T hT sign z hz h1a.2 hrooms
      simpa only [Z, unit, θn, θd, φ, U] using hfun d hd himZU
    have hunitIneq : d * ‖Z‖ *
        ‖unit - Q.unit (complexOrdinaryPart (T.input zr))‖ ≤
          eta * ((7 : ℝ) / 9) / 4 := by
      have hfun := hunitGap T hT sign z hz h2a.2 hrooms
      simpa only [Z, unit, θn, θd, φ, U, zr] using hfun d hd himZU
    have hscaleIneq : d * |‖Z‖ - ‖Complex.exp (gluedLog T sign g.ratioNode zr)‖| ≤
        eta * c₀r * ((7 : ℝ) / 9) / 4 := by
      have hfun := hscale T hT sign z hz h2a.1 hrooms
      simpa only [Z, unit, θn, θd, φ, U, zr] using hfun d hd himZU
    obtain ⟨hvalueR, hZrCast, hZrRe, hZrIm, hθnr8, _, hθdr8, _, _, _, _, _, hUrRe, hUrIm, _,
        hUrUp⟩ := hend T hT sign z hz h3b.1 hrooms
    have hconst : T.geometry.constant ≤ M := hT.testControls.1
    have hstart : (T.geometry.room sign j).start < z.re := hz.1
    have hfloorPos : 0 < floor := by
      dsimp [floor]
      exact mul_pos hMpos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _))
    have hL : floor ≤ T.path.referenceLog g.ratioNode z.re := by
      have h := h0.1 (RateExpression.logarithm g.ratioNode, floor) (by simp [Hfloor])
      change floor ≤ T.path.referenceLog g.ratioNode z.re at h
      exact h
    have hrateFloor : floor / M ≤ T.path.rate g.ratioNode z.re := by
      have hlow := (T.geometry.real_rate_bounds sign j g.ratioNode z.re hstart).1
      have hdiv : floor / M ≤ T.path.referenceLog g.ratioNode z.re / T.geometry.constant :=
        div_le_div₀ (hfloorPos.le.trans hL) hL T.geometry.constant_positive hconst
      exact hdiv.trans hlow
    have hfloorDiv : floor / M = max (1 : ℝ) Krate := by
      dsimp [floor]
      exact mul_div_cancel_left₀ _ hMpos.ne'
    have hmaxRate : max (1 : ℝ) Krate ≤ T.path.rate g.ratioNode z.re := by
      rw [← hfloorDiv]
      exact hrateFloor
    have hrateGe1 : (1 : ℝ) ≤ T.path.rate g.ratioNode z.re :=
      (le_max_left _ _).trans hmaxRate
    have hrateGeK : Krate ≤ T.path.rate g.ratioNode z.re :=
      (le_max_right _ _).trans hmaxRate
    set rate : ℝ := T.path.rate g.ratioNode z.re
    have hratePos : 0 < rate := lt_of_lt_of_le (by norm_num) hrateGe1
    have hheightLt : |z.im| * rate < 1 := by
      calc
        |z.im| * rate ≤ 2 * |Complex.arg Z + Complex.arg U| := by
          simpa only [rate] using hheight
        _ < 2 * ((1 : ℝ) / 2) := mul_lt_mul_of_pos_left hhalf (by norm_num)
        _ = 1 := by norm_num
    have hv1 : |z.im| ≤ 1 := by
      have himLt : |z.im| < 1 / rate := (lt_div_iff₀ hratePos).mpr hheightLt
      have hinv : 1 / rate ≤ 1 := (div_le_one hratePos).mpr hrateGe1
      exact le_of_lt (himLt.trans_le hinv)
    have hΔφ : ‖φ - φr‖ ≤ Cquot * (M + 1) * |z.im| := by
      have hraw := hquot T hT hrooms sign z hz hv1 h3b.2
      simpa only [P, Q, θn, θd, θnr, θdr, φ, φr] using hraw
    have hZrIm0 : Zr.im = 0 := by simpa only [Zr] using hZrIm
    have hUrIm0 : Ur.im = 0 := by simpa only [Ur] using hUrIm
    have hZrRe0 : 0 < Zr.re := by simpa only [Zr] using hZrRe
    have hUrRe0 : 0 < Ur.re := by simpa only [Ur] using hUrRe
    have hreProd : (Zr * Ur).re = ‖Zr‖ * ‖Ur‖ := by
      rw [Complex.mul_re, hZrIm0, hUrIm0, mul_zero, sub_zero]
      have hZrN : ‖Zr‖ = Zr.re := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hZrIm0]
        have hsq : (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [hsq, add_zero, Real.sqrt_sq hZrRe0.le]
      have hUrN : ‖Ur‖ = Ur.re := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hUrIm0]
        have hsq : (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [hsq, add_zero, Real.sqrt_sq hUrRe0.le]
      rw [hZrN, hUrN]
    have hZrMod : ‖Zr‖ = ‖Complex.exp (gluedLog T sign g.ratioNode zr)‖ := by
      have hcast : Zr = (‖Complex.exp (gluedLog T sign g.ratioNode zr)‖ : ℂ) := by
        simpa only [Zr, zr] using hZrCast
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hφr : ‖φr‖ ≤ (9 : ℝ) / 7 := by
      have hlowD : (7 : ℝ) / 8 ≤ ‖1 + θdr‖ := one_add_norm_lower hθdr8
      have hupN : ‖1 + θnr‖ ≤ (9 : ℝ) / 8 := one_add_norm_upper hθnr8
      calc
        ‖φr‖ = ‖(1 + θnr) / (1 + θdr)‖ := by rfl
        _ = ‖1 + θnr‖ / ‖1 + θdr‖ := by rw [norm_div]
        _ ≤ ((9 : ℝ) / 8) / ‖1 + θdr‖ :=
          div_le_div_of_nonneg_right hupN (norm_nonneg _)
        _ ≤ ((9 : ℝ) / 8) / ((7 : ℝ) / 8) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlowD
        _ = (9 : ℝ) / 7 := by norm_num
    have hdiff : U - Ur = unit * (φ - φr) + (unit - unitr) * φr := by
      rw [show U = unit * φ from rfl, show Ur = unitr * φr from rfl]
      ring
    have hnormDiff : ‖U - Ur‖ ≤ ‖unit‖ * ‖φ - φr‖ + ‖φr‖ * ‖unit - unitr‖ := by
      rw [hdiff]
      calc
        ‖unit * (φ - φr) + (unit - unitr) * φr‖ ≤
            ‖unit * (φ - φr)‖ + ‖(unit - unitr) * φr‖ := norm_add_le _ _
        _ = ‖unit‖ * ‖φ - φr‖ + ‖unit - unitr‖ * ‖φr‖ := by rw [norm_mul, norm_mul]
        _ = ‖unit‖ * ‖φ - φr‖ + ‖φr‖ * ‖unit - unitr‖ := by ring
    have hunitSame : unitr = Q.unit (complexOrdinaryPart (T.input zr)) := rfl
    have htermB : d * ‖Z‖ * ‖φr‖ * ‖unit - unitr‖ ≤ eta / 4 := by
      have hle : d * ‖Z‖ * ‖unit - unitr‖ ≤ eta * ((7 : ℝ) / 9) / 4 := by
        simpa only [hunitSame] using hunitIneq
      calc
        d * ‖Z‖ * ‖φr‖ * ‖unit - unitr‖ = ‖φr‖ * (d * ‖Z‖ * ‖unit - unitr‖) := by ring
        _ ≤ ((9 : ℝ) / 7) * (eta * ((7 : ℝ) / 9) / 4) :=
          mul_le_mul hφr hle (mul_nonneg (mul_nonneg hd0 (norm_nonneg _)) (norm_nonneg _))
            (by norm_num)
        _ = eta / 4 := by ring
    have htermC : d * ‖Ur‖ * |‖Z‖ - ‖Zr‖| ≤ eta / 4 := by
      have hmod : |‖Z‖ - ‖Zr‖| =
          |‖Z‖ - ‖Complex.exp (gluedLog T sign g.ratioNode zr)‖| := by
        rw [hZrMod]
      rw [hmod]
      calc
        d * ‖Ur‖ * |‖Z‖ - ‖Complex.exp (gluedLog T sign g.ratioNode zr)‖| =
            ‖Ur‖ * (d * |‖Z‖ - ‖Complex.exp (gluedLog T sign g.ratioNode zr)‖|) := by ring
        _ ≤ (c₀r⁻¹ * ((9 : ℝ) / 7)) *
            (d * |‖Z‖ - ‖Complex.exp (gluedLog T sign g.ratioNode zr)‖|) := by
          refine mul_le_mul_of_nonneg_right hUrUp ?_
          exact mul_nonneg hd0 (abs_nonneg _)
        _ ≤ (c₀r⁻¹ * ((9 : ℝ) / 7)) * (eta * c₀r * ((7 : ℝ) / 9) / 4) :=
          mul_le_mul_of_nonneg_left hscaleIneq (by positivity)
        _ = eta / 4 := by
          rw [inv_eq_one_div]
          field_simp [hc₀r.ne']
    have htermA : d * ‖Z‖ * ‖unit‖ * ‖φ - φr‖ ≤ eta / 4 := by
      by_cases hC0 : Cquot = 0
      · have hzero : ‖φ - φr‖ = 0 := by
          have hle : ‖φ - φr‖ ≤ 0 := by simpa [hC0] using hΔφ
          exact le_antisymm hle (norm_nonneg _)
        rw [hzero, mul_zero]
        positivity
      · have hCpos : 0 < Cquot := lt_of_le_of_ne hCquot (Ne.symm hC0)
        have hKpos : 0 < Krate := by
          dsimp [Krate]
          positivity
        have hUpos : 0 < ‖U‖ :=
          lt_of_lt_of_le (mul_pos hc₀ (by norm_num : (0 : ℝ) < 7 / 9)) hUlow
        have hZpos : 0 < ‖Z‖ :=
          lt_of_lt_of_le (Real.exp_pos _) hZexp
        have hdenPos : 0 < d * ‖Z‖ * ‖U‖ := by positivity
        have hprodLt : |z.im| * rate < Real.pi / (d * ‖Z‖ * ‖U‖) := by
          calc
            |z.im| * rate ≤ 2 * |Complex.arg Z + Complex.arg U| := by
              simpa only [rate] using hheight
            _ < 2 * (Real.pi / (2 * (d * ‖Z‖ * ‖U‖))) :=
              mul_lt_mul_of_pos_left hpsi (by norm_num)
            _ = Real.pi / (d * ‖Z‖ * ‖U‖) := by
              rw [mul_div_assoc']
              rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
        have hDZlt : d * ‖Z‖ * |z.im| < Real.pi / (‖U‖ * rate) := by
          have hdpos : 0 < d := by linarith
          have hstep : |z.im| < (Real.pi / (d * ‖Z‖ * ‖U‖)) / rate :=
            (lt_div_iff₀ hratePos).mpr hprodLt
          have hmul := mul_lt_mul_of_pos_left hstep (mul_pos hdpos hZpos)
          have hc : d * ‖Z‖ ≠ 0 := mul_ne_zero hdpos.ne' hZpos.ne'
          have hRHS : (d * ‖Z‖) * ((Real.pi / (d * ‖Z‖ * ‖U‖)) / rate) =
              Real.pi / (‖U‖ * rate) := by
            calc
              (d * ‖Z‖) * ((Real.pi / (d * ‖Z‖ * ‖U‖)) / rate) =
                  (d * ‖Z‖) * (Real.pi / (d * ‖Z‖ * ‖U‖)) / rate := by rw [mul_div_assoc']
              _ = (d * ‖Z‖) * Real.pi / (d * ‖Z‖ * ‖U‖) / rate := by rw [← mul_div_assoc]
              _ = Real.pi / ‖U‖ / rate := by rw [mul_div_mul_left _ _ hc]
              _ = Real.pi / (‖U‖ * rate) := by rw [div_div]
          exact hmul.trans_eq hRHS
        have hloose : Real.pi / (‖U‖ * rate) ≤
            (9 : ℝ) * Real.pi / (7 * c₀ * rate) := by
          have hdenU : 0 < ‖U‖ * rate := mul_pos hUpos hratePos
          have hdenC : 0 < (c₀ * ((7 : ℝ) / 9)) * rate :=
            mul_pos (mul_pos hc₀ (by norm_num)) hratePos
          have hcmp : Real.pi / (‖U‖ * rate) ≤
              Real.pi / ((c₀ * ((7 : ℝ) / 9)) * rate) :=
            div_le_div_of_nonneg_left Real.pi_nonneg hdenC
              (mul_le_mul_of_nonneg_right hUlow hratePos.le)
          refine hcmp.trans_eq ?_
          have hdenEq : (c₀ * ((7 : ℝ) / 9)) * rate = (7 * c₀ * rate) / 9 := by ring
          rw [hdenEq, div_div_eq_mul_div]
          ring
        have hDZloose : d * ‖Z‖ * |z.im| < (9 : ℝ) * Real.pi / (7 * c₀ * rate) :=
          hDZlt.trans_le hloose
        have hcoef : 0 < c₀u⁻¹ * Cquot * (M + 1) := by positivity
        have hmain : d * ‖Z‖ * ‖unit‖ * ‖φ - φr‖ <
            (c₀u⁻¹ * Cquot * (M + 1)) * ((9 : ℝ) * Real.pi / (7 * c₀ * rate)) := by
          have hφle : ‖φ - φr‖ ≤ Cquot * (M + 1) * |z.im| := hΔφ
          have hunitMul : ‖unit‖ * ‖φ - φr‖ ≤ c₀u⁻¹ * (Cquot * (M + 1) * |z.im|) :=
            mul_le_mul hunitLe hφle (norm_nonneg _) (inv_nonneg.mpr hc₀u.le)
          have hscaled : d * ‖Z‖ * (‖unit‖ * ‖φ - φr‖) ≤
              d * ‖Z‖ * (c₀u⁻¹ * (Cquot * (M + 1) * |z.im|)) :=
            mul_le_mul_of_nonneg_left hunitMul (mul_nonneg hd0 hZpos.le)
          have hre : d * ‖Z‖ * ‖unit‖ * ‖φ - φr‖ =
              d * ‖Z‖ * (‖unit‖ * ‖φ - φr‖) := by ring
          have hright : d * ‖Z‖ * (c₀u⁻¹ * (Cquot * (M + 1) * |z.im|)) =
              (c₀u⁻¹ * Cquot * (M + 1)) * (d * ‖Z‖ * |z.im|) := by ring
          rw [hre]
          refine (hscaled.trans_eq hright).trans_lt ?_
          exact mul_lt_mul_of_pos_left hDZloose hcoef
        have htarget : (c₀u⁻¹ * Cquot * (M + 1)) * ((9 : ℝ) * Real.pi / (7 * c₀ * rate)) ≤
            eta / 4 := by
          have hrateInv : (9 : ℝ) * Real.pi / (7 * c₀ * rate) ≤
              (9 : ℝ) * Real.pi / (7 * c₀ * Krate) := by
            have hdenK : 0 < 7 * c₀ * Krate := by positivity
            have hdenR : 0 < 7 * c₀ * rate := by positivity
            exact div_le_div_of_nonneg_left (by positivity) hdenK
              (mul_le_mul_of_nonneg_left hrateGeK (by positivity))
          have hstep := mul_le_mul_of_nonneg_left hrateInv hcoef.le
          refine hstep.trans_eq ?_
          dsimp [Krate]
          rw [inv_eq_one_div]
          field_simp [hc₀u.ne', hc₀.ne', heta.ne', hCpos.ne', hMpos.ne', Real.pi_ne_zero]
          ring
        exact le_of_lt (hmain.trans_le htarget)
    have hsplitU : d * ‖Z‖ * |‖U‖ - ‖Ur‖| ≤
        d * ‖Z‖ * ‖unit‖ * ‖φ - φr‖ + d * ‖Z‖ * ‖φr‖ * ‖unit - unitr‖ := by
      have habs : |‖U‖ - ‖Ur‖| ≤ ‖U - Ur‖ := by
        refine abs_le.mpr ⟨?_, norm_sub_norm_le U Ur⟩
        have hrev : ‖Ur - U‖ = ‖U - Ur‖ := norm_sub_rev Ur U
        linarith [norm_sub_norm_le Ur U, hrev]
      have hmul := mul_le_mul_of_nonneg_left habs (mul_nonneg hd0 (norm_nonneg Z))
      have hgrow := mul_le_mul_of_nonneg_left hnormDiff (mul_nonneg hd0 (norm_nonneg Z))
      calc
        d * ‖Z‖ * |‖U‖ - ‖Ur‖| = (d * ‖Z‖) * |‖U‖ - ‖Ur‖| := by ring
        _ ≤ (d * ‖Z‖) * ‖U - Ur‖ := hmul
        _ ≤ (d * ‖Z‖) * (‖unit‖ * ‖φ - φr‖ + ‖φr‖ * ‖unit - unitr‖) := hgrow
        _ = d * ‖Z‖ * ‖unit‖ * ‖φ - φr‖ + d * ‖Z‖ * ‖φr‖ * ‖unit - unitr‖ := by ring
    have hprod : |d * ‖Z‖ * ‖U‖ - d * ‖Zr‖ * ‖Ur‖| ≤
        d * ‖Z‖ * |‖U‖ - ‖Ur‖| + d * ‖Ur‖ * |‖Z‖ - ‖Zr‖| := by
      have hraw := real_product_gap (d := d) (A := ‖Z‖) (B := ‖U‖) (C := ‖Zr‖) (E := ‖Ur‖) hd0
      simpa only [abs_of_nonneg (norm_nonneg Z), abs_of_nonneg (norm_nonneg Ur)] using hraw
    have hsecond : |d * ‖Z‖ * ‖U‖ - d * ‖Zr‖ * ‖Ur‖| ≤ eta / 4 + eta / 4 + eta / 4 := by
      calc
        |d * ‖Z‖ * ‖U‖ - d * ‖Zr‖ * ‖Ur‖| ≤
            d * ‖Z‖ * |‖U‖ - ‖Ur‖| + d * ‖Ur‖ * |‖Z‖ - ‖Zr‖| := hprod
        _ ≤ (d * ‖Z‖ * ‖unit‖ * ‖φ - φr‖ + d * ‖Z‖ * ‖φr‖ * ‖unit - unitr‖) +
            d * ‖Ur‖ * |‖Z‖ - ‖Zr‖| := by linarith [hsplitU]
        _ ≤ eta / 4 + eta / 4 + eta / 4 := by linarith [htermA, htermB, htermC]
    have hrealEq : d * (Zr * Ur).re = d * ‖Zr‖ * ‖Ur‖ := by
      rw [hreProd, mul_assoc]
    calc
      |((d : ℂ) * Q.value (P.pointAt j.val (T.input z))).re -
          d * (Q.value (P.pointAt j.val (T.input zr))).re| =
          |((d : ℂ) * (Z * U)).re - d * (Zr * Ur).re| := by
        rw [hvalue, hvalueR]
      _ = |((d : ℂ) * (Z * U)).re - d * ‖Zr‖ * ‖Ur‖| := by rw [hrealEq]
      _ ≤ |((d : ℂ) * (Z * U)).re - d * ‖Z‖ * ‖U‖| +
          |d * ‖Z‖ * ‖U‖ - d * ‖Zr‖ * ‖Ur‖| := by
        have hsub : ((d : ℂ) * (Z * U)).re - d * ‖Zr‖ * ‖Ur‖ =
            (((d : ℂ) * (Z * U)).re - d * ‖Z‖ * ‖U‖) +
              (d * ‖Z‖ * ‖U‖ - d * ‖Zr‖ * ‖Ur‖) := by ring
        rw [hsub]
        exact abs_add_le _ _
      _ ≤ eta / 4 + (eta / 4 + eta / 4 + eta / 4) := add_le_add hphaseIneq hsecond
      _ = eta := by ring

end Hilbert16.MixedLayers
