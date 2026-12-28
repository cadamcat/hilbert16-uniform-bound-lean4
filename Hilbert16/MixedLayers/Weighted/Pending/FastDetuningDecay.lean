import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-! ## Elementary facts used by the damping decay -/

/-- The first index of a positive multiple of a primary clock row is the clock's leading node. -/
private theorem flagFirstIndex_smul_clockRow {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) {ω : ℝ} (hω : 0 < ω) :
    flagFirstIndex (ω • g.clockRow c) = (g.leadingNode c).val := by
  classical
  have hne : (ω • g.clockRow c) (g.leadingNode c) ≠ 0 := by
    rw [Pi.smul_apply, smul_eq_mul]
    exact ne_of_gt (mul_pos hω (g.leading_pos c))
  have hex : ∃ l : ℕ, ∃ hl : l < m, (ω • g.clockRow c) ⟨l, hl⟩ ≠ 0 :=
    ⟨(g.leadingNode c).val, (g.leadingNode c).isLt, hne⟩
  rw [flagFirstIndex, dif_pos hex]
  refine Nat.le_antisymm (Nat.find_min' hex ⟨(g.leadingNode c).isLt, hne⟩) ?_
  by_contra hcon
  have hcon' : Nat.find hex < (g.leadingNode c).val := Nat.lt_of_not_le hcon
  obtain ⟨hlt, hz⟩ := Nat.find_spec hex
  refine hz ?_
  have hb : g.clockRow c ⟨Nat.find hex, hlt⟩ = 0 := g.leading_before c ⟨Nat.find hex, hlt⟩ hcon'
  rw [Pi.smul_apply, smul_eq_mul, hb, mul_zero]

/-- The norm of a shift monomial from node zero on, in terms of the real parts of the scales. -/
private theorem norm_flagShiftFrom_zero (E : FlagChartExtension D) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    ‖flagShiftFrom E 0 ν x‖ = Real.exp (-(∑ l : Fin m, ν l * (flagScales E x l).re)) := by
  rw [flagShiftFrom, Complex.norm_exp]
  have h1 : (∑ l : Fin m, if (0 : ℕ) ≤ l.val then ((ν l : ℂ) * flagScales E x l) else 0)
      = ∑ l : Fin m, (ν l : ℂ) * flagScales E x l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    simp
  rw [Complex.neg_re, h1, Complex.re_sum]
  apply congrArg Real.exp
  rw [neg_inj]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The side weight needed by the damping slot is at most the extra weight of the presentation. -/
private theorem le_fastExtraWeight {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) :
    4 * ∑ l : Fin m, |if l = g.leadingNode (otherMixedClock 1) then 0
        else g.clockRow (otherMixedClock 1) l /
          g.clockRow (otherMixedClock 1) (g.leadingNode (otherMixedClock 1))| ≤ fastExtraWeight g := by
  classical
  let s₀ : FastSlotIndex g := ⟨.shift, by simp [FastSlot.Valid]⟩
  have hterm : ∀ l l' : Fin m,
      |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1 l'|
        = |g.clockRow (otherMixedClock 1) l| / |g.clockRow (otherMixedClock 1) l'| := by
    intro l l'
    have hs : fastSlotExponent g (fastOmega S : ℝ) 1 s₀.1
        = (fastOmega S : ℝ) • g.clockRow (otherMixedClock 1) := by
      simp [s₀, fastSlotExponent]
    rw [hs, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul,
      abs_of_pos (fastOmega_pos S)]
    exact mul_div_mul_left _ _ (fastOmega_pos S).ne'
  have hA : ∑ l : Fin m, |if l = g.leadingNode (otherMixedClock 1) then 0
        else g.clockRow (otherMixedClock 1) l /
          g.clockRow (otherMixedClock 1) (g.leadingNode (otherMixedClock 1))|
      ≤ ∑ l : Fin m, |g.clockRow (otherMixedClock 1) l| /
          |g.clockRow (otherMixedClock 1) (g.leadingNode (otherMixedClock 1))| := by
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases h : l = g.leadingNode (otherMixedClock 1)
    · simp only [h, if_true, abs_zero]
      exact div_nonneg (abs_nonneg (g.clockRow (otherMixedClock 1) (g.leadingNode (otherMixedClock 1))))
        (abs_nonneg _)
    · rw [if_neg h, abs_div]
  have hB : ∑ l : Fin m, |g.clockRow (otherMixedClock 1) l| /
          |g.clockRow (otherMixedClock 1) (g.leadingNode (otherMixedClock 1))|
      ≤ ∑ l : Fin m, ∑ l' : Fin m, |g.clockRow (otherMixedClock 1) l| /
          |g.clockRow (otherMixedClock 1) l'| := by
    refine Finset.sum_le_sum fun l _ => ?_
    exact Finset.single_le_sum
      (f := fun l' : Fin m => |g.clockRow (otherMixedClock 1) l| /
        |g.clockRow (otherMixedClock 1) l'|)
      (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ _)
  have hC : ∑ l : Fin m, ∑ l' : Fin m, |g.clockRow (otherMixedClock 1) l| /
          |g.clockRow (otherMixedClock 1) l'|
      ≤ ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
    have hnn : ∀ s ∈ (Finset.univ : Finset (FastSlotIndex g)),
        0 ≤ ∑ l : Fin m, ∑ l' : Fin m, |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
      intro s _
      positivity
    have hsingle := Finset.single_le_sum
      (f := fun s : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|) hnn (Finset.mem_univ s₀)
    refine (le_of_eq ?_).trans hsingle
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun l' _ => ?_
    exact (hterm l l').symm
  have hmain : ∑ l : Fin m, |if l = g.leadingNode (otherMixedClock 1) then 0
        else g.clockRow (otherMixedClock 1) l /
          g.clockRow (otherMixedClock 1) (g.leadingNode (otherMixedClock 1))|
      ≤ ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := hA.trans (hB.trans hC)
  have hmul := mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ 4)
  unfold fastExtraWeight
  simpa [mul_assoc] using hmul

/-- The clocks of the fast chart data are bounded by a constant on the input box. -/
private theorem exists_clock_value_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (c : Fin 2) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ w ∈ κ.box, ‖((fastChartData A).clock c).value w‖ ≤ Kc := by
  classical
  have hball : Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) ⊆
      ((fastChartData A).clock c).domain := by
    refine (fun w hw => ?_)
    rw [Metric.mem_closedBall] at hw
    have hw4 : w ∈ Metric.ball (fun j => (b j : ℂ)) (4 * κ.radius) := by
      rw [Metric.mem_ball]; linarith [κ.radius_pos]
    have hdom : w ∈ (fastChartData A).ordinaryDomain := κ.ball_inside hw4
    have hmem := hdom
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hmem
    fin_cases c
    · exact hmem.1.1.2
    · exact hmem.1.2
  have hcont : ContinuousOn (fun w => ((fastChartData A).clock c).value w)
      (Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius)) := by
    intro w hw
    exact (((fastChartData A).clock c).analytic w (hball hw)).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall (fun j => (b j : ℂ)) (2 * κ.radius)).exists_bound_of_continuousOn
    hcont
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro w hwbox
  refine (hK w ?_).trans (le_max_left _ _)
  have hb : w ∈ Metric.ball (fun j => (b j : ℂ)) (κ.radius / 2) := κ.box_inner hwbox
  rw [Metric.mem_ball] at hb
  rw [Metric.mem_closedBall]
  linarith [κ.radius_pos]

/-- At bands up to the other clock's leading node, the damping argument at the evaluated room points of controlled
tests decays like the exponential of a fixed multiple of the real part of that node's scale, beyond common thresholds.
Source: `08-mixed.tex:438–517,1009–1032`. -/
theorem fastPreChart_detuning_decay {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m), j ≤ g.leadingNode (otherMixedClock 1) →
      ∀ (W : PacketRequest m n k b), 2 + fastExtraWeight g ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus),
          ∃ (c₀ Kd : ℝ) (H : RateThreshold m), 0 < c₀ ∧ (∀ e ∈ H.comparisons, ChartComparison e) ∧
            ∀ T : PacketTest F n b W,
              ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
                ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                  ∀ (sign : Bool) (z : ℂ), z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
                    fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j.val (T.input z) ≤
                      Real.exp (Kd - c₀ *
                        ((T.geometry.determination sign j).scale (g.leadingNode (otherMixedClock 1)) z).re) := by
  intro ν hν j hj W hW M pw εm
  classical
  have hextra := le_fastExtraWeight (S := S) (C := C) (D := D) (b := b) (F := F) (n := n) (k := k) g
  set cc : Fin 2 := otherMixedClock 1 with hcc
  set ii : Fin m := g.leadingNode cc with hii
  let ω : ℝ := (fastOmega S : ℝ)
  have hω : 0 < ω := fastOmega_pos S
  let Y : MixedChartData A (fastExtension D) := fastChartData A
  let s : FastSlotIndex g := ⟨.shift, by simp [FastSlot.Valid]⟩
  let t : Fin (Fintype.card (FastSlotIndex g)) := fastSlotEquiv g s
  let P : FlagPresentation (fastExtension D) := fastBasePres g Y (fastOmega_pos S) ν hν
  have hci : 0 < g.clockRow cc ii := g.leading_pos cc
  have hlow : ∀ l, l < ii → g.clockRow cc l = 0 := fun l hl => g.leading_before cc l hl
  have hfirst : flagFirstIndex (ω • g.clockRow cc) = ii.val :=
    flagFirstIndex_smul_clockRow g cc hω
  obtain ⟨H, hH, hmain⟩ := chart_primary_dominance_of_start (m := m) (n := n) (k := k) (F := F) (b := b) (C := D)
    (g.clockRow cc) ii hci hlow M pw εm
  obtain ⟨Kc, hKc0, hKc⟩ := exists_clock_value_bound (S := S) (C := C) (D := D) (b := b) (F := F)
    (n := n) (k := k) g Φ κ cc
  refine ⟨ω * g.clockRow cc ii / 2, ω * Kc, H, ?_, hH, ?_⟩
  · exact div_pos (mul_pos hω hci) two_pos
  intro T hctrl hrooms sign z hz hready
  have htc : TestControls M pw εm T := hctrl.testControls
  obtain ⟨hconst, hbuf, hpoly, herr⟩ := htc
  have hbox : T.ordinary.value z ∈ κ.box := hctrl.1 sign j z hz
  -- the side weight of the damping row
  have hside : 2 + 4 * ∑ l : Fin m, |if l = ii then 0 else g.clockRow cc l / g.clockRow cc ii| ≤
      T.geometry.sideWeight := by
    have h2 : 2 + fastExtraWeight g ≤ T.geometry.sideWeight := hW.trans T.side_weight_guard
    have h3 : 4 * ∑ l : Fin m, |if l = ii then 0 else g.clockRow cc l / g.clockRow cc ii| ≤
        fastExtraWeight g := hextra
    linarith
  have hdom := hmain ((fastExtension D).restrict κ.radius κ.radius_pos) T hrooms hside hconst hbuf hpoly
    herr sign j z hj hz hready
  -- the exponent of the damping slot
  have hexp : P.exponent t = ω • g.clockRow cc := by
    change fastSlotExponent g ω ν ((fastSlotEquiv g).symm t).1 = ω • g.clockRow cc
    have hs : (fastSlotEquiv g).symm t = s := by simp [t]
    rw [hs, hcc]
    simp [s, fastSlotExponent]
  have hfirstP : flagFirstIndex (P.exponent t) = ii.val := by
    rw [hexp]
    exact hfirst
  have hnotEarly : ¬ P.Early j.val t := by
    have h1 : ii.val ≤ flagFirstIndex (P.exponent t) := by rw [hfirstP]
    have h2 : j.val ≤ ii.val := hj
    simp only [FlagPresentation.Early]
    omega
  have hpoint : (P.pointAt j.val (T.input z)).1 t = P.argument t (T.input z) := by
    simp [FlagPresentation.pointAt, hnotEarly]
  have hwz : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext l
    simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
  -- the value identity
  have hvalue : fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j.val (T.input z)
      = ‖flagShiftFrom (fastExtension D) 0 (ω • g.clockRow cc) (T.input z)‖ *
        ‖Complex.exp (-(ω : ℂ) * ((fastChartData A).clock cc).value (T.ordinary.value z))‖ := by
    have h1 : fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j.val (T.input z)
        = ‖P.argument t (T.input z)‖ := by
      change ‖(P.pointAt j.val (T.input z)).1 t‖ = _
      rw [hpoint]
    rw [h1]
    have hfac : P.factor t (complexOrdinaryPart (T.input z))
        = Complex.exp (-(ω : ℂ) * ((fastChartData A).clock cc).value (T.ordinary.value z)) := by
      have hs : (fastSlotEquiv g).symm t = s := by simp [t]
      have hfun : P.factor t = fastSlotFactor g Y ω ν .shift := by
        change fastSlotFactor g Y ω ν ((fastSlotEquiv g).symm t).1 = fastSlotFactor g Y ω ν .shift
        rw [hs]
      rw [hfun, hwz]
      show Complex.exp (-(ω : ℂ) * (Y.clock (otherMixedClock 1)).value (T.ordinary.value z)) = _
      rw [hcc]
    rw [show ‖P.argument t (T.input z)‖ =
        ‖flagShiftFrom (fastExtension D) 0 (P.exponent t) (T.input z) *
          P.factor t (complexOrdinaryPart (T.input z))‖ from rfl, hexp, hfac, norm_mul]
  -- the decay of the shift monomial
  have hshift : ‖flagShiftFrom (fastExtension D) 0 (ω • g.clockRow cc) (T.input z)‖ ≤
      Real.exp (-(ω * g.clockRow cc ii / 2 *
        ((T.geometry.determination sign j).scale ii z).re)) := by
    rw [norm_flagShiftFrom_zero]
    apply Real.exp_le_exp.mpr
    have hsc : ∀ l : Fin m, flagScales (fastExtension D) (T.input z) l
        = (T.geometry.determination sign j).scale l z := by
      intro l
      exact flagScales_input_eq_scale ((fastExtension D).restrict κ.radius κ.radius_pos) T hz
        (hrooms.1 sign j z hz) l
    have hsum : (∑ l : Fin m, (ω • g.clockRow cc) l *
          (flagScales (fastExtension D) (T.input z) l).re)
        = ω * (∑ l : Fin m, (g.clockRow cc l : ℂ) *
            ((T.geometry.determination sign j).scale l z)).re := by
      have hstep : (∑ l : Fin m, (ω • g.clockRow cc) l *
            (flagScales (fastExtension D) (T.input z) l).re)
          = ∑ l : Fin m, ω * (g.clockRow cc l *
              ((T.geometry.determination sign j).scale l z).re) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hsc l, Pi.smul_apply, smul_eq_mul]
        ring
      have hre : (∑ l : Fin m, (g.clockRow cc l : ℂ) *
            ((T.geometry.determination sign j).scale l z)).re
          = ∑ l : Fin m, g.clockRow cc l *
              ((T.geometry.determination sign j).scale l z).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hstep, hre, Finset.mul_sum]
    have hle : ω * (g.clockRow cc ii / 2 * ((T.geometry.determination sign j).scale ii z).re) ≤
        ω * (∑ l : Fin m, (g.clockRow cc l : ℂ) *
          ((T.geometry.determination sign j).scale l z)).re :=
      mul_le_mul_of_nonneg_left hdom hω.le
    have hring : ω * (g.clockRow cc ii / 2 * ((T.geometry.determination sign j).scale ii z).re)
        = ω * g.clockRow cc ii / 2 * ((T.geometry.determination sign j).scale ii z).re := by
      ring
    rw [hsum, hring] at *
    linarith
  -- the bound of the clock factor
  have hclock : ‖Complex.exp (-(ω : ℂ) *
        ((fastChartData A).clock cc).value (T.ordinary.value z))‖ ≤ Real.exp (ω * Kc) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hv : ‖((fastChartData A).clock cc).value (T.ordinary.value z)‖ ≤ Kc := hKc _ hbox
    have h1 : -(((fastChartData A).clock cc).value (T.ordinary.value z)).re ≤ Kc := by
      have h2 : |(((fastChartData A).clock cc).value (T.ordinary.value z)).re| ≤
          ‖((fastChartData A).clock cc).value (T.ordinary.value z)‖ := Complex.abs_re_le_norm _
      have h3 : -(((fastChartData A).clock cc).value (T.ordinary.value z)).re ≤
          |(((fastChartData A).clock cc).value (T.ordinary.value z)).re| := neg_le_abs _
      linarith
    have hre : (-(ω : ℂ) * ((fastChartData A).clock cc).value (T.ordinary.value z)).re
        = -(ω * (((fastChartData A).clock cc).value (T.ordinary.value z)).re) := by
      simp [Complex.mul_re]
    rw [hre]
    nlinarith [mul_le_mul_of_nonneg_left h1 hω.le]
  calc fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j.val (T.input z)
      = ‖flagShiftFrom (fastExtension D) 0 (ω • g.clockRow cc) (T.input z)‖ *
          ‖Complex.exp (-(ω : ℂ) * ((fastChartData A).clock cc).value (T.ordinary.value z))‖ :=
        hvalue
    _ ≤ Real.exp (-(ω * g.clockRow cc ii / 2 *
            ((T.geometry.determination sign j).scale ii z).re)) * Real.exp (ω * Kc) :=
        mul_le_mul hshift hclock (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (ω * Kc - ω * g.clockRow cc ii / 2 *
            ((T.geometry.determination sign j).scale ii z).re) := by
        rw [← Real.exp_add]
        congr 1
        ring

end Hilbert16.MixedLayers
