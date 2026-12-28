import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralPassage.Expansion
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Exponential parts of the root slots of a small presentation from logarithmic scale gaps
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem slotExp_stepIterate_stable (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) : ∀ r : ℕ, ∀ i : Fin m, m - r ≤ i.val →
      (flagScaleStep F B X)^[r + 1] 0 i = (flagScaleStep F B X)^[r] 0 i := by
  intro r
  induction r with
  | zero =>
      intro i hi
      have := i.isLt
      omega
  | succ r ih =>
      intro i hi
      let T := flagScaleStep F B X
      have hleft : (T^[r + 1 + 1] 0) i = T (T^[r + 1] 0) i :=
        congrFun (Function.iterate_succ_apply' T (r + 1) 0) i
      have hright : (T^[r + 1] 0) i = T (T^[r] 0) i :=
        congrFun (Function.iterate_succ_apply' T r 0) i
      rw [hleft, hright]
      change flagScaleStep F B X (T^[r + 1] 0) i = flagScaleStep F B X (T^[r] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro q _
        by_cases hqi : q ≤ i
        · have hzero := F.triangular i q hqi
          simp [hzero]
        · have hiq : i < q := lt_of_not_ge hqi
          have hq : m - r ≤ q.val := by
            have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
            omega
          rw [ih q hq]

private theorem slotExp_stepVector_fixed (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  have hstable : ∀ i : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 i = (flagScaleStep F B X)^[m] 0 i := fun i =>
    slotExp_stepIterate_stable F B X m i (by omega)
  funext i
  simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable i

private theorem slotExp_vector_dependent (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ q, (F.coefficient i q : ℂ) * flagScaleVector F B X q + B i) := by
  have h := congrFun (slotExp_stepVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem slotExp_flagScales_dependent {E : FlagChartExtension D}
    (x : ComplexSpace (n + k)) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i = Complex.exp (∑ l, (F.coefficient i l : ℂ) * flagScales E x l +
      E.background (complexOrdinaryPart x) i) :=
  slotExp_vector_dependent F (E.background (complexOrdinaryPart x)) (complexFreePart x) hi

private theorem slotExp_re_dependent {E : FlagChartExtension D}
    (x : ComplexSpace (n + k)) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    ∑ l, F.coefficient i l * (flagScales E x l).re =
      Real.log ‖flagScales E x i‖ - (E.background (complexOrdinaryPart x) i).re := by
  rw [slotExp_flagScales_dependent (E := E) x hi, Complex.norm_exp, Real.log_exp]
  simp [Complex.add_re, Complex.re_sum]

private theorem slotExp_clock_decompose {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D} (Y : MixedChartData A E)
    (c : Fin 2) (x : ComplexSpace (n + k)) :
    flagComplexClock E (A.clockExpression c) (Y.clock c) x =
      (∑ l : Fin m, (g.clockRow c l : ℂ) * flagScales E x l) +
        (Y.clock c).value (complexOrdinaryPart x) := by
  simp [flagComplexClock, clockCoefficients, clockOrdinaryPart, MixedUnbalancedGeometry.clockRow,
    g.primary_eq c]

/-- The exponential parts `exp (-∑ e_l Z_l)` of the root slots of a small presentation are at most `e^{-X}` at a point
whose scales from the leading node `i` of `L` on are nonzero, have logarithms at least `X + R` and pairwise
logarithmic gaps at least `X + 2R`, whose backgrounds and clock ordinary parts are bounded by `R`, and whose clocks
satisfy `ω Re W₀ ≥ X + (ω + 1) R + log ‖Z_{nW}‖` and the charge inequality. Source: `08-mixed.tex:105–127,529–538`. -/
theorem small_slot_exponential_le {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (ν : ℝ) (hν : 0 ≤ ν) (x₀ : ComplexSpace (n + k)) {X R : ℝ} (hX : 0 ≤ X) (hR : 0 ≤ R)
    (hB : ∀ l, ‖(fastExtension D).background (complexOrdinaryPart x₀) l‖ ≤ R)
    (hBc : ∀ c : Fin 2, ‖((fastChartData A).clock c).value (complexOrdinaryPart x₀)‖ ≤ R)
    (hne : ∀ l : Fin m, g.leadingNode 0 ≤ l → flagScales (fastExtension D) x₀ l ≠ 0)
    (hbig : ∀ l : Fin m, g.leadingNode 0 ≤ l → X + R ≤ Real.log ‖flagScales (fastExtension D) x₀ l‖)
    (hgap : ∀ l l' : Fin m, g.leadingNode 0 ≤ l → l < l' →
      X + 2 * R + Real.log ‖flagScales (fastExtension D) x₀ l'‖ ≤ Real.log ‖flagScales (fastExtension D) x₀ l‖)
    (hW : X + ((smallOmega S : ℝ) + 1) * R + Real.log ‖flagScales (fastExtension D) x₀ (g.leadingNode 1)‖ ≤
      (smallOmega S : ℝ) * (((fastChartData A).point x₀).1.2).re)
    (hL : X + (fastChargeWeight ν + smallLeadPower S ν + (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * R +
        smallLeadPower S ν * Real.log ‖flagScales (fastExtension D) x₀ (g.leadingNode 0)‖ +
        (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) * (((fastChartData A).point x₀).1.2).re ≤
      fastChargeWeight ν * (((fastChartData A).point x₀).1.1).re) :
    ∀ s : FastSlotIndex g,
      ‖Complex.exp (-∑ l : Fin m, (smallSlotExponent g ν s.1 l : ℂ) * flagScales (fastExtension D) x₀ l)‖ ≤ Real.exp (-X) := by
  set Z : Fin m → ℂ := flagScales (fastExtension D) x₀ with hZ
  set B : Fin m → ℂ := (fastExtension D).background (complexOrdinaryPart x₀) with hBdef
  set v₀ : ℂ := ((fastChartData A).clock 0).value (complexOrdinaryPart x₀) with hv₀def
  set v₁ : ℂ := ((fastChartData A).clock 1).value (complexOrdinaryPart x₀) with hv₁def
  have hβup : ∀ l, (B l).re ≤ R := fun l =>
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hB l))
  have hβlo : ∀ l, -R ≤ (B l).re := fun l =>
    neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (hB l))
  have hv₀up : v₀.re ≤ R := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hBc 0))
  have hv₁up : v₁.re ≤ R := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hBc 1))
  have hv₁lo : -R ≤ v₁.re := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (hBc 1))
  have hlead : g.leadingNode 0 < g.leadingNode 1 := by
    simpa [otherMixedClock] using g.dominant_earlier
  have hleadLe : ∀ c : Fin 2, g.leadingNode 0 ≤ g.leadingNode c :=
    Fin.forall_fin_two.mpr ⟨le_rfl, hlead.le⟩
  have hfreeRow : ∀ c l, g.clockRow c l ≠ 0 → l ∉ Set.range F.freeNode :=
    fun c l h => (A.primary (g.primaryIndex c)).primary_logs l h
  have hlc : ∀ c l, g.clockRow c l ≠ 0 → g.leadingNode c ≤ l := fun c l h =>
    not_lt.mp fun hlt => h (g.leading_before c l hlt)
  have hc0 : ∑ l, g.clockRow 0 l * (Z l).re = (((fastChartData A).point x₀).1.1).re - v₀.re := by
    have h : ((fastChartData A).point x₀).1.1 = (∑ l : Fin m, (g.clockRow 0 l : ℂ) * Z l) + v₀ :=
      slotExp_clock_decompose g (fastChartData A) 0 x₀
    rw [h]
    simp [Complex.add_re, Complex.re_sum]
  have hc1 : ∑ l, g.clockRow 1 l * (Z l).re = (((fastChartData A).point x₀).1.2).re - v₁.re := by
    have h : ((fastChartData A).point x₀).1.2 = (∑ l : Fin m, (g.clockRow 1 l : ℂ) * Z l) + v₁ :=
      slotExp_clock_decompose g (fastChartData A) 1 x₀
    rw [h]
    simp [Complex.add_re, Complex.re_sum]
  have hdep : ∀ i : Fin m, i ∉ Set.range F.freeNode →
      ∑ l, F.coefficient i l * (Z l).re = Real.log ‖Z i‖ - (B i).re :=
    fun i hi => slotExp_re_dependent x₀ hi
  have hω : (0 : ℝ) ≤ (smallOmega S : ℝ) := by
    have : (0 : ℚ) ≤ smallOmega S := by unfold smallOmega; positivity
    exact_mod_cast this
  have hν' : 0 ≤ fastChargeWeight ν := by
    unfold fastChargeWeight
    split_ifs
    · exact zero_le_one
    · exact hν
  have hP : (0 : ℝ) ≤ (smallLeadPower S ν : ℝ) := Nat.cast_nonneg _
  have hσ : (0 : ℝ) ≤ (mixedSmallSlopeShift S ν : ℝ) := Nat.cast_nonneg _
  have hσω : (0 : ℝ) ≤ (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) := mul_nonneg hσ hω
  have ho : otherMixedClock 0 = 1 := by simp [otherMixedClock]
  have key : ∀ s : FastSlot m, s.Valid g → X ≤ ∑ l, smallSlotExponent g ν s l * (Z l).re := by
    intro s hs
    cases s with
    | charge =>
      have he : ∀ l, smallSlotExponent g ν .charge l =
          fastChargeWeight ν * g.clockRow 0 l - (smallLeadPower S ν : ℝ) * F.coefficient (g.leadingNode 0) l
            - ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * g.clockRow 1 l := by
        intro l
        simp [smallSlotExponent, otherMixedClock]
      have hsum : ∑ l, smallSlotExponent g ν .charge l * (Z l).re =
          fastChargeWeight ν * (∑ l, g.clockRow 0 l * (Z l).re)
            - (smallLeadPower S ν : ℝ) * (∑ l, F.coefficient (g.leadingNode 0) l * (Z l).re)
            - ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) *
              (∑ l, g.clockRow 1 l * (Z l).re) := by
        simp only [he, sub_mul, mul_assoc, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hsum, hc0, hc1, hdep (g.leadingNode 0) (g.leading_dependent 0)]
      have hA := mul_le_mul_of_nonneg_left hv₀up hν'
      have hC := mul_le_mul_of_nonneg_left hv₁lo hσω
      have hD := mul_le_mul_of_nonneg_left (hβlo (g.leadingNode 0)) hP
      linarith [hL]
    | shift =>
      have he : ∀ l, smallSlotExponent g ν .shift l = (smallOmega S : ℝ) * g.clockRow 1 l := by
        intro l
        simp [smallSlotExponent, fastSlotExponent, otherMixedClock]
      have hsum : ∑ l, smallSlotExponent g ν .shift l * (Z l).re =
          (smallOmega S : ℝ) * (∑ l, g.clockRow 1 l * (Z l).re) := by
        simp only [he, mul_assoc, Finset.mul_sum]
      rw [hsum, hc1]
      have hE := mul_le_mul_of_nonneg_left hv₁up hω
      have hG := hbig (g.leadingNode 1) hlead.le
      linarith [hW]
    | shiftOrdinary =>
      have he : ∀ l, smallSlotExponent g ν .shiftOrdinary l =
          (smallOmega S : ℝ) * g.clockRow 1 l := by
        intro l
        simp [smallSlotExponent, fastSlotExponent, otherMixedClock]
      have hsum : ∑ l, smallSlotExponent g ν .shiftOrdinary l * (Z l).re =
          (smallOmega S : ℝ) * (∑ l, g.clockRow 1 l * (Z l).re) := by
        simp only [he, mul_assoc, Finset.mul_sum]
      rw [hsum, hc1]
      have hE := mul_le_mul_of_nonneg_left hv₁up hω
      have hG := hbig (g.leadingNode 1) hlead.le
      linarith [hW]
    | shiftNode l =>
      have hl1 : g.clockRow (otherMixedClock 0) l ≠ 0 := hs
      rw [ho] at hl1
      have hfree : l ∉ Set.range F.freeNode := hfreeRow 1 l hl1
      have hnl : g.leadingNode 1 ≤ l := hlc 1 l hl1
      have he : ∀ j, smallSlotExponent g ν (.shiftNode l) j =
          (smallOmega S : ℝ) * g.clockRow 1 j - F.coefficient l j := by
        intro j
        simp [smallSlotExponent, fastSlotExponent, otherMixedClock]
      have hsum : ∑ j, smallSlotExponent g ν (.shiftNode l) j * (Z j).re =
          (smallOmega S : ℝ) * (∑ j, g.clockRow 1 j * (Z j).re) -
            ∑ j, F.coefficient l j * (Z j).re := by
        simp only [he, sub_mul, mul_assoc, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hsum, hc1, hdep l hfree]
      have hcmp : 0 ≤ Real.log ‖Z (g.leadingNode 1)‖ - Real.log ‖Z l‖ := by
        rcases eq_or_lt_of_le hnl with h | h
        · simp [h]
        · have := hgap (g.leadingNode 1) l (hleadLe 1) h
          linarith
      have hE := mul_le_mul_of_nonneg_left hv₁up hω
      linarith [hW, hβlo l]
    | inverse =>
      have he : ∀ j, smallSlotExponent g ν .inverse j = F.coefficient g.ratioNode j := by
        intro j
        simp [smallSlotExponent, fastSlotExponent]
      have hsum : ∑ j, smallSlotExponent g ν .inverse j * (Z j).re =
          ∑ j, F.coefficient g.ratioNode j * (Z j).re := by
        simp only [he]
      rw [hsum, hdep g.ratioNode g.ratio_dependent]
      have h1 := hbig g.ratioNode (le_of_lt g.leading_lt_ratio)
      linarith [hβup g.ratioNode]
    | thetaNode c l =>
      obtain ⟨hl1, hne⟩ : g.clockRow c l ≠ 0 ∧ l ≠ g.leadingNode c := hs
      have hdepl : l ∉ Set.range F.freeNode := hfreeRow c l hl1
      have hlt : g.leadingNode c < l := lt_of_le_of_ne (hlc c l hl1) (Ne.symm hne)
      have he : ∀ j, smallSlotExponent g ν (.thetaNode c l) j =
          F.coefficient (g.leadingNode c) j - F.coefficient l j := by
        intro j
        simp [smallSlotExponent, fastSlotExponent]
      have hsum : ∑ j, smallSlotExponent g ν (.thetaNode c l) j * (Z j).re =
          (∑ j, F.coefficient (g.leadingNode c) j * (Z j).re) -
            ∑ j, F.coefficient l j * (Z j).re := by
        simp only [he, sub_mul, Finset.sum_sub_distrib]
      rw [hsum, hdep (g.leadingNode c) (g.leading_dependent c), hdep l hdepl]
      have h1 := hgap (g.leadingNode c) l (hleadLe c) hlt
      linarith [hβup (g.leadingNode c), hβlo l]
    | thetaOrdinary c =>
      have he : ∀ j, smallSlotExponent g ν (.thetaOrdinary c) j =
          F.coefficient (g.leadingNode c) j := by
        intro j
        simp [smallSlotExponent, fastSlotExponent]
      have hsum : ∑ j, smallSlotExponent g ν (.thetaOrdinary c) j * (Z j).re =
          ∑ j, F.coefficient (g.leadingNode c) j * (Z j).re := by
        simp only [he]
      rw [hsum, hdep (g.leadingNode c) (g.leading_dependent c)]
      have h1 := hbig (g.leadingNode c) (hleadLe c)
      linarith [hβup (g.leadingNode c)]
    | leadInverse c =>
      have he : ∀ j, smallSlotExponent g ν (.leadInverse c) j =
          F.coefficient (g.leadingNode c) j := by
        intro j
        simp [smallSlotExponent, fastSlotExponent]
      have hsum : ∑ j, smallSlotExponent g ν (.leadInverse c) j * (Z j).re =
          ∑ j, F.coefficient (g.leadingNode c) j * (Z j).re := by
        simp only [he]
      rw [hsum, hdep (g.leadingNode c) (g.leading_dependent c)]
      have h1 := hbig (g.leadingNode c) (hleadLe c)
      linarith [hβup (g.leadingNode c)]
  intro s
  have hk := key s.1 s.2
  rw [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re, Complex.re_sum]
  simp only [Complex.re_ofReal_mul]
  linarith

end Hilbert16.MixedLayers
