import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ChartBounds
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ShiftBound
/-!
# The evaluation point of a charge presentation moves little
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private structure MotionPresentation {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (E : FlagChartExtension D) where
  count : ℕ
  exponent : Fin count → Space m
  factor : Fin count → ComplexSpace n → ℂ

private theorem flagFirstIndex_zero_of_lt_local {m : ℕ} {μ : Space m} {l : ℕ}
    (hl : l < m) (h : l < flagFirstIndex μ) : μ ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, μ ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [show flagFirstIndex μ = Nat.find hex by
    unfold flagFirstIndex
    rw [dif_pos hex]] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

private theorem flagShiftFrom_eq_of_zero_before_local {E : FlagChartExtension D} (j : ℕ)
    (μ : Space m) (h : ∀ l : Fin m, l.val < j → μ l = 0) (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 μ x = flagShiftFrom E j μ x := by
  classical
  unfold flagShiftFrom
  have hsum : (∑ l : Fin m, if 0 ≤ l.val then (μ l : ℂ) * flagScales E x l else 0) =
      ∑ l : Fin m, if j ≤ l.val then (μ l : ℂ) * flagScales E x l else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l.val < j
    · rw [h l hl]
      simp [not_le_of_gt hl]
    · have hge : j ≤ l.val := Nat.le_of_not_lt hl
      simp [hge]
  rw [hsum]

namespace MotionPresentation

variable {E : FlagChartExtension D}

private def Early (P : MotionPresentation E) (j : ℕ) (t : Fin P.count) : Prop :=
  flagFirstIndex (P.exponent t) < j

private def argument (P : MotionPresentation E) (t : Fin P.count) (x : ComplexSpace (n + k)) : ℂ :=
  flagShiftFrom E 0 (P.exponent t) x * P.factor t (complexOrdinaryPart x)

private def shifted (P : MotionPresentation E) (j : ℕ) (t : Fin P.count)
    (x : ComplexSpace (n + k)) : ℂ :=
  flagShiftFrom E j (P.exponent t) x * P.factor t (complexOrdinaryPart x)

private def pointAt (P : MotionPresentation E) (j : ℕ) (x : ComplexSpace (n + k)) :
    (Fin P.count → ℂ) × ComplexSpace n := by
  classical
  exact ((fun t => if P.Early j t then 0 else P.argument t x), complexOrdinaryPart x)

private theorem argument_eq_shifted (P : MotionPresentation E) (j : ℕ)
    (t : Fin P.count) (ht : ¬ P.Early j t) (x : ComplexSpace (n + k)) :
    P.argument t x = P.shifted j t x := by
  unfold MotionPresentation.argument MotionPresentation.shifted
  rw [flagShiftFrom_eq_of_zero_before_local (E := E) j (P.exponent t) ?_ x]
  intro l hl
  have hle : j ≤ flagFirstIndex (P.exponent t) := Nat.le_of_not_gt ht
  exact flagFirstIndex_zero_of_lt_local l.isLt (lt_of_lt_of_le hl hle)

end MotionPresentation

private theorem motionPresentation_argument_eq_shifted_local {E : FlagChartExtension D}
    (P : MotionPresentation E) (j : ℕ)
    (t : Fin P.count) (ht : ¬ P.Early j t) (x : ComplexSpace (n + k)) :
    P.argument t x = P.shifted j t x := MotionPresentation.argument_eq_shifted P j t ht x

private theorem norm_flagShiftFrom_le_local {E : FlagChartExtension D} (j : ℕ)
    (μ : Space m) (x : ComplexSpace (n + k)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ l : Fin m, j ≤ l.val → |(flagScales E x l).re| ≤ s) :
    ‖flagShiftFrom E j μ x‖ ≤ Real.exp ((∑ l, |μ l|) * s) := by
  have hnormArg :
      (-(∑ l : Fin m, if j ≤ l.val then (μ l : ℂ) * flagScales E x l else 0)).re =
        ∑ l : Fin m, if j ≤ l.val then -μ l * (flagScales E x l).re else 0 := by
    rw [Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hj : j ≤ l.val
    · simp only [if_pos hj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    · simp [hj]
  have hnorm : ‖flagShiftFrom E j μ x‖ =
      Real.exp (∑ l : Fin m, if j ≤ l.val then -μ l * (flagScales E x l).re else 0) := by
    unfold flagShiftFrom
    rw [Complex.norm_exp, hnormArg]
  have hsum' : (∑ l : Fin m, if j ≤ l.val then -μ l * (flagScales E x l).re else 0) ≤
      ∑ l : Fin m, |μ l| * s := by
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hj : j ≤ l.val
    · rw [if_pos hj]
      calc
        -μ l * (flagScales E x l).re ≤ |μ l * (flagScales E x l).re| := by
          nlinarith [neg_le_abs (μ l * (flagScales E x l).re)]
        _ = |μ l| * |(flagScales E x l).re| := abs_mul _ _
        _ ≤ |μ l| * s := mul_le_mul_of_nonneg_left (hs l hj) (abs_nonneg _)
    · rw [if_neg hj]
      positivity
  rw [hnorm]
  apply Real.exp_le_exp.mpr
  calc
    (∑ l : Fin m, if j ≤ l.val then -μ l * (flagScales E x l).re else 0) ≤
        ∑ l : Fin m, |μ l| * s := hsum'
    _ = (∑ l : Fin m, |μ l|) * s := by rw [Finset.sum_mul]

/- Proof sketch. As `layerTheta_pointAt_motion` (OneRateLayers/Pending/ThetaMotion.lean), for
`Pr := X.rooms.presentation ν hν` (count `X.rooms.size ν + m + 2`, exponents `mixedExponent A ν (X.rooms.size ν)`,
factors `mixedFactor X.data ν (X.rooms.size ν)`, definitional). Early slots are `0` at both points
(`FlagPresentation.pointAt`). For a late slot `t` with `μ := mixedExponent A ν _ t`: `argument = shifted`
(`FlagPresentation.argument_eq_shifted`), `flagShiftFrom E j μ x = flagShiftFrom E j μ x₀ * exp w` with
`w := -∑_{l ≥ j} μ_l (Z_l x - Z_l x₀)`, `‖w‖ ≤ |μ|₁ ε`, `‖flagShiftFrom E j μ x₀‖ ≤ exp (|μ|₁ s)`
(`norm_flagShiftFrom_le`), `‖exp w - 1‖ ≤ 2 ‖w‖` for `‖w‖ ≤ 1` (`Complex.norm_exp_sub_one_le`). So
`‖Δ y_t‖ ≤ exp (|μ|₁ s) (2 |μ|₁ ε K₁ + ε)` and `‖y_t x‖ ≤ exp (|μ|₁ (s + 1)) K₁`. `Θ (pointAt j x) =
∑ l, mixedRatioCoeff A l * y_{P+2+l} + o_L y_{P+1}` (`mixedTheta`, no division by `A_L`); the `h₀` term:
`‖o(x) y(x) - o(x₀) y(x₀)‖ ≤ ‖Δo‖ ‖y x‖ + ‖o x₀‖ ‖Δ y‖`. With `T := ∑ t, ∑ l, |mixedExponent A ν _ t l|`, `R₀ := ∑ l, |mixedRatioCoeff A l|`, take
`c₁ := 2 T + 2`, `B₀ := 2 T |K₁| + 1`, `P₁ := 1 + R₀ + |K₀|`, `Q := B₀ + |K₁| e + 1` and
`κ₁ := 8 P₁ Q + c₁ + 1`. With `H := ε κ₁ e^{c₁ s}`, the ratio part is at most `H/4` (`R₀ B₀ ≤ κ₁/4`) and the
clock part at most `H/2` (`|K₁| e + |K₀| B₀ ≤ κ₁/2`), so the difference is at most `H`; `ε κ₁ e^{c₁ s} ≤ 1`
gives `T ε ≤ 1`, hence `|μ|₁ ε ≤ 1`. -/
set_option maxHeartbeats 1000000 in
/-- The evaluation point of a charge presentation at band `j` moves, slot by slot and in `Θ`, by at most
`ε κ₁ e^{c₁ s}` when the scales from node `j` on (with real parts bounded by `s`), the factors (bounded by `K₁`)
and the first clock value (bounded by `K₀` at the centre) move by at most `ε`. -/
theorem mixedPointAt_motion (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ)
    (K₁ K₀ : ℝ) :
    ∃ c₁ κ₁ : ℝ, 0 ≤ c₁ ∧ 0 < κ₁ ∧ ∀ (s ε : ℝ) (x₀ x : ComplexSpace (n + k)), 0 ≤ s → 0 ≤ ε →
      (∀ l : Fin m, j ≤ l.val → |(flagScales X.extension x₀ l).re| ≤ s) →
      (∀ l : Fin m, j ≤ l.val → ‖flagScales X.extension x l - flagScales X.extension x₀ l‖ ≤ ε) →
      (∀ t, ‖mixedFactor X.data ν (X.rooms.size ν) t (complexOrdinaryPart x)‖ ≤ K₁) →
      (∀ t, ‖mixedFactor X.data ν (X.rooms.size ν) t (complexOrdinaryPart x) -
        mixedFactor X.data ν (X.rooms.size ν) t (complexOrdinaryPart x₀)‖ ≤ ε) →
      ‖(X.data.clock 0).value (complexOrdinaryPart x₀)‖ ≤ K₀ →
      ‖(X.data.clock 0).value (complexOrdinaryPart x) - (X.data.clock 0).value (complexOrdinaryPart x₀)‖ ≤ ε →
      ε * κ₁ * Real.exp (c₁ * s) ≤ 1 →
      (∀ t, ‖((X.rooms.presentation ν hν).pointAt j x).1 t - ((X.rooms.presentation ν hν).pointAt j x₀).1 t‖ ≤
        ε * κ₁ * Real.exp (c₁ * s)) ∧
      ‖mixedTheta X.data (X.rooms.size ν) ((X.rooms.presentation ν hν).pointAt j x) -
        mixedTheta X.data (X.rooms.size ν) ((X.rooms.presentation ν hν).pointAt j x₀)‖ ≤
        ε * κ₁ * Real.exp (c₁ * s) := by
  classical
  let P : MotionPresentation X.extension := {
    count := X.rooms.size ν + m + 2
    exponent := mixedExponent A ν (X.rooms.size ν)
    factor := mixedFactor X.data ν (X.rooms.size ν)
  }
  let T : ℝ := ∑ t : Fin P.count, ∑ l : Fin m, |P.exponent t l|
  let R₀ : ℝ := ∑ l : Fin m, |mixedRatioCoeff A l|
  let c : ℝ := 2 * T + 2
  let B₀ : ℝ := 2 * T * |K₁| + 1
  let Q : ℝ := B₀ + |K₁| * Real.exp 1 + 1
  let P₁ : ℝ := 1 + R₀ + |K₀|
  let κ : ℝ := 8 * (P₁ * Q) + c + 1
  have hTterm (t : Fin P.count) : 0 ≤ ∑ l : Fin m, |P.exponent t l| :=
    Finset.sum_nonneg fun l _ => abs_nonneg _
  have hT : 0 ≤ T := by
    dsimp [T]
    exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hTbound (t : Fin P.count) : (∑ l : Fin m, |P.exponent t l|) ≤ T := by
    dsimp [T]
    exact Finset.single_le_sum (f := fun u : Fin P.count => ∑ l : Fin m, |P.exponent u l|)
      (fun u _ => hTterm u) (Finset.mem_univ t)
  have hR : 0 ≤ R₀ := by
    dsimp [R₀]
    exact Finset.sum_nonneg fun l _ => abs_nonneg _
  have hc : 0 ≤ c := by
    dsimp [c]
    linarith
  have hTc : T ≤ c := by
    dsimp [c]
    linarith
  have hB : 0 ≤ B₀ := by
    dsimp [B₀]
    have h1 : 0 ≤ 2 * T * |K₁| := mul_nonneg (mul_nonneg (by norm_num) hT) (abs_nonneg _)
    linarith
  have hexp1 : 0 ≤ |K₁| * Real.exp 1 := mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    linarith
  have hBQ : B₀ ≤ Q := by
    dsimp [Q]
    linarith
  have hKQ : |K₁| * Real.exp 1 ≤ Q := by
    dsimp [Q]
    linarith
  have hP₁ : 1 ≤ P₁ := by
    dsimp [P₁]
    linarith [abs_nonneg K₀]
  have hP₁0 : 0 ≤ P₁ := by linarith
  have hRP : R₀ ≤ P₁ := by
    dsimp [P₁]
    linarith [abs_nonneg K₀]
  have hK₀P : |K₀| ≤ P₁ := by
    dsimp [P₁]
    linarith [hR]
  have hPQ : 0 ≤ P₁ * Q := mul_nonneg hP₁0 hQ
  have hQP : Q ≤ P₁ * Q := le_mul_of_one_le_left hQ hP₁
  have hκ : 0 < κ := by
    dsimp [κ]
    linarith
  have hRB : R₀ * B₀ ≤ κ / 4 := by
    have h1 : R₀ * B₀ ≤ P₁ * Q := mul_le_mul hRP hBQ hB hP₁0
    dsimp [κ]
    linarith
  have hkey : |K₁| * Real.exp 1 + |K₀| * B₀ ≤ κ / 2 := by
    have h1 : |K₀| * B₀ ≤ P₁ * Q := mul_le_mul hK₀P hBQ hB hP₁0
    dsimp [κ]
    linarith
  have hTκ : T ≤ κ := by
    dsimp [κ]
    linarith
  have hBκ : B₀ ≤ κ := by
    dsimp [κ]
    linarith
  refine ⟨c, κ, hc, hκ, ?_⟩
  intro s ε x₀ x hs hε hre0 hmove hfac hfacmove hclock0 hclockmove hsmall
  let H : ℝ := ε * κ * Real.exp (c * s)
  let δ : ℝ := ε * Real.exp (c * s) * B₀
  have hHnonneg : 0 ≤ H := mul_nonneg (mul_nonneg hε hκ.le) (Real.exp_nonneg _)
  have hδnonneg : 0 ≤ δ := mul_nonneg (mul_nonneg hε (Real.exp_nonneg _)) hB
  have hexpBase : 1 ≤ Real.exp (c * s) := Real.one_le_exp_iff.mpr (mul_nonneg hc hs)
  have hεκprod : ε * κ ≤ 1 := by
    calc
      ε * κ = (ε * κ) * 1 := by ring
      _ ≤ (ε * κ) * Real.exp (c * s) :=
        mul_le_mul_of_nonneg_left hexpBase (mul_nonneg hε hκ.le)
      _ ≤ 1 := hsmall
  have hTε : T * ε ≤ 1 := by
    calc
      T * ε ≤ κ * ε := mul_le_mul_of_nonneg_right hTκ hε
      _ = ε * κ := by ring
      _ ≤ 1 := hεκprod
  have hLtε (t : Fin P.count) : (∑ l : Fin m, |P.exponent t l|) * ε ≤ 1 := by
    calc
      (∑ l : Fin m, |P.exponent t l|) * ε ≤ T * ε :=
        mul_le_mul_of_nonneg_right (hTbound t) hε
      _ ≤ 1 := hTε
  have hRealX (l : Fin m) (hl : j ≤ l.val) :
      |(flagScales X.extension x l).re| ≤ s + ε := by
    have hd : |(flagScales X.extension x l - flagScales X.extension x₀ l).re| ≤ ε :=
      (Complex.abs_re_le_norm _).trans (hmove l hl)
    have heq : (flagScales X.extension x l).re =
        (flagScales X.extension x₀ l).re +
          (flagScales X.extension x l - flagScales X.extension x₀ l).re := by
      simp [Complex.sub_re]
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (hre0 l hl) hd)
  have hfacx (t : Fin P.count) : ‖P.factor t (complexOrdinaryPart x)‖ ≤ |K₁| := by
    simpa [P] using (hfac t).trans (le_abs_self K₁)
  have hclockAbs : ‖(X.data.clock 0).value (complexOrdinaryPart x₀)‖ ≤ |K₀| :=
    hclock0.trans (le_abs_self K₀)
  have hclockDiff : ‖(X.data.clock 0).value (complexOrdinaryPart x) -
      (X.data.clock 0).value (complexOrdinaryPart x₀)‖ ≤ ε := hclockmove
  have hpointNorm (t : Fin P.count) :
      ‖(P.pointAt j x).1 t‖ ≤ |K₁| * Real.exp (T * (s + ε)) := by
    by_cases ht : P.Early j t
    · change ‖if P.Early j t then (0 : ℂ) else P.argument t x‖ ≤ _
      rw [if_pos ht]
      simp only [norm_zero]
      positivity
    · change ‖if P.Early j t then (0 : ℂ) else P.argument t x‖ ≤ _
      rw [if_neg ht, motionPresentation_argument_eq_shifted_local P j t ht x,
        MotionPresentation.shifted, norm_mul]
      have hshift := norm_flagShiftFrom_le_local (E := X.extension) j (P.exponent t) x
        (add_nonneg hs hε) (fun l hl => hRealX l hl)
      have hexp : Real.exp ((∑ l : Fin m, |P.exponent t l|) * (s + ε)) ≤
          Real.exp (T * (s + ε)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hTbound t) (add_nonneg hs hε))
      calc
        ‖flagShiftFrom X.extension j (P.exponent t) x‖ * ‖P.factor t (complexOrdinaryPart x)‖ ≤
            Real.exp (T * (s + ε)) * |K₁| :=
          mul_le_mul (hshift.trans hexp) (hfacx t) (norm_nonneg _) (Real.exp_pos _).le
        _ = |K₁| * Real.exp (T * (s + ε)) := by ring
  have hExpVal : Real.exp (T * (s + ε)) ≤ Real.exp (c * s) * Real.exp 1 := by
    have hTs : T * s ≤ c * s := mul_le_mul_of_nonneg_right hTc hs
    have harg : T * (s + ε) ≤ c * s + 1 := by
      calc
        T * (s + ε) = T * s + T * ε := by ring
        _ ≤ c * s + 1 := add_le_add hTs hTε
    calc
      Real.exp (T * (s + ε)) ≤ Real.exp (c * s + 1) := Real.exp_le_exp.mpr harg
      _ = Real.exp (c * s) * Real.exp 1 := by rw [Real.exp_add]
  have hpointNormUniform (t : Fin P.count) :
      ‖(P.pointAt j x).1 t‖ ≤ |K₁| * Real.exp (c * s) * Real.exp 1 := by
    calc
      ‖(P.pointAt j x).1 t‖ ≤ |K₁| * Real.exp (T * (s + ε)) := hpointNorm t
      _ ≤ |K₁| * (Real.exp (c * s) * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hExpVal (abs_nonneg _)
      _ = |K₁| * Real.exp (c * s) * Real.exp 1 := by ring
  have hpointDiff (t : Fin P.count) :
      ‖(P.pointAt j x).1 t - (P.pointAt j x₀).1 t‖ ≤ δ := by
    by_cases ht : P.Early j t
    · change ‖(if P.Early j t then (0 : ℂ) else P.argument t x) -
        (if P.Early j t then (0 : ℂ) else P.argument t x₀)‖ ≤ _
      rw [if_pos ht, if_pos ht]
      simp only [sub_self, norm_zero]
      exact hδnonneg
    · change ‖(if P.Early j t then (0 : ℂ) else P.argument t x) -
        (if P.Early j t then (0 : ℂ) else P.argument t x₀)‖ ≤ _
      rw [if_neg ht, if_neg ht]
      let μ : Space m := P.exponent t
      let Lt : ℝ := ∑ l : Fin m, |μ l|
      let w : ℂ := -∑ l : Fin m, if j ≤ l.val then
        (μ l : ℂ) * (flagScales X.extension x l - flagScales X.extension x₀ l) else 0
      have hLt : Lt ≤ T := by
        dsimp [Lt, μ]
        exact hTbound t
      have hLt0 : 0 ≤ Lt := Finset.sum_nonneg fun l _ => abs_nonneg _
      have hLtSmall : Lt * ε ≤ 1 := by
        dsimp [Lt, μ]
        exact hLtε t
      have hsum : (∑ l : Fin m, if j ≤ l.val then (μ l : ℂ) * flagScales X.extension x l else 0) =
          (∑ l : Fin m, if j ≤ l.val then (μ l : ℂ) * flagScales X.extension x₀ l else 0) +
          (∑ l : Fin m, if j ≤ l.val then (μ l : ℂ) *
            (flagScales X.extension x l - flagScales X.extension x₀ l) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        by_cases hl : j ≤ l.val
        · simp [hl]
          ring
        · simp [hl]
      have hshift : flagShiftFrom X.extension j μ x =
          flagShiftFrom X.extension j μ x₀ * Complex.exp w := by
        unfold flagShiftFrom
        rw [hsum, neg_add, Complex.exp_add]
      have hw : ‖w‖ ≤ Lt * ε := by
        calc
          ‖w‖ = ‖∑ l : Fin m, if j ≤ l.val then
              (μ l : ℂ) * (flagScales X.extension x l - flagScales X.extension x₀ l) else 0‖ := by
                simp [w]
          _ ≤ ∑ l : Fin m, ‖if j ≤ l.val then
              (μ l : ℂ) * (flagScales X.extension x l - flagScales X.extension x₀ l) else 0‖ :=
                norm_sum_le _ _
          _ ≤ ∑ l : Fin m, |μ l| * ε := by
            apply Finset.sum_le_sum
            intro l _
            by_cases hl : j ≤ l.val
            · rw [if_pos hl, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hmove l hl) (abs_nonneg _)
            · rw [if_neg hl]
              simpa using mul_nonneg (abs_nonneg (μ l)) hε
          _ = Lt * ε := by dsimp [Lt]; rw [Finset.sum_mul]
      have hwsmall : ‖w‖ ≤ 1 := hw.trans hLtSmall
      have hexpdiff : ‖Complex.exp w - 1‖ ≤ 2 * (Lt * ε) :=
        (Complex.norm_exp_sub_one_le hwsmall).trans
          (mul_le_mul_of_nonneg_left hw (by norm_num))
      have hshift0 := norm_flagShiftFrom_le_local (E := X.extension) j μ x₀ hs
        (fun l hl => hre0 l hl)
      have hargx : P.argument t x = flagShiftFrom X.extension j μ x *
          P.factor t (complexOrdinaryPart x) := by
        rw [motionPresentation_argument_eq_shifted_local P j t ht x]
        rfl
      have hargx₀ : P.argument t x₀ = flagShiftFrom X.extension j μ x₀ *
          P.factor t (complexOrdinaryPart x₀) := by
        rw [motionPresentation_argument_eq_shifted_local P j t ht x₀]
        rfl
      have hdecomp : P.argument t x - P.argument t x₀ =
          flagShiftFrom X.extension j μ x₀ *
            ((Complex.exp w - 1) * P.factor t (complexOrdinaryPart x) +
              (P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀))) := by
        rw [hargx, hargx₀, hshift]
        ring
      have hinner : ‖(Complex.exp w - 1) * P.factor t (complexOrdinaryPart x) +
          (P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀))‖ ≤
          2 * (Lt * ε) * |K₁| + ε := by
        calc
          ‖(Complex.exp w - 1) * P.factor t (complexOrdinaryPart x) +
              (P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀))‖ ≤
              ‖(Complex.exp w - 1) * P.factor t (complexOrdinaryPart x)‖ +
                ‖P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀)‖ :=
                  norm_add_le _ _
          _ = ‖Complex.exp w - 1‖ * ‖P.factor t (complexOrdinaryPart x)‖ +
                ‖P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀)‖ := by
                  rw [norm_mul]
          _ ≤ 2 * (Lt * ε) * |K₁| + ε := by
            exact add_le_add
              (mul_le_mul hexpdiff (hfacx t) (norm_nonneg _)
                (by linarith [mul_nonneg hLt0 hε]))
              (by simpa [P] using hfacmove t)
      have hD : 0 ≤ 2 * Lt * |K₁| + 1 := by
        have h2 : 0 ≤ 2 * Lt * |K₁| :=
          mul_nonneg (mul_nonneg (by norm_num) hLt0) (abs_nonneg _)
        linarith
      have hDB : 2 * Lt * |K₁| + 1 ≤ B₀ := by
        dsimp [B₀]
        have hmul := mul_le_mul_of_nonneg_right hLt (by positivity : (0 : ℝ) ≤ 2 * |K₁|)
        nlinarith [hmul]
      have hExp : Real.exp (Lt * s) ≤ Real.exp (c * s) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_trans hLt hTc) hs)
      have hdelta : ‖P.argument t x - P.argument t x₀‖ ≤ δ := by
        rw [hdecomp, norm_mul]
        calc
          ‖flagShiftFrom X.extension j μ x₀‖ *
              ‖(Complex.exp w - 1) * P.factor t (complexOrdinaryPart x) +
                (P.factor t (complexOrdinaryPart x) - P.factor t (complexOrdinaryPart x₀))‖ ≤
              Real.exp (Lt * s) * (2 * (Lt * ε) * |K₁| + ε) :=
                mul_le_mul hshift0 hinner (norm_nonneg _) (Real.exp_pos _).le
          _ = (ε * Real.exp (Lt * s)) * (2 * Lt * |K₁| + 1) := by ring
          _ ≤ (ε * Real.exp (c * s)) * B₀ := by
            have hE' : ε * Real.exp (Lt * s) ≤ ε * Real.exp (c * s) :=
              mul_le_mul_of_nonneg_left hExp hε
            calc
              (ε * Real.exp (Lt * s)) * (2 * Lt * |K₁| + 1) ≤
                  (ε * Real.exp (c * s)) * (2 * Lt * |K₁| + 1) :=
                mul_le_mul_of_nonneg_right hE' hD
              _ ≤ (ε * Real.exp (c * s)) * B₀ :=
                mul_le_mul_of_nonneg_left hDB (mul_nonneg hε (Real.exp_nonneg _))
          _ = δ := by rfl
      exact hdelta
  have hδH : δ ≤ H := by
    dsimp [δ, H]
    calc
      ε * Real.exp (c * s) * B₀ ≤ ε * Real.exp (c * s) * κ :=
        mul_le_mul_of_nonneg_left hBκ (mul_nonneg hε (Real.exp_nonneg _))
      _ = ε * κ * Real.exp (c * s) := by ring
  have hpointDiffH (t : Fin P.count) :
      ‖(P.pointAt j x).1 t - (P.pointAt j x₀).1 t‖ ≤ H := (hpointDiff t).trans hδH
  have hratioCoeff (l : Fin m) : ‖(mixedRatioCoeff A l : ℂ)‖ = |mixedRatioCoeff A l| := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  let U : (Fin (X.rooms.size ν + m + 2) → ℂ) × ComplexSpace n := P.pointAt j x
  let U₀ : (Fin (X.rooms.size ν + m + 2) → ℂ) × ComplexSpace n := P.pointAt j x₀
  let t₀ : Fin (X.rooms.size ν + m + 2) := ⟨X.rooms.size ν + 1, by omega⟩
  let rslot : Fin m → Fin (X.rooms.size ν + m + 2) :=
    fun l => ⟨X.rooms.size ν + 2 + l.val, by omega⟩
  have hratioEq :
      (∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * U.1 (rslot l)) -
          ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * U₀.1 (rslot l) =
        ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * (U.1 (rslot l) - U₀.1 (rslot l)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hratio :
      ‖(∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * U.1 (rslot l)) -
          ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * U₀.1 (rslot l)‖ ≤ H / 4 := by
    rw [hratioEq]
    calc
      ‖∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * (U.1 (rslot l) - U₀.1 (rslot l))‖ ≤
          ∑ l : Fin m, ‖(mixedRatioCoeff A l : ℂ) * (U.1 (rslot l) - U₀.1 (rslot l))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ l : Fin m, |mixedRatioCoeff A l| * δ := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_mul, hratioCoeff]
        have hslot : ‖U.1 (rslot l) - U₀.1 (rslot l)‖ ≤ δ := by
          simpa [P, U, U₀, rslot, MotionPresentation.pointAt, MotionPresentation.Early] using
            hpointDiff (rslot l)
        exact mul_le_mul_of_nonneg_left hslot (abs_nonneg _)
      _ = R₀ * δ := by dsimp [R₀]; rw [Finset.sum_mul]
      _ ≤ H / 4 := by
        dsimp [δ, H]
        calc
          R₀ * (ε * Real.exp (c * s) * B₀) = ε * Real.exp (c * s) * (R₀ * B₀) := by ring
          _ ≤ ε * Real.exp (c * s) * (κ / 4) :=
            mul_le_mul_of_nonneg_left hRB (mul_nonneg hε (Real.exp_nonneg _))
          _ = ε * κ * Real.exp (c * s) / 4 := by ring
  have hslotDiff0 : ‖U.1 t₀ - U₀.1 t₀‖ ≤ δ := by
    simpa [P, U, U₀, t₀, MotionPresentation.pointAt, MotionPresentation.Early] using hpointDiff t₀
  have hslotNorm0 : ‖U.1 t₀‖ ≤ |K₁| * Real.exp (c * s) * Real.exp 1 := by
    simpa [P, U, t₀, MotionPresentation.pointAt] using hpointNormUniform t₀
  have hclockCentre : ‖(X.data.clock 0).value U₀.2‖ ≤ |K₀| := by
    simpa [P, U₀, MotionPresentation.pointAt] using hclockAbs
  have hclockMove : ‖(X.data.clock 0).value U.2 - (X.data.clock 0).value U₀.2‖ ≤ ε := by
    simpa [P, U, U₀, MotionPresentation.pointAt] using hclockDiff
  -- the clock term `o_L h₀` of `Θ` (no division by the leading coefficient)
  have hclockTerm :
      ‖(X.data.clock 0).value U.2 * U.1 t₀ - (X.data.clock 0).value U₀.2 * U₀.1 t₀‖ ≤ H / 2 := by
    have hdecomp :
        (X.data.clock 0).value U.2 * U.1 t₀ - (X.data.clock 0).value U₀.2 * U₀.1 t₀ =
          ((X.data.clock 0).value U.2 - (X.data.clock 0).value U₀.2) * U.1 t₀ +
            (X.data.clock 0).value U₀.2 * (U.1 t₀ - U₀.1 t₀) := by ring
    rw [hdecomp]
    have hsum : ‖((X.data.clock 0).value U.2 - (X.data.clock 0).value U₀.2) * U.1 t₀ +
          (X.data.clock 0).value U₀.2 * (U.1 t₀ - U₀.1 t₀)‖ ≤
        ε * (|K₁| * Real.exp (c * s) * Real.exp 1) + |K₀| * δ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul hclockMove hslotNorm0 (norm_nonneg _) hε
      · rw [norm_mul]
        exact mul_le_mul hclockCentre hslotDiff0 (norm_nonneg _) (abs_nonneg _)
    refine hsum.trans ?_
    have hkey' : ε * (|K₁| * Real.exp (c * s) * Real.exp 1) + |K₀| * δ =
        (ε * Real.exp (c * s)) * (|K₁| * Real.exp 1 + |K₀| * B₀) := by
      dsimp [δ]
      ring
    rw [hkey']
    calc
      (ε * Real.exp (c * s)) * (|K₁| * Real.exp 1 + |K₀| * B₀) ≤
          (ε * Real.exp (c * s)) * (κ / 2) :=
        mul_le_mul_of_nonneg_left hkey (mul_nonneg hε (Real.exp_nonneg _))
      _ = H / 2 := by
        dsimp [H]
        ring
  have htheta :
      ‖mixedTheta X.data (X.rooms.size ν) U - mixedTheta X.data (X.rooms.size ν) U₀‖ ≤ H := by
    unfold mixedTheta
    have hdecomp :
        ((∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * U.1 (rslot l)) +
            (X.data.clock 0).value U.2 * U.1 t₀) -
          ((∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * U₀.1 (rslot l)) +
            (X.data.clock 0).value U₀.2 * U₀.1 t₀) =
        ((∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * U.1 (rslot l)) -
            ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * U₀.1 (rslot l)) +
          ((X.data.clock 0).value U.2 * U.1 t₀ - (X.data.clock 0).value U₀.2 * U₀.1 t₀) := by
      ring
    simp only [rslot, t₀] at hdecomp
    rw [hdecomp]
    calc
      ‖((∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * U.1 (rslot l)) -
          ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * U₀.1 (rslot l)) +
          ((X.data.clock 0).value U.2 * U.1 t₀ - (X.data.clock 0).value U₀.2 * U₀.1 t₀)‖ ≤
        ‖(∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * U.1 (rslot l)) -
            ∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * U₀.1 (rslot l)‖ +
          ‖(X.data.clock 0).value U.2 * U.1 t₀ - (X.data.clock 0).value U₀.2 * U₀.1 t₀‖ :=
        norm_add_le _ _
      _ ≤ H / 4 + H / 2 := add_le_add hratio hclockTerm
      _ ≤ H := by linarith
  have hPpoint (z : ComplexSpace (n + k)) :
      P.pointAt j z = (X.rooms.presentation ν hν).pointAt j z := by
    rfl
  constructor
  · intro t
    rw [← hPpoint x, ← hPpoint x₀]
    exact hpointDiffH t
  · rw [← hPpoint x, ← hPpoint x₀]
    exact htheta

end Hilbert16.MixedLayers
