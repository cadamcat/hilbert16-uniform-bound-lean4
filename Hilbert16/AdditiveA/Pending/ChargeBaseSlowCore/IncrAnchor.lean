import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ChargeSeries
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.NeighborCore
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.GraphAnchorWide
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrCongr
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrPath
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrTail
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrTrunc
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.PrincipalArgs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.SlopeTruncationDeriv
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.SlowPartDeriv
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.AdditiveA.Pending.ProfilesAgree
import Hilbert16.AdditiveA.Pending.SlopeLipschitz
import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Entry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Neighbouring anchors of the slow increment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private lemma innerOuterModulus_ge {S : AdditiveASpec} (L : AdditiveALateralLinearization S) (R : ℝ) :
    2 * R ≤ innerOuterModulus L R ∧ 4 * L.geometry.threshold + 8 ≤ innerOuterModulus L R := by
  unfold innerOuterModulus
  exact ⟨le_max_left _ _, le_max_right _ _⟩

private lemma innerOuterModulus_mono {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {R R' : ℝ}
    (hRR : R ≤ R') : innerOuterModulus L R ≤ innerOuterModulus L R' := by
  unfold innerOuterModulus
  have h : 2 * R ≤ 2 * R' := by linarith
  exact max_le (h.trans (le_max_left _ _)) (le_max_right _ _)

private lemma innerOuterModulus_cap {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {q : ℂ} {R R' : ℝ}
    (hRR : R ≤ R') (hq : L.geometry.threshold + 2 < ‖q‖) :
    innerOuterModulus L R ≤ 2 * R' ∨ innerOuterModulus L R ≤ 4 * ‖q‖ := by
  unfold innerOuterModulus
  by_cases h : 4 * L.geometry.threshold + 8 ≤ 2 * R'
  · exact Or.inl (max_le (by linarith) h)
  · have h' := not_le.mp h
    exact Or.inr (max_le (by linarith) (by linarith))

private lemma innerOuterModulus_le_abs {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {R : ℝ}
    (hR0 : 0 ≤ R) : innerOuterModulus L R ≤ 2 * R + |4 * L.geometry.threshold + 8| := by
  unfold innerOuterModulus
  exact max_le (by linarith [abs_nonneg (4 * L.geometry.threshold + 8)])
    (by linarith [le_abs_self (4 * L.geometry.threshold + 8)])

private lemma innerOuterModulus_le_sixteen {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {R R' : ℝ}
    (hR0 : 0 ≤ R) (hRR' : R' ≤ 2 * R) : innerOuterModulus L R' ≤ 16 * innerOuterModulus L R := by
  have hA := le_max_left (2 * R) (4 * L.geometry.threshold + 8)
  have hB := le_max_right (2 * R) (4 * L.geometry.threshold + 8)
  unfold innerOuterModulus
  exact max_le (by linarith) (by linarith)

private lemma innerModulus_window {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {q : ℂ} {R R₀ : ℝ}
    (hq0 : 0 < ‖q‖) (hq : L.geometry.threshold < ‖q‖) (hqR : ‖q‖ < innerOuterModulus L R)
    (hR₀ : innerOuterModulus L R ≤ R₀) :
    L.geometry.threshold < innerModulus L q R ∧ ‖q‖ / 4 < innerModulus L q R ∧
      innerModulus L q R < ‖q‖ ∧ 4 * innerModulus L q R < R₀ := by
  have hθR := (innerOuterModulus_ge L R).2
  have hb1 : L.geometry.threshold < min ‖q‖ (innerOuterModulus L R / 4) := lt_min hq (by linarith)
  have hb2 : ‖q‖ / 4 < min ‖q‖ (innerOuterModulus L R / 4) := lt_min (by linarith) (by linarith)
  have hab := max_lt hb1 hb2
  have h1 := le_max_left L.geometry.threshold (‖q‖ / 4)
  have h2 := le_max_right L.geometry.threshold (‖q‖ / 4)
  have h3 := min_le_left ‖q‖ (innerOuterModulus L R / 4)
  have h4 := min_le_right ‖q‖ (innerOuterModulus L R / 4)
  unfold innerModulus
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma innerModulus_mono {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {q : ℂ} {R R' : ℝ}
    (hRR : R ≤ R') : innerModulus L q R ≤ innerModulus L q R' := by
  have h := innerOuterModulus_mono L hRR
  unfold innerModulus
  have hdiv : innerOuterModulus L R / 4 ≤ innerOuterModulus L R' / 4 := by linarith
  have hmin : min ‖q‖ (innerOuterModulus L R / 4) ≤ min ‖q‖ (innerOuterModulus L R' / 4) :=
    min_le_min_left ‖q‖ hdiv
  linarith [hmin]

private lemma mem_additivePolygon_of_norm_lt {factor slope obstacle tilt p R : ℝ} {upper : Bool} {w : ℂ}
    (hf : 8 < factor) (hs : 2 < slope) (hR : ‖w‖ < R)
    (hob : obstacle * p - tilt * |w.re| < (if upper then w.im else -w.im)) :
    w ∈ additivePolygon factor slope obstacle tilt p R upper := by
  have hre := Complex.abs_re_le_norm w
  have him := Complex.abs_im_le_norm w
  have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg w) hR
  have hwR : |w.re| < R := lt_of_le_of_lt hre hR
  have hwI : |w.im| < R := lt_of_le_of_lt him hR
  have h8 : 8 * R < factor * R := by nlinarith
  have hfR : R < factor * R := by linarith
  have hX : 7 * R < factor * R - |w.re| := by linarith
  have hY : 14 * R < slope * (factor * R - |w.re|) := by
    nlinarith [mul_lt_mul_of_pos_right hs (by linarith : (0:ℝ) < factor * R - |w.re|)]
  refine ⟨?_, ?_, ?_, hob⟩
  · linarith [neg_abs_le w.re]
  · linarith [le_abs_self w.re]
  · linarith

private lemma real_mem_additivePolygon (G : AdditiveLateralGeometry) (upper : Bool)
    {q₀ R₀ : ℝ} {R : ℝ} (hR1 : 0 < R) (hRR : R < R₀) (hq₀ : q₀ < 2 * R) :
    (R : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper := by
  have hnorm : ‖(R : ℂ)‖ = R := by
    rw [Complex.norm_real, Real.norm_of_nonneg hR1.le]
  have hif : (if upper then (R : ℂ).im else -(R : ℂ).im) = 0 := by
    cases upper <;> simp [Complex.ofReal_im]
  have hob : G.obstacle * q₀ - G.tilt * |(R : ℂ).re| < (if upper then (R : ℂ).im else -(R : ℂ).im) := by
    rw [Complex.ofReal_re, abs_of_pos hR1, hif]
    by_cases hq : 0 ≤ q₀
    · have ho := G.obstacle_small
      have hp := G.obstacle_positive
      have ht := G.tilt_positive
      nlinarith
    · have hq' : q₀ < 0 := not_le.mp hq
      have h1 : G.obstacle * q₀ < 0 := mul_neg_of_pos_of_neg G.obstacle_positive hq'
      have h2 : 0 < G.tilt * R := mul_pos G.tilt_positive hR1
      linarith
  exact mem_additivePolygon_of_norm_lt G.factor_large G.slope_large (by rw [hnorm]; exact hRR) hob

private lemma incrAnchor_first_deriv {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    (upper : Bool) {q₀ R₁ R₂ : ℝ} (hq₀ : L.geometry.threshold < q₀) (hR₁ : 4 * q₀ < R₁)
    (hR₂ : 4 * q₀ < R₂) {q : ℂ} (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hmem₁ : q / 2 ∈ L.geometry.innerRoom upper q₀ R₁)
    (hmem₂ : q / 2 ∈ L.geometry.innerRoom upper q₀ R₂)
    (ha₁ : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₁)
    (ha₂ : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₂)
    {ζ : ℂ} (hζ₁ : ζ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₁ upper)
    (hζ₂ : ζ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₂ upper) :
    HasDerivAt (fun w => canonicalPrimitive L upper q₀ R₁ (q / 2, w, a) - canonicalPrimitive L upper q₀ R₂ (q / 2, w, a))
      (additiveALinearSlope L.geometry S upper q₀ R₁ (q / 2, ζ, a) (L.graph upper q₀ R₁ (q / 2, ζ, a)) -
       additiveALinearSlope L.geometry S upper q₀ R₂ (q / 2, ζ, a) (L.graph upper q₀ R₂ (q / 2, ζ, a))) ζ := by
  have hd1 := (canonicalPrimitive_spec L upper hq₀ hR₁).2 (q / 2, ζ, a) ⟨hmem₁, hζ₁, ha₁⟩
  have hd2 := (canonicalPrimitive_spec L upper hq₀ hR₂).2 (q / 2, ζ, a) ⟨hmem₂, hζ₂, ha₂⟩
  exact hd1.sub hd2

private lemma segment_mean_bound {F F' : ℂ → ℂ} {p q : ℂ} {C : ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' (p + (t : ℂ) * (q - p))) (p + (t : ℂ) * (q - p)))
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖F' (p + (t : ℂ) * (q - p))‖ ≤ C) :
    ‖F q - F p‖ ≤ C * ‖q - p‖ := by
  have hgd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => F (p + (y : ℂ) * (q - p)))
      (F' (p + (t : ℂ) * (q - p)) * (q - p)) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℂ => p + s * (q - p)) (q - p) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (q - p)).const_add p
    exact HasDerivAt.comp_ofReal ((hd t ht).comp (t : ℂ) hline)
  have key := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun y : ℝ => F (p + (y : ℂ) * (q - p)))
    (f' := fun t : ℝ => F' (p + (t : ℂ) * (q - p)) * (q - p)) (C := C * ‖q - p‖) (a := 0) (b := 1)
    (fun t ht => (hgd t ht).hasDerivWithinAt)
    (fun t ht => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbd t ⟨ht.1, ht.2.le⟩) (norm_nonneg _))
    1 ⟨zero_le_one, le_rfl⟩
  simpa using key

private lemma radial_tail_bound {F F' : ℝ → ℂ} {a b : ℝ} {J : ℕ} {M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hJ : 1 ≤ J) (hM : 0 ≤ M) (hd : ∀ s ∈ Icc a b, HasDerivAt F (F' s) s)
    (hbd : ∀ s ∈ Icc a b, ‖F' s‖ ≤ M * (s ^ (J + 1))⁻¹) :
    ‖F b - F a‖ ≤ M * (a ^ J)⁻¹ := by
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := ⟨J - 1, by omega⟩
  have hpos : ∀ s ∈ Icc a b, 0 < s := fun s hs => lt_of_lt_of_le ha hs.1
  have hBd : ∀ s : ℝ, 0 < s → HasDerivAt (fun t : ℝ => M * ((a ^ (n + 1))⁻¹ - (t ^ (n + 1))⁻¹))
      (M * (((n + 1 : ℕ) : ℝ) * (s ^ (n + 1 + 1))⁻¹)) s := by
    intro s hs
    have h1 : HasDerivAt (fun t : ℝ => (t ^ (n + 1))⁻¹)
        (-(((n + 1 : ℕ) : ℝ) * s ^ (n + 1 - 1)) / (s ^ (n + 1)) ^ 2) s :=
      ((hasDerivAt_pow (n + 1) s).inv (pow_ne_zero _ hs.ne'))
    have h2 := (h1.const_sub (a ^ (n + 1))⁻¹).const_mul M
    convert h2 using 1
    have hs0 : s ≠ 0 := hs.ne'
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  have hF : ContinuousOn (fun t => F t - F a) (Icc a b) := by
    intro t ht
    exact ((hd t ht).continuousAt.sub continuousAt_const).continuousWithinAt
  have hB : ContinuousOn (fun t : ℝ => M * ((a ^ (n + 1))⁻¹ - (t ^ (n + 1))⁻¹)) (Icc a b) := by
    intro t ht
    exact ((hBd t (hpos t ht)).continuousAt).continuousWithinAt
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t => F t - F a) (f' := F')
    (B := fun t : ℝ => M * ((a ^ (n + 1))⁻¹ - (t ^ (n + 1))⁻¹))
    (B' := fun t : ℝ => M * (((n + 1 : ℕ) : ℝ) * (t ^ (n + 1 + 1))⁻¹))
    (a := a) (b := b) hF
    (fun t ht => ((hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt (s := Ici t)).sub_const (F a))
    (by simp)
    hB
    (fun t ht => (hBd t (hpos t ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt)
    (fun t ht => by
      have hpow : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
      have hq : 0 ≤ (t ^ (n + 1 + 1))⁻¹ := by
        have := hpos t ⟨ht.1, ht.2.le⟩
        positivity
      have := hbd t ⟨ht.1, ht.2.le⟩
      calc ‖F' t‖ ≤ M * (t ^ (n + 1 + 1))⁻¹ := this
        _ ≤ M * (((n + 1 : ℕ) : ℝ) * (t ^ (n + 1 + 1))⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ hM
          nlinarith)
  have h : ‖F b - F a‖ ≤ M * ((a ^ (n + 1))⁻¹ - (b ^ (n + 1))⁻¹) := key ⟨hab, le_rfl⟩
  have hb0 : 0 ≤ M * (b ^ (n + 1))⁻¹ := by
    have : (0 : ℝ) ≤ (b ^ (n + 1))⁻¹ := inv_nonneg.2 (pow_nonneg (hpos b ⟨hab, le_rfl⟩).le _)
    exact mul_nonneg hM this
  linarith

private lemma log_eq_log_two_add_log_half {q : ℂ} (hq : q ≠ 0) :
    Complex.log q = Complex.log 2 + Complex.log (q / 2) := by
  have hq2 : q / 2 ≠ 0 := div_ne_zero hq two_ne_zero
  have h := Complex.log_ofReal_mul (r := 2) (by norm_num) hq2
  have hc : ((2 : ℝ) : ℂ) * (q / 2) = q := by push_cast; ring
  rw [hc, Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)] at h
  simpa using h

private lemma inner_lateral_args_shift {S : AdditiveASpec} (G : AdditiveLateralGeometry) (upper : Bool)
    (q₀ R₀ : ℝ) {q z ζ : ℂ} (hq : q ≠ 0) (y : AdditiveABoundedPoint S)
    (hL : G.logarithm upper q₀ R₀ q = Complex.log q)
    (hLh : G.logarithm upper q₀ R₀ (q / 2) = Complex.log (q / 2)) :
    lateralFormalArguments G S upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y) =
      lateralFormalArguments G S upper q₀ R₀ (q, ζ, innerUnitAmplitudes S q z y) := by
  have hqh : q / 2 ≠ 0 := div_ne_zero hq two_ne_zero
  have hsplit := log_eq_log_two_add_log_half hq
  have hexh : Complex.exp (Complex.log (q / 2)) = q / 2 := Complex.exp_log hqh
  have hexq : Complex.exp (Complex.log q) = q := Complex.exp_log hq
  have hlast : Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) := rfl
  funext k
  unfold lateralFormalArguments
  refine Fin.addCases (fun k' => ?_) (fun i => ?_) k
  · simp only [Fin.append_left]
    unfold lateralSlowProfiles
    refine Fin.lastCases ?_ (fun j => ?_) k'
    · have hw : additiveSlowWeight S.slow (Fin.last S.slow.count) = -1 := by
        rw [hlast]; simp [additiveSlowWeight, Fin.append_right]
      have hAlast : innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) =
          2 * y.1 := by
        rw [hlast]; simp [innerAmplitudes]
      have hUlast : innerUnitAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) =
          y.1 := by
        rw [hlast]; simp [innerUnitAmplitudes]
      have hneg : ¬ (0 : ℚ) < -1 := by norm_num
      simp only [hw, hneg, ite_false, hAlast, hUlast]
      have e1 : Complex.exp (((-1 : ℚ) : ℂ) * (G.logarithm upper q₀ R₀ ζ - G.logarithm upper q₀ R₀ (q / 2))) =
          Complex.exp (-G.logarithm upper q₀ R₀ ζ) * (q / 2) := by
        rw [show ((-1 : ℚ) : ℂ) * (G.logarithm upper q₀ R₀ ζ - G.logarithm upper q₀ R₀ (q / 2)) =
          -G.logarithm upper q₀ R₀ ζ + G.logarithm upper q₀ R₀ (q / 2) by push_cast; ring,
          Complex.exp_add, hLh, hexh]
      have e2 : Complex.exp (((-1 : ℚ) : ℂ) * (G.logarithm upper q₀ R₀ ζ - G.logarithm upper q₀ R₀ q)) =
          Complex.exp (-G.logarithm upper q₀ R₀ ζ) * q := by
        rw [show ((-1 : ℚ) : ℂ) * (G.logarithm upper q₀ R₀ ζ - G.logarithm upper q₀ R₀ q) =
          -G.logarithm upper q₀ R₀ ζ + G.logarithm upper q₀ R₀ q by push_cast; ring,
          Complex.exp_add, hL, hexq]
      rw [e1, e2]
      ring
    · have hw : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        unfold additiveSlowWeight
        exact Fin.append_left _ _ j
      simp only [Fin.castSucc, hw, innerAmplitudes, innerUnitAmplitudes, Fin.append_left]
      rcases lt_trichotomy (S.slow.exponent j) 0 with h | h | h
      · have hnp : ¬ (0 : ℚ) < S.slow.exponent j := not_lt.2 h.le
        have hlog : G.logarithm upper q₀ R₀ ζ - G.logarithm upper q₀ R₀ (q / 2) =
            G.logarithm upper q₀ R₀ ζ - G.logarithm upper q₀ R₀ (q / 2) := rfl
        simp only [hnp, h, ite_true, ite_false, mul_one]
        rw [hL, hLh, hsplit]
        have hexp : Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (G.logarithm upper q₀ R₀ ζ -
            (Complex.log 2 + Complex.log (q / 2)))) =
            Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (G.logarithm upper q₀ R₀ ζ - Complex.log (q / 2))) *
              Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      · simp [h]
      · have hnn : ¬ S.slow.exponent j < 0 := not_lt.2 h.le
        simp only [h, hnn, ite_true, ite_false]
  · rw [Fin.append_right, Fin.append_right]
    simp [innerAmplitudes, innerUnitAmplitudes, Fin.append_right]

private lemma lateral_args_principal {S : AdditiveASpec} (G : AdditiveLateralGeometry) (upper : Bool) (q₀ R₀ : ℝ)
    {q w : ℂ} (u : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hw : G.logarithm upper q₀ R₀ w = Complex.log w) (hq : G.logarithm upper q₀ R₀ q = Complex.log q) :
    lateralFormalArguments G S upper q₀ R₀ (q, w, u) = principalFormalArguments S q w u := by
  funext k
  unfold lateralFormalArguments principalFormalArguments
  refine Fin.addCases (fun k' => ?_) (fun i => ?_) k
  · simp only [Fin.append_left]
    unfold lateralSlowProfiles
    simp only [hw, hq]
  · simp [Fin.append_right]

private lemma inner_Pt_at_R {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (J : ℕ) (upper : Bool)
    {q₀ R₀ : ℝ} {q : ℂ} (R : ℝ) (hR : 0 < R) (u : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hL : L.geometry.logarithm upper q₀ R₀ q = Complex.log q)
    (hLR : L.geometry.logarithm upper q₀ R₀ (R : ℂ) = Complex.log (R : ℂ)) :
    (P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ))).truncation 0 1 J
        (lateralFormalArguments L.geometry S upper q₀ R₀ (q, (R : ℂ), u))
        (L.geometry.logarithm upper q₀ R₀ (R : ℂ)) (L.geometry.logarithm upper q₀ R₀ q) =
      slopeTruncAt P J R q u := by
  unfold slopeTruncAt
  rw [lateral_args_principal L.geometry upper q₀ R₀ u hLR hL, hLR, hL, Complex.ofReal_log hR.le]

private lemma inner_last_profile {S : AdditiveASpec} (G : AdditiveLateralGeometry)
    (upper : Bool) (q' R : ℝ) (q z δ : ℂ)
    (ζ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hζ : ζ (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ)
    (hexq : Complex.exp (G.logarithm upper q' R q) = q)
    (hexz : Complex.exp (G.logarithm upper q' R z) = z) :
    lateralSlowProfiles G S.slow upper q' R (q, z, ζ) (Fin.last S.slow.count) = δ * q / z := by
  have hlast : Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) := rfl
  have hw : additiveSlowWeight S.slow (Fin.last S.slow.count) = -1 := by
    rw [hlast]; simp [additiveSlowWeight, Fin.append_right]
  have hneg : ¬ (0 : ℚ) < -1 := by norm_num
  have hexp : Complex.exp (((-1 : ℚ) : ℂ) * (G.logarithm upper q' R z - G.logarithm upper q' R q)) = q / z := by
    rw [show ((-1 : ℚ) : ℂ) * (G.logarithm upper q' R z - G.logarithm upper q' R q) =
        G.logarithm upper q' R q - G.logarithm upper q' R z by push_cast; ring,
      Complex.exp_sub, hexq, hexz]
  unfold lateralSlowProfiles
  dsimp only
  rw [hζ, hw, if_neg hneg, hexp]
  ring

private lemma inner_slowPart_hasDerivAt {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    (upper : Bool) {q₀ R₀ : ℝ} (hq₀ : L.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀)
    {q ζ : ℂ} (δ : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hx : (q / 2, ζ, a) ∈ lateralPolygonDomain L upper q₀ R₀)
    (hζre : 0 < ζ.re ∨ 0 < (if upper then ζ.im else -ζ.im))
    (hslot : a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ)
    (hqh : (q / 2) ∈ L.geometry.innerRoom upper q₀ R₀)
    (hζP : ζ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₀ upper) :
    HasDerivAt (fun w => slowPrimitivePart S (canonicalPrimitive L upper q₀ R₀) δ (q / 2) (q / 2, w, a))
      (L.entry .slope upper q₀ R₀ (q / 2, ζ, a) / ζ) ζ := by
  have hΛ := (canonicalPrimitive_spec L upper hq₀ hR₀).2
  have hd1 : HasDerivAt (fun w' : ℂ => canonicalPrimitive L upper q₀ R₀ (q / 2, w', a))
      (additiveALinearSlope L.geometry S upper q₀ R₀ (q / 2, ζ, a) (L.graph upper q₀ R₀ (q / 2, ζ, a))) ζ :=
    hΛ _ hx
  have hslit : ζ ∈ Complex.slitPlane := by
    rcases hζre with h | h
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl h)
    · refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
      cases upper <;> simp at h <;> linarith
  have hlog : HasDerivAt Complex.log ζ⁻¹ ζ := Complex.hasDerivAt_log hslit
  have hlin : HasDerivAt (fun w' : ℂ => w' + δ * (q / 2) * Complex.log w') (1 + δ * (q / 2) * ζ⁻¹) ζ :=
    (hasDerivAt_id ζ).add (hlog.const_mul (δ * (q / 2)))
  have hfull := hd1.sub (hlin.const_mul (S.sign : ℂ))
  have hexq : Complex.exp (L.geometry.logarithm upper q₀ R₀ (q / 2)) = q / 2 :=
    L.geometry.exponential upper q₀ R₀ (q / 2) hq₀ hR₀ (Or.inl (Or.inl hqh.1))
  have hexz : Complex.exp (L.geometry.logarithm upper q₀ R₀ ζ) = ζ :=
    L.geometry.exponential upper q₀ R₀ ζ hq₀ hR₀ (Or.inl (Or.inl hζP))
  have hlast := inner_last_profile L.geometry upper q₀ R₀ (q / 2) ζ δ a hslot hexq hexz
  refine hfull.congr_deriv ?_
  unfold additiveALinearSlope
  rw [hlast]
  simp only [AdditiveALateralLinearization.entry]
  ring

private lemma inner_F_hasDerivAt {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (upper : Bool)
    {q₀ R₀ : ℝ} (hq₀ : L.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀)
    {q z ζ : ℂ} (y : AdditiveABoundedPoint S) (J : ℕ) (hq : q ≠ 0)
    (hL : L.geometry.logarithm upper q₀ R₀ q = Complex.log q)
    (hLh : L.geometry.logarithm upper q₀ R₀ (q / 2) = Complex.log (q / 2))
    (hqh : q / 2 ∈ L.geometry.innerRoom upper q₀ R₀)
    (hIbox : (innerAmplitudes S q z y) ∈ radialProfileBox S.slow (complexify S.parameterCenter)
      L.profileRadius L.parameterRadius R₀)
    (hζP : ζ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₀ upper)
    (hζre : 0 < ζ.re)
    (hX : lateralFormalArguments L.geometry S upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y) ∈
      formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2)) :
    HasDerivAt (fun w : ℂ => slowPrimitivePart S (canonicalPrimitive L upper q₀ R₀) (2 * y.1) (q / 2)
        (q / 2, w, innerAmplitudes S q z y) -
      (P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ))).truncation 0 1 J
        (lateralFormalArguments L.geometry S upper q₀ R₀ (q, w, innerUnitAmplitudes S q z y))
        (L.geometry.logarithm upper q₀ R₀ w) (L.geometry.logarithm upper q₀ R₀ q))
      ((L.entry .slope upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y) -
        additiveASlowPartial L A.formal.coefficient .slope J upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y)) / ζ) ζ := by
  have hslot : innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
    rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) from rfl]
    simp [innerAmplitudes]
  have hx : (q / 2, ζ, innerAmplitudes S q z y) ∈ lateralPolygonDomain L upper q₀ R₀ :=
    ⟨hqh, hζP, hIbox⟩
  have hd1 := inner_slowPart_hasDerivAt upper hq₀ hR₀ (2 * y.1) (innerAmplitudes S q z y) hx (Or.inl hζre)
    hslot hqh hζP
  have hshift := inner_lateral_args_shift L.geometry upper q₀ R₀ (z := z) (ζ := ζ) hq y hL hLh
  have hxu : (q, ζ, innerUnitAmplitudes S q z y).2.1 ∈ L.geometry.domain upper q₀ R₀ :=
    Or.inl (Or.inl hζP)
  have hXu : lateralFormalArguments L.geometry S upper q₀ R₀ (q, ζ, innerUnitAmplitudes S q z y) ∈
      formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2) := by
    rw [← hshift]
    exact hX
  have hd2 := slopeTruncation_hasDerivAt P upper hq₀ hR₀ (q, ζ, innerUnitAmplitudes S q z y) hxu hXu J
  have hASP : additiveASlowPartial L A.formal.coefficient .slope J upper q₀ R₀
      (q, ζ, innerUnitAmplitudes S q z y) =
      additiveASlowPartial L A.formal.coefficient .slope J upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y) := by
    unfold additiveASlowPartial
    rw [hshift]
  have hdiff := hd1.sub hd2
  rw [hASP, sub_div] at *
  exact hdiff

private lemma slowPrimitivePart_cancel {S : AdditiveASpec}
    (Λ₁ Λ₂ : AdditiveLateralPoint S → ℂ) (δ q : ℂ) (p₁ p₂ : AdditiveLateralPoint S) :
    (slowPrimitivePart S Λ₁ δ q p₁ - slowPrimitivePart S Λ₁ δ q p₂) -
      (slowPrimitivePart S Λ₂ δ q p₁ - slowPrimitivePart S Λ₂ δ q p₂) =
    (Λ₁ p₁ - Λ₂ p₁) - (Λ₁ p₂ - Λ₂ p₂) := by
  simp only [slowPrimitivePart]
  ring

private lemma slope_diff_le_graph_diff {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    (upper : Bool) {q₀ R₁ R₂ : ℝ} (hq₀ : L.geometry.threshold < q₀) (hR₁ : 4 * q₀ < R₁)
    (hRR : R₁ ≤ R₂) {q ζ : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz : q / 2 ∈ L.geometry.innerRoom upper q₀ R₁)
    (hζ : ζ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₁ upper)
    (ha₁ : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₁)
    (ha₂ : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₂)
    (h1 : 1 ≤ ‖ζ‖) :
    ‖additiveALinearSlope L.geometry S upper q₀ R₁ (q / 2, ζ, a) (L.graph upper q₀ R₁ (q / 2, ζ, a)) -
       additiveALinearSlope L.geometry S upper q₀ R₂ (q / 2, ζ, a) (L.graph upper q₀ R₂ (q / 2, ζ, a))‖ ≤
      neighborCs S * ‖L.graph upper q₀ R₁ (q / 2, ζ, a) - L.graph upper q₀ R₂ (q / 2, ζ, a)‖ := by
  have hagree := lateral_profiles_agree L.geometry S upper hq₀ hR₁ hRR (x := (q / 2, ζ, a)) hz.1 hζ
  have hdom₁ : (q / 2, ζ, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₀ R₁ :=
    ⟨hz, Or.inl (Or.inl hζ), ha₁⟩
  have hfacts := polygon_facts L.geometry upper (by linarith [L.geometry.threshold_large]) hR₁
  have hmono := hfacts.2.2.2.2 R₂ hRR
  have hz₂ : q / 2 ∈ L.geometry.innerRoom upper q₀ R₂ :=
    ⟨hmono hz.1, hz.2.1, hz.2.2⟩
  have hζ₂ : ζ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₂ upper :=
    hmono hζ
  have hdom₂ : (q / 2, ζ, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q₀ R₂ :=
    ⟨hz₂, Or.inl (Or.inl hζ₂), ha₂⟩
  have hR₂ : 4 * q₀ < R₂ := by linarith
  have hv₁ := L.graph_small upper q₀ R₁ (q / 2, ζ, a) hq₀ hR₁ hdom₁
  have hv₂ := L.graph_small upper q₀ R₂ (q / 2, ζ, a) hq₀ hR₂ hdom₂
  have hrS : L.stateRadius < S.stateRadius / 4 := L.stateRadius_small
  have hr0 : 0 < L.stateRadius := L.stateRadius_positive
  have hlip := neighbor_slope_lipschitz L hq₀ hR₁ hdom₁ (L.graph upper q₀ R₁ (q / 2, ζ, a))
    (L.graph upper q₀ R₂ (q / 2, ζ, a)) (by linarith) (by linarith)
  unfold additiveALinearSlope
  have hprof : lateralSlowProfiles L.geometry S.slow upper q₀ R₁ (q / 2, ζ, a) (Fin.last S.slow.count) =
      lateralSlowProfiles L.geometry S.slow upper q₀ R₂ (q / 2, ζ, a) (Fin.last S.slow.count) := by
    rw [hagree.1]
  have hstate : additiveAStateSlope L.geometry S upper q₀ R₂ (q / 2, ζ, a) =
      additiveAStateSlope L.geometry S upper q₀ R₁ (q / 2, ζ, a) := by
    rw [hagree.2.2.2.1]
  rw [hprof, hstate]
  have hcancel : (S.sign : ℂ) * (1 + lateralSlowProfiles L.geometry S.slow upper q₀ R₂ (q / 2, ζ, a) (Fin.last S.slow.count)) +
      additiveAStateSlope L.geometry S upper q₀ R₁ (q / 2, ζ, a) (L.graph upper q₀ R₁ (q / 2, ζ, a)) / ζ -
      ((S.sign : ℂ) * (1 + lateralSlowProfiles L.geometry S.slow upper q₀ R₂ (q / 2, ζ, a) (Fin.last S.slow.count)) +
      additiveAStateSlope L.geometry S upper q₀ R₁ (q / 2, ζ, a) (L.graph upper q₀ R₂ (q / 2, ζ, a)) / ζ) =
      (additiveAStateSlope L.geometry S upper q₀ R₁ (q / 2, ζ, a) (L.graph upper q₀ R₁ (q / 2, ζ, a)) -
       additiveAStateSlope L.geometry S upper q₀ R₁ (q / 2, ζ, a) (L.graph upper q₀ R₂ (q / 2, ζ, a))) / ζ := by
    ring
  rw [hcancel, norm_div]
  have hpos : 0 < ‖ζ‖ := by linarith
  have hdiv : ‖additiveAStateSlope L.geometry S upper q₀ R₁ (q / 2, ζ, a) (L.graph upper q₀ R₁ (q / 2, ζ, a)) -
       additiveAStateSlope L.geometry S upper q₀ R₁ (q / 2, ζ, a) (L.graph upper q₀ R₂ (q / 2, ζ, a))‖ / ‖ζ‖ ≤
       ‖additiveAStateSlope L.geometry S upper q₀ R₁ (q / 2, ζ, a) (L.graph upper q₀ R₁ (q / 2, ζ, a)) -
       additiveAStateSlope L.geometry S upper q₀ R₁ (q / 2, ζ, a) (L.graph upper q₀ R₂ (q / 2, ζ, a))‖ := by
    exact div_le_self (norm_nonneg _) h1
  refine hdiv.trans ?_
  have hCs : 16 * S.field.bound / S.stateRadius ^ 2 = neighborCs S := rfl
  rw [← hCs]
  exact hlip

private lemma incrAnchor_first_geom_bound {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {Kn cg Pg : ℝ} (hKn : 0 ≤ Kn) (hcg : 0 < cg) (hPg : 0 < Pg)
    {R : ℝ} (hR1 : 1 ≤ R) :
    6 * R * (neighborCs S * (Kn * (1 + innerOuterModulus L R) ^ Pg * Real.exp (-cg * innerOuterModulus L R))) ≤
      (6 * (neighborCs S + 1) * Kn * (|4 * L.geometry.threshold + 8| + 3) ^ Pg + 1) *
        (1 + R) ^ (Pg + 1) * Real.exp (-(2 * cg) * R) := by
  have hR0 : 0 ≤ R := by linarith
  have h1R : 1 ≤ 1 + R := by linarith
  have h1R0 : 0 < 1 + R := by linarith
  have hR_le : R ≤ 1 + R := by linarith
  have hR1_ge := (innerOuterModulus_ge L R).1
  have hR1_le := innerOuterModulus_le_abs L hR0
  have hC0 : 0 ≤ |4 * L.geometry.threshold + 8| := abs_nonneg _
  have hC3 : 0 < |4 * L.geometry.threshold + 8| + 3 := by linarith
  have h1R1 : 1 + innerOuterModulus L R ≤ (|4 * L.geometry.threshold + 8| + 3) * (1 + R) := by
    calc 1 + innerOuterModulus L R ≤ 1 + (2 * R + |4 * L.geometry.threshold + 8|) := by linarith
      _ = 2 * (1 + R) - 1 + |4 * L.geometry.threshold + 8| := by ring
      _ ≤ 2 * (1 + R) + |4 * L.geometry.threshold + 8| * (1 + R) := by
        nlinarith
      _ ≤ (|4 * L.geometry.threshold + 8| + 3) * (1 + R) := by
        linarith
  have hR1_nonneg : 0 ≤ 1 + innerOuterModulus L R := by
    have := (innerOuterModulus_ge L R).1
    linarith
  have hpow : (1 + innerOuterModulus L R) ^ Pg ≤
      ((|4 * L.geometry.threshold + 8| + 3) * (1 + R)) ^ Pg :=
    Real.rpow_le_rpow hR1_nonneg h1R1 hPg.le
  rw [Real.mul_rpow (by linarith) h1R0.le] at hpow
  have hexp : Real.exp (-cg * innerOuterModulus L R) ≤ Real.exp (-(2 * cg) * R) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hCs : 0 ≤ neighborCs S := neighborCs_nonneg S
  have hA0 : 0 ≤ 6 * (neighborCs S + 1) * Kn * (|4 * L.geometry.threshold + 8| + 3) ^ Pg := by
    positivity
  have hprod : 6 * R * (neighborCs S * (Kn * (1 + innerOuterModulus L R) ^ Pg)) ≤
      (6 * (neighborCs S + 1) * Kn * (|4 * L.geometry.threshold + 8| + 3) ^ Pg) * (1 + R) ^ (Pg + 1) := by
    calc 6 * R * (neighborCs S * (Kn * (1 + innerOuterModulus L R) ^ Pg))
        ≤ 6 * (1 + R) * (neighborCs S * (Kn * ((|4 * L.geometry.threshold + 8| + 3) ^ Pg * (1 + R) ^ Pg))) := by
          gcongr
      _ = (6 * neighborCs S * Kn * (|4 * L.geometry.threshold + 8| + 3) ^ Pg) * ((1 + R) * (1 + R) ^ Pg) := by
          ring
      _ = (6 * neighborCs S * Kn * (|4 * L.geometry.threshold + 8| + 3) ^ Pg) * (1 + R) ^ (Pg + 1) := by
          rw [show (1 + R) * (1 + R) ^ Pg = (1 + R) ^ (Pg + 1) by
            rw [add_comm Pg 1, Real.rpow_add h1R0, Real.rpow_one]]
      _ ≤ (6 * (neighborCs S + 1) * Kn * (|4 * L.geometry.threshold + 8| + 3) ^ Pg) * (1 + R) ^ (Pg + 1) := by
          gcongr
          linarith
  calc 6 * R * (neighborCs S * (Kn * (1 + innerOuterModulus L R) ^ Pg * Real.exp (-cg * innerOuterModulus L R)))
      = (6 * R * (neighborCs S * (Kn * (1 + innerOuterModulus L R) ^ Pg))) * Real.exp (-cg * innerOuterModulus L R) := by ring
    _ ≤ ((6 * (neighborCs S + 1) * Kn * (|4 * L.geometry.threshold + 8| + 3) ^ Pg) * (1 + R) ^ (Pg + 1)) *
          Real.exp (-(2 * cg) * R) := by
        gcongr
    _ = (6 * (neighborCs S + 1) * Kn * (|4 * L.geometry.threshold + 8| + 3) ^ Pg) *
          (1 + R) ^ (Pg + 1) * Real.exp (-(2 * cg) * R) := by ring
    _ ≤ (6 * (neighborCs S + 1) * Kn * (|4 * L.geometry.threshold + 8| + 3) ^ Pg + 1) *
          (1 + R) ^ (Pg + 1) * Real.exp (-(2 * cg) * R) := by
        gcongr
        linarith

private lemma mem_uIcc_of_segment (R q : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * R + t * q ∈ uIcc R q := by
  rw [Set.mem_uIcc]
  rcases le_total R q with h | h
  · left
    constructor
    · calc R = (1 - t) * R + t * R := by ring
        _ ≤ (1 - t) * R + t * q := by nlinarith [ht.1, ht.2]
    · calc (1 - t) * R + t * q ≤ (1 - t) * q + t * q := by nlinarith [ht.1, ht.2]
        _ = q := by ring
  · right
    constructor
    · calc q = (1 - t) * q + t * q := by ring
        _ ≤ (1 - t) * R + t * q := by nlinarith [ht.1, ht.2]
    · calc (1 - t) * R + t * q ≤ (1 - t) * R + t * R := by nlinarith [ht.1, ht.2]
        _ = R := by ring


/-- Neighbouring anchors, path bracket: the difference of the two slope primitives (with their charge actions) at the inner
point, minus their difference at the real anchor, is exponentially small in the anchor. The two primitives have outer moduli
`innerOuterModulus L R ≤ innerOuterModulus L R' ≤ 2 innerOuterModulus L R` and the derivative of the slow part along the path is
the linear slope at the graph, whose difference at the two outer moduli is controlled by `lateral_graph_anchor_wide`.
Route: (1) change the inner modulus at the LARGER outer modulus `R₂ := innerOuterModulus L R'`:
`slowIncrement_congr` between `innerModulus L q R'` and `q₀ := innerModulus L q R` at `R₂` (`4 q₀ < innerOuterModulus L R ≤ R₂`, so both are
admissible at `R₂`; same inner point and clock). (2) At the fixed inner modulus `q₀` compare the outer moduli `R₁ := innerOuterModulus L R`
and `R₂` (`R₁ ≤ R₂ ≤ 2 R₁`): along the path `[R, ‖q‖] ∪ [‖q‖, q]` (points from `incrPath_geometry` at anchor `R`, `R₀ = R₁`; moduli
`≤ max (R, ‖q‖) ≤ 2 R ≤ R₁`, principal side) the derivatives of the two slow parts are the slope entries over `ζ` (as in `inner_slowPart_hasDerivAt` of IncrComparison.lean); the slope entries differ by the state-slope Lipschitz constant (`neighbor_slope_lipschitz`,
as used in NeighborTransformComplex.lean) times the graph difference, `≤ Kn (1 + R₁)^P e^{-c R₁}` by `lateral_graph_anchor_wide`
(inner clock `q/2`, angle condition from the inner room and `α₀ ≤ tilt/64`, small correction: `innerPoint_correction`,
`room_correction_le`; box at `R₂` from `innerPoint_mem` at anchor `R'`); mean value inequality, length `≤ 3 R`, `‖ζ‖ ≥ ‖q‖/2 ≥ 1`.
Source: `06-additive.tex:813–826`. -/
private theorem incrAnchor_first {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ c A P' : ℝ, 0 < c ∧ 0 < A ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖(slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R) (innerOuterModulus L R))
                (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
                (innerPoint S q z (additiveAComplexBoundedCLM C w))
              - slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R) (innerOuterModulus L R))
                (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
                (q / 2, (R : ℂ), innerAmplitudes S q z (additiveAComplexBoundedCLM C w)))
            - (slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R') (innerOuterModulus L R'))
                (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
                (innerPoint S q z (additiveAComplexBoundedCLM C w))
              - slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R') (innerOuterModulus L R'))
                (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
                (q / 2, (R : ℂ), innerAmplitudes S q z (additiveAComplexBoundedCLM C w)))‖ ≤
            A * (1 + R) ^ P' * Real.exp (-c * R) := by
  intro d r room
  obtain ⟨Kn, cg, Pg, hKn, hcg, hPg, hwide⟩ := lateral_graph_anchor_wide L
  refine ⟨1, one_pos, fun ε hε _ => ?_⟩
  have hA_pos : 0 < 6 * (neighborCs S + 1) * Kn * (|4 * L.geometry.threshold + 8| + 3) ^ Pg + 1 := by
    have h1 : 0 ≤ neighborCs S := neighborCs_nonneg S
    have h2 : 0 < |4 * L.geometry.threshold + 8| + 3 := by linarith [abs_nonneg (4 * L.geometry.threshold + 8)]
    have h3 : 0 ≤ (|4 * L.geometry.threshold + 8| + 3) ^ Pg := Real.rpow_nonneg h2.le Pg
    have h4 : 0 ≤ 6 * (neighborCs S + 1) * Kn * (|4 * L.geometry.threshold + 8| + 3) ^ Pg := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hKn.le) h3
    linarith
  refine ⟨2 * cg, 6 * (neighborCs S + 1) * Kn * (|4 * L.geometry.threshold + 8| + 3) ^ Pg + 1, Pg + 1,
    by positivity, hA_pos, by linarith, ?_⟩
  intro R R' q z w hR1 hRR hR2 hq hqR hzr hw hzd
  have hR0 : 0 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hR'pos : 0 < R' := by linarith
  have hθ1 : 1 < θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  have hq_re : θ₀ < q.re := hq.1
  have hq_re_norm : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hq0 : 0 < ‖q‖ := lt_of_lt_of_le (by linarith) hq_re_norm
  have hq_thr2 : L.geometry.threshold + 2 < ‖q‖ := by
    have : L.geometry.threshold + 2 ≤ θ₀ := by linarith [le_max_right 1 L.geometry.threshold]
    linarith [hq_re, hq_re_norm]
  have hq_thr : L.geometry.threshold < ‖q‖ := by linarith [hq_thr2]
  set q₀ := innerModulus L q R with hq₀def
  set q₀' := innerModulus L q R' with hq₀'def
  set R₁ := innerOuterModulus L R with hR₁def
  set R₂ := innerOuterModulus L R' with hR₂def
  set y := additiveAComplexBoundedCLM C w with hydef
  set a := innerAmplitudes S q z y with hadef
  have hqR₁ : ‖q‖ < R₁ := by
    have := (innerOuterModulus_ge L R).1
    linarith
  have hqR₂ : ‖q‖ < R₂ := by
    have := (innerOuterModulus_ge L R').1
    linarith
  have hwin := innerModulus_window L hq0 hq_thr hqR₁ le_rfl
  have hwin' := innerModulus_window L hq0 hq_thr hqR₂ le_rfl
  have hRR₁ : R < R₁ := by
    have := (innerOuterModulus_ge L R).1
    linarith
  have hRR₂ : R' < R₂ := by
    have := (innerOuterModulus_ge L R').1
    linarith
  have hR₁R₂ : R₁ ≤ R₂ := innerOuterModulus_mono L hRR
  have hq₀q₀' : q₀ ≤ q₀' := innerModulus_mono L hRR
  have hR₂16 : R₂ ≤ 16 * R₁ := innerOuterModulus_le_sixteen L hR0 (by linarith)
  have hIV : InnerValid θ₀ α₀ upper d r R q z := ⟨hq, hqR, hzr, by nlinarith⟩
  have hIV' : InnerValid θ₀ α₀ upper d r R' q z := ⟨hq, by linarith, hzr, hzd⟩
  have hadm : InnerAdmissible L q q₀ R₁ := ⟨hwin.1, hwin.2.1, hwin.2.2.1, hwin.2.2.2⟩
  have hadm' : InnerAdmissible L q q₀' R₂ := ⟨hwin'.1, hwin'.2.1, hwin'.2.2.1, hwin'.2.2.2⟩
  have hcap := innerOuterModulus_cap (q := q) (R := R) (R' := R) L le_rfl hq_thr2
  have hcap' := innerOuterModulus_cap (q := q) (R := R') (R' := R') L le_rfl hq_thr2
  have hmem₁ := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R R q₀ R₁ q z w
    hIV hw hadm hcap
  have hmem₂ := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R' R' q₀' R₂ q z w
    hIV' hw hadm' hcap'
  have hz₁ : q / 2 ∈ L.geometry.innerRoom upper q₀ R₁ := hmem₁.1.1
  have hz₂ : q / 2 ∈ L.geometry.innerRoom upper q₀' R₂ := hmem₂.1.1
  have ha₁ : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₁ := hmem₁.1.2.2
  have ha₂ : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₂ := hmem₂.1.2.2
  have hRR₂ : R' < R₂ := by
    have : 2 * R' ≤ R₂ := le_max_left (2 * R') (4 * L.geometry.threshold + 8)
    linarith
  have hqR₂ : ‖q‖ < R₂ := by
    have : 2 * R' ≤ R₂ := le_max_left (2 * R') (4 * L.geometry.threshold + 8)
    linarith [hIV'.2.1]
  obtain ⟨hqpoly₂, -, -, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R'
    q₀' R₂ q z w hIV' hw hadm' hcap' hRR₂ hqR₂ q (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by push_cast; ring⟩)
  have hfacts := polygon_facts L.geometry upper (by linarith [L.geometry.threshold_large]) hwin.2.2.2
  have hmono := hfacts.2.2.2.2 R₂ hR₁R₂
  have hz₂_q₀ : q / 2 ∈ L.geometry.innerRoom upper q₀ R₂ :=
    ⟨hmono hz₁.1, hz₁.2.1, hz₁.2.2⟩
  have hmaxq : max q₀' q₀ = q₀' := max_eq_left hq₀q₀'
  have hR_poly₂ : (R : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀' R₂ upper :=
    real_mem_additivePolygon L.geometry upper hRpos (by linarith) (by linarith [hwin'.2.2.1])
  have hq_re_pos : 0 < q.re := by linarith
  have hcongr := slowIncrement_congr L upper hwin'.1 hwin'.2.2.2 hwin.1 (by linarith [hwin.2.2.2, hR₁R₂])
    (z₁ := q / 2) (z₂ := q / 2) (δ₁ := 2 * y.1) (δ₂ := 2 * y.1) (a₁ := a) (a₂ := a)
    hz₂ hz₂_q₀ (by linarith) (by linarith) ha₂ ha₂
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) rfl
    (by rw [hmaxq]; exact hqpoly₂)
    (by rw [hmaxq]; exact hR_poly₂)
    hq_re_pos (by simp only [Complex.ofReal_re]; exact hRpos)
  have hpt_eq : innerPoint S q z (additiveAComplexBoundedCLM C w) = (q / 2, q, a) := rfl
  rw [hpt_eq, hcongr]
  have hcancel := slowPrimitivePart_cancel (canonicalPrimitive L upper q₀ R₁) (canonicalPrimitive L upper q₀ R₂)
    (2 * y.1) (q / 2) (q / 2, q, a) (q / 2, (R : ℂ), a)
  rw [hcancel]
  set G : ℂ → ℂ := fun w' => canonicalPrimitive L upper q₀ R₁ (q / 2, w', a) - canonicalPrimitive L upper q₀ R₂ (q / 2, w', a) with hGdef
  have hG_pt : canonicalPrimitive L upper q₀ R₁ (q / 2, q, a) - canonicalPrimitive L upper q₀ R₂ (q / 2, q, a) = G q := rfl
  have hG_rt : canonicalPrimitive L upper q₀ R₁ (q / 2, (R : ℂ), a) - canonicalPrimitive L upper q₀ R₂ (q / 2, (R : ℂ), a) = G (R : ℂ) := rfl
  rw [hG_pt, hG_rt]
  have hGsplit : G q - G (R : ℂ) = (G q - G (‖q‖ : ℂ)) + (G (‖q‖ : ℂ) - G (R : ℂ)) := by ring
  rw [hGsplit]
  refine le_trans (norm_add_le _ _) ?_
  have hpath := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R q₀ R₁ q z w hIV hw hadm hcap hRR₁ hqR₁
  set C_deriv := neighborCs S * (Kn * (1 + R₁) ^ Pg * Real.exp (-cg * R₁)) with hC_deriv_def
  have hC0 : 0 ≤ C_deriv := by
    dsimp [C_deriv]
    exact mul_nonneg (neighborCs_nonneg S)
      (mul_nonneg (mul_nonneg hKn.le (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le)
  have hseg1 : ‖G q - G (‖q‖ : ℂ)‖ ≤ C_deriv * (4 * R) := by
    have hqlen : ‖q - (‖q‖ : ℂ)‖ ≤ 4 * R := by
      calc ‖q - (‖q‖ : ℂ)‖ ≤ ‖q‖ + ‖(‖q‖ : ℂ)‖ := norm_sub_le _ _
        _ = 2 * ‖q‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q)]; ring
        _ ≤ 4 * R := by linarith
    have hbd1 := segment_mean_bound (F := G) (F' := fun ζ =>
        additiveALinearSlope L.geometry S upper q₀ R₁ (q / 2, ζ, a) (L.graph upper q₀ R₁ (q / 2, ζ, a)) -
        additiveALinearSlope L.geometry S upper q₀ R₂ (q / 2, ζ, a) (L.graph upper q₀ R₂ (q / 2, ζ, a)))
      (p := (‖q‖ : ℂ)) (q := q) (C := C_deriv)
      (fun t ht => by
        set ζ := (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ)) with hζdef
        have hζ_geom := hpath ζ (Or.inr ⟨t, ht, rfl⟩)
        have hζpoly₁ := hζ_geom.1
        have hζpoly₂ := hmono hζpoly₁
        exact incrAnchor_first_deriv upper hwin.1 hwin.2.2.2 (by linarith) a hz₁ hz₂_q₀ ha₁ ha₂ hζpoly₁ hζpoly₂)
      (fun t ht => by
        set ζ := (‖q‖ : ℂ) + (t : ℂ) * (q - (‖q‖ : ℂ)) with hζdef
        have hζ_geom := hpath ζ (Or.inr ⟨t, ht, rfl⟩)
        have hζpoly₁ := hζ_geom.1
        have hζpoly₂ := hmono hζpoly₁
        have h1 : 1 ≤ ‖ζ‖ := by linarith [hζ_geom.2.2.1, hq_thr, L.geometry.threshold_large]
        have hslope := slope_diff_le_graph_diff L upper hwin.1 hwin.2.2.2 hR₁R₂ hz₁ hζpoly₁ ha₁ ha₂ h1
        have hζle : ‖ζ‖ ≤ R₁ := by
          have hζn : ‖ζ‖ ≤ ‖q‖ := by
            calc ‖ζ‖ ≤ (1 - t) * ‖q‖ + t * ‖q‖ := by
                  have hcvx : ζ = ((1 - t : ℝ) : ℂ) * (‖q‖ : ℂ) + (t : ℂ) * q := by
                    push_cast; ring
                  rw [hcvx]
                  refine le_trans (norm_add_le _ _) ?_
                  rw [norm_mul, norm_mul]
                  have h1 : ‖((1 - t : ℝ) : ℂ)‖ = 1 - t := by
                    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
                  have h2 : ‖(‖q‖ : ℂ)‖ = ‖q‖ := by
                    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q)]
                  have h3 : ‖(t : ℂ)‖ = t := by
                    rw [Complex.norm_real, Real.norm_of_nonneg ht.1]
                  rw [h1, h2, h3]
              _ = ‖q‖ := by ring
          linarith
        have hg := hwide upper q₀ R₁ R₂ (q / 2) ζ a hwin.1 hwin.2.2.2 hR₁R₂ hR₂16 hz₁ hζpoly₁ hζ_geom.2.1 hζle ha₂
        refine le_trans hslope ?_
        exact mul_le_mul_of_nonneg_left hg (neighborCs_nonneg S))
    calc ‖G q - G (‖q‖ : ℂ)‖ ≤ C_deriv * ‖q - (‖q‖ : ℂ)‖ := hbd1
      _ ≤ C_deriv * (4 * R) := mul_le_mul_of_nonneg_left hqlen hC0
  have hseg2 : ‖G (‖q‖ : ℂ) - G (R : ℂ)‖ ≤ C_deriv * (2 * R) := by
    have hRlen : ‖(‖q‖ : ℂ) - (R : ℂ)‖ ≤ 2 * R := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith [hIV.2.1, norm_nonneg q, hR0]
    have hbd2 := segment_mean_bound (F := G) (F' := fun ζ =>
        additiveALinearSlope L.geometry S upper q₀ R₁ (q / 2, ζ, a) (L.graph upper q₀ R₁ (q / 2, ζ, a)) -
        additiveALinearSlope L.geometry S upper q₀ R₂ (q / 2, ζ, a) (L.graph upper q₀ R₂ (q / 2, ζ, a)))
      (p := (R : ℂ)) (q := (‖q‖ : ℂ)) (C := C_deriv)
      (fun t ht => by
        set ζ := (R : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (R : ℂ)) with hζdef
        set s := (1 - t) * R + t * ‖q‖ with hsdef
        have hs_uIcc := mem_uIcc_of_segment R ‖q‖ ht
        have hζs : ζ = (s : ℂ) := by
          change (R : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (R : ℂ)) = (((1 - t) * R + t * ‖q‖ : ℝ) : ℂ)
          push_cast; ring
        have hζ_geom := hpath ζ (Or.inl ⟨s, hs_uIcc, hζs⟩)
        have hζpoly₁ := hζ_geom.1
        have hζpoly₂ := hmono hζpoly₁
        exact incrAnchor_first_deriv upper hwin.1 hwin.2.2.2 (by linarith) a hz₁ hz₂_q₀ ha₁ ha₂ hζpoly₁ hζpoly₂)
      (fun t ht => by
        set ζ := (R : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (R : ℂ)) with hζdef
        set s := (1 - t) * R + t * ‖q‖ with hsdef
        have hs_uIcc := mem_uIcc_of_segment R ‖q‖ ht
        have hζs : ζ = (s : ℂ) := by
          change (R : ℂ) + (t : ℂ) * ((‖q‖ : ℂ) - (R : ℂ)) = (((1 - t) * R + t * ‖q‖ : ℝ) : ℂ)
          push_cast; ring
        have hζ_geom := hpath ζ (Or.inl ⟨s, hs_uIcc, hζs⟩)
        have hζpoly₁ := hζ_geom.1
        have h1 : 1 ≤ ‖ζ‖ := by linarith [hζ_geom.2.2.1, hq_thr, L.geometry.threshold_large]
        have hslope := slope_diff_le_graph_diff L upper hwin.1 hwin.2.2.2 hR₁R₂ hz₁ hζpoly₁ ha₁ ha₂ h1
        have hζle : ‖ζ‖ ≤ R₁ := by
          rw [hζs, Complex.norm_real, Real.norm_of_nonneg]
          · rcases Set.mem_uIcc.1 hs_uIcc with ⟨-, hs⟩ | ⟨-, hs⟩ <;> linarith [hs, hRR₁, hqR₁]
          · rcases Set.mem_uIcc.1 hs_uIcc with ⟨hs, -⟩ | ⟨hs, -⟩ <;> linarith [hs, hR0, norm_nonneg q]
        have hg := hwide upper q₀ R₁ R₂ (q / 2) ζ a hwin.1 hwin.2.2.2 hR₁R₂ hR₂16 hz₁ hζpoly₁ hζ_geom.2.1 hζle ha₂
        refine le_trans hslope ?_
        exact mul_le_mul_of_nonneg_left hg (neighborCs_nonneg S))
    calc ‖G (‖q‖ : ℂ) - G (R : ℂ)‖ ≤ C_deriv * ‖(‖q‖ : ℂ) - (R : ℂ)‖ := hbd2
      _ ≤ C_deriv * (2 * R) := mul_le_mul_of_nonneg_left hRlen hC0
  have htot : ‖G q - G (‖q‖ : ℂ)‖ + ‖G (‖q‖ : ℂ) - G (R : ℂ)‖ ≤ 6 * R * C_deriv := by
    linarith [hseg1, hseg2]
  refine le_trans htot ?_
  exact incrAnchor_first_geom_bound L hKn.le hcg hPg hR1

private lemma nat_factorial_le_pow (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  exact_mod_cast Nat.factorial_le_pow n

private lemma deriv_bound_aux {X n K K₁ C c Kt : ℝ} (hn : 0 < n) (hc : 0 < c) (_hX : 0 ≤ X) (hK1 : 0 ≤ K₁)
    (hC : 0 ≤ C) (hKt : Kt = K ^ 2 + (K₁ + C) / c) (hA : 1 ≤ c * n → X ≤ K ^ 2 * n⁻¹)
    (hB : c * n < 1 → X ≤ K₁ + C) : X / n ≤ Kt / n ^ 2 := by
  have hnn : 0 ≤ (K₁ + C) / c := div_nonneg (by linarith) hc.le
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  by_cases hcn : 1 ≤ c * n
  · have h1 : X / n ≤ K ^ 2 * n⁻¹ / n := div_le_div_of_nonneg_right (hA hcn) hn.le
    have h2 : K ^ 2 * n⁻¹ / n = K ^ 2 / n ^ 2 := by field_simp
    have h3 : K ^ 2 / n ^ 2 ≤ Kt / n ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [hKt]
      linarith
    linarith
  · have h1 : X / n ≤ (K₁ + C) / n := div_le_div_of_nonneg_right (hB (not_le.1 hcn)) hn.le
    have h2 : (K₁ + C) / n ≤ ((K₁ + C) / c) / n ^ 2 := by
      rw [div_div]
      have hc2 : 0 < c * n ^ 2 := by positivity
      have hcn2 : c * n ^ 2 ≤ n := by
        calc c * n ^ 2 = (c * n) * n := by ring
          _ ≤ 1 * n := mul_le_mul_of_nonneg_right (not_le.1 hcn).le hn.le
          _ = n := one_mul n
      exact div_le_div_of_nonneg_left (by linarith) hc2 hcn2
    have h3 : ((K₁ + C) / c) / n ^ 2 ≤ Kt / n ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [hKt]
      linarith
    linarith

private lemma formal_gevrey_room {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A)
    {x : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hx : x ∈ formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2)) :
    ‖fun i : Fin (S.slow.count + 1) => x (Fin.castAdd S.ordinaryDimension i)‖ < 4 * A.formal.profileRadius ∧
      ‖(fun i : Fin S.ordinaryDimension => x (Fin.natAdd (S.slow.count + 1) i)) -
        complexify S.parameterCenter‖ < 4 * A.formal.parameterRadius := by
  obtain ⟨h1, h2⟩ := hx
  have hp := P.profile_inside
  have hq := P.parameter_inside
  have hpr := P.profileRadius_positive
  have hpar := P.parameterRadius_positive
  exact ⟨by linarith, by linarith⟩

private lemma slowPartial_one_le {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (upper : Bool) (q₀ R₀ : ℝ) (x : AdditiveLateralPoint S)
    (hroom : ‖fun i : Fin (S.slow.count + 1) =>
        lateralFormalArguments L.geometry S upper q₀ R₀ x (Fin.castAdd S.ordinaryDimension i)‖ <
          4 * A.formal.profileRadius ∧
        ‖(fun i : Fin S.ordinaryDimension =>
          lateralFormalArguments L.geometry S upper q₀ R₀ x (Fin.natAdd (S.slow.count + 1) i)) -
            complexify S.parameterCenter‖ < 4 * A.formal.parameterRadius) :
    ‖additiveASlowPartial L A.formal.coefficient .slope 1 upper q₀ R₀ x‖ ≤
      A.formal.constant 1 (fun _ => .slope) := by
  have hG := A.formal.gevrey 1 (fun _ => .slope) 0 0 (lateralFormalArguments L.geometry S upper q₀ R₀ x)
    hroom.1 hroom.2
  unfold additiveASlowPartial
  simpa [Finset.sum_range_one] using hG

private lemma half_pow_le_exp {ε R : ℝ} (_hε : 0 < ε) (_hR : 0 ≤ R) :
    (1 / 2 : ℝ) ^ (max 1 ⌊ε * R⌋₊) ≤ 2 * Real.exp (-(ε * Real.log 2) * R) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hJlow : ε * R - 1 ≤ ((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one (ε * R)
    have h2 : ((⌊ε * R⌋₊ : ℕ) : ℝ) ≤ ((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) :=
      Nat.cast_le.2 (le_max_right _ _)
    linarith
  have e1 : (1 / 2 : ℝ) ^ (max 1 ⌊ε * R⌋₊)
      = Real.exp (((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) * (-Real.log 2)) := by
    rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have e2 : Real.exp (((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) * (-Real.log 2))
      ≤ Real.exp ((ε * R - 1) * (-Real.log 2)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hJlow (by linarith))
  have e3 : Real.exp ((ε * R - 1) * (-Real.log 2)) = 2 * Real.exp (-(ε * Real.log 2) * R) := by
    have hx : (ε * R - 1) * (-Real.log 2) = -(ε * Real.log 2) * R + Real.log 2 := by ring
    rw [hx, Real.exp_add, Real.exp_log two_pos]
    ring
  rw [e1]
  exact le_trans e2 (le_of_eq e3)

private lemma exp_neg_ge_half_of_mul_lt_one {c R ε : ℝ} (hc : c = ε * Real.log 2)
    (hεR : ε * R < 1) (_hR : 0 ≤ R) :
    1 / 2 ≤ Real.exp (-c * R) := by
  have h1 : c * R < Real.log 2 := by
    calc c * R = (ε * R) * Real.log 2 := by rw [hc]; ring
      _ < 1 * Real.log 2 := mul_lt_mul_of_pos_right hεR (Real.log_pos one_lt_two)
      _ = Real.log 2 := one_mul _
  have h2 : -Real.log 2 < -c * R := by linarith
  have h3 : Real.exp (-Real.log 2) ≤ Real.exp (-c * R) := Real.exp_le_exp.2 h2.le
  rw [Real.exp_neg, Real.exp_log two_pos] at h3
  rw [one_div]
  exact h3

private lemma incrAnchor_second_segment_points {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool)
    {R R' : ℝ} {q z : ℂ} {w : ComplexSpace a}
    (hR1 : 1 ≤ R) (hRR : R ≤ R') (hR2 : R' ≤ 2 * R)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hqR : ‖q‖ < 2 * R)
    (hzr : ‖z‖ < 2 * additiveAChargeRadius (additiveASlowDenominator S))
    (hw : w ∈ additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius)))
    (hzd : ‖z‖ ^ additiveASlowDenominator S * R' < 128 * ‖q‖)
    {s : ℝ} (hs : s ∈ Icc R R') :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let q₀' := innerModulus L q R'
    let R₂ := innerOuterModulus L R'
    let y := additiveAComplexBoundedCLM C w
    let am := innerAmplitudes S q z y
    (s : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀' R₂ upper ∧
      0 < (s : ℂ).re ∧ 1 ≤ ‖(s : ℂ)‖ ∧
      additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper q₀' R₂ (q / 2, (s : ℂ), am) ∧
      lateralFormalArguments L.geometry S upper q₀' R₂ (q / 2, (s : ℂ), am) ∈ formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2) := by
  intro d r q₀' R₂ y am
  have hR0 : 0 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hR'pos : 0 < R' := by linarith
  have hθ1 : 1 < θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  have hq_re : θ₀ < q.re := hq.1
  have hq_re_norm : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hq0 : 0 < ‖q‖ := by linarith
  have hq_thr2 : L.geometry.threshold + 2 < ‖q‖ := by linarith [le_max_right 1 L.geometry.threshold]
  have hq_thr : L.geometry.threshold < ‖q‖ := by linarith
  have hRR₂ : R' < R₂ := by
    have : 2 * R' ≤ R₂ := le_max_left (2 * R') (4 * L.geometry.threshold + 8)
    linarith
  have hqR₂ : ‖q‖ < R₂ := by
    have : 2 * R' ≤ R₂ := le_max_left (2 * R') (4 * L.geometry.threshold + 8)
    linarith [hqR, hRR]
  have hwin' := innerModulus_window L hq0 hq_thr hqR₂ le_rfl
  have hadm' : InnerAdmissible L q q₀' R₂ := ⟨hwin'.1, hwin'.2.1, hwin'.2.2.1, hwin'.2.2.2⟩
  have hIV' : InnerValid θ₀ α₀ upper d r R' q z := ⟨hq, by linarith, hzr, hzd⟩
  have hIV : InnerValid θ₀ α₀ upper d r R q z := ⟨hq, hqR, hzr, by
    calc ‖z‖ ^ d * R ≤ ‖z‖ ^ d * R' := mul_le_mul_of_nonneg_left hRR (by positivity)
      _ < 128 * ‖q‖ := hzd⟩
  have hcap' := innerOuterModulus_cap (q := q) (R := R') (R' := R') L le_rfl hq_thr2
  have hpath' := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R' q₀' R₂ q z w hIV' hw hadm' hcap' hRR₂ hqR₂
  have hs1 : 1 ≤ ‖(s : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
    linarith [hs.1]
  rcases le_total ‖q‖ s with hq_le | hs_le
  · have hs_uIcc' : s ∈ uIcc R' ‖q‖ := by
      rw [Set.mem_uIcc]
      right
      exact ⟨hq_le, hs.2⟩
    obtain ⟨hpoly, hre, -, hwp, hX⟩ := hpath' (s : ℂ) (Or.inl ⟨s, hs_uIcc', rfl⟩)
    exact ⟨hpoly, hre, hs1, hwp, hX⟩
  · have hs_uIcc : s ∈ uIcc R ‖q‖ := by
      rw [Set.mem_uIcc]
      left
      exact ⟨hs.1, hs_le⟩
    have hcap_R : R₂ ≤ 2 * R ∨ R₂ ≤ 4 * ‖q‖ := by
      right
      have h1 : 2 * R' ≤ 4 * ‖q‖ := by linarith [hs.1, hs_le, hR2]
      have h2 : 4 * L.geometry.threshold + 8 ≤ 4 * ‖q‖ := by linarith [hq_thr2]
      exact max_le h1 h2
    have hpath_R := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R q₀' R₂ q z w hIV hw hadm' hcap_R (by linarith [hRR, hRR₂]) hqR₂
    obtain ⟨hpoly, hre, -, hwp, hX⟩ := hpath_R (s : ℂ) (Or.inl ⟨s, hs_uIcc, rfl⟩)
    exact ⟨hpoly, hre, hs1, hwp, hX⟩

private lemma tail_arith {K₁ R ε : ℝ} {J : ℕ} (hK₁ : 0 < K₁) (hR : 0 < R) (_hJ : 1 ≤ J)
    (hJ_le : (J : ℝ) ≤ ε * R) (hε : ε ≤ 1 / (4 * K₁ + 4)) :
    K₁ ^ (J + 1) * (J.factorial : ℝ) * (R ^ J)⁻¹ ≤ K₁ * (1 / 2 : ℝ) ^ J := by
  have hfact : (J.factorial : ℝ) ≤ (J : ℝ) ^ J := by exact_mod_cast Nat.factorial_le_pow J
  have hJR : (J : ℝ) / R ≤ ε := by
    rw [div_le_iff₀ hR]
    linarith
  have hK1e : K₁ * ε ≤ 1 / 2 := by
    have h1 : 0 < 4 * K₁ + 4 := by linarith
    have h3 : K₁ / (4 * K₁ + 4) ≤ 1 / 2 := by
      rw [div_le_iff₀ h1]
      linarith
    calc K₁ * ε ≤ K₁ * (1 / (4 * K₁ + 4)) := mul_le_mul_of_nonneg_left hε hK₁.le
      _ = K₁ / (4 * K₁ + 4) := by ring
      _ ≤ 1 / 2 := h3
  have hK1JR : K₁ * (J : ℝ) / R ≤ 1 / 2 := by
    calc K₁ * (J : ℝ) / R = K₁ * ((J : ℝ) / R) := by ring
      _ ≤ K₁ * ε := mul_le_mul_of_nonneg_left hJR hK₁.le
      _ ≤ 1 / 2 := hK1e
  have hpow : (K₁ * (J : ℝ) / R) ^ J ≤ (1 / 2 : ℝ) ^ J := by
    apply pow_le_pow_left₀ (by positivity) hK1JR
  calc K₁ ^ (J + 1) * (J.factorial : ℝ) * (R ^ J)⁻¹
      = K₁ * (K₁ ^ J * (J.factorial : ℝ) / R ^ J) := by
        rw [pow_succ, div_eq_mul_inv]
        ring
    _ ≤ K₁ * (K₁ ^ J * (J : ℝ) ^ J / R ^ J) := by
        apply mul_le_mul_of_nonneg_left _ hK₁.le
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left hfact (by positivity)
    _ = K₁ * (K₁ * (J : ℝ) / R) ^ J := by
        rw [← mul_pow, ← div_pow, mul_div_assoc]
    _ ≤ K₁ * (1 / 2 : ℝ) ^ J := mul_le_mul_of_nonneg_left hpow hK₁.le

/-- Neighbouring anchors, truncation bracket: the increment of the slow primitive along the real segment `[R, R']` at the outer
anchor `R'` differs from the increment of the truncation of order `max 1 ⌊ε R⌋₊` by an exponentially small amount. The
truncation error at order `J` on the segment is `≤ K (K ε)^J` by the Gevrey bound of the formal slope primitive.
Route: working points at the outer modulus `R₂ = innerOuterModulus L R'` on the real segment `[R, R']` from
`incrPath_geometry` at anchor `R'` (its hypotheses hold at `R'`: `‖q‖ < 2 R ≤ 2 R'`, the cap at `R'`, `R₂ ≤ 2 R'` or `R₂ = 4θ+8 ≤ 4 ‖q‖`); its real
piece covers `uIcc R' ‖q‖ ⊇ [R, R']` when `‖q‖ ≤ R`; when `‖q‖ > R` cover `[R, ‖q‖]` by `farReal_working` (FarReal.lean) if `R ≥ R₂/4`, else
`R₂ = 4θ+8 ≤ 4 ‖q‖` and use `incrPath_geometry` at anchor `R` with `R₀ = R₂` (`R₂ ≤ 4 ‖q‖`). Derivatives: the slow part as in
`incrAnchor_first` (copy `inner_slowPart_hasDerivAt`); the truncation `slopeTruncAt` along real `ζ` by `slopeTruncation_hasDerivAt` at the
inner point together with the clock shift of IncrComparison.lean (as in `inner_lateral_args_shift`,
`innerUnit_principal_eq_formal`: the formal arguments at clock `q/2` with the inner amplitudes are those at clock `q` with the unit amplitudes,
and the reference logarithm only shifts the log variable by `log 2`, which does not change the derivative since the slope forcing has log
degree `0`). Then `‖b - b^{<J}‖ ≤ K^{J+1} J! ζ^{-J}` (`A.formal.lateral_remainder .slope 0`, `J = max 1 ⌊ε R⌋ ≤ c ζ` for `ε ≤ c`) and the
mean value inequality on `[R, R']` (length `≤ R`): `≤ K (K ε)^J R ≤ K' e^{-c' R}` for `ε ≤ 1/(2K)`.
Source: `06-additive.tex:813–826,970–976`. -/
private theorem incrAnchor_second {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ c A P' : ℝ, 0 < c ∧ 0 < A ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖(slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R') (innerOuterModulus L R'))
                (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
                (q / 2, (R' : ℂ), innerAmplitudes S q z (additiveAComplexBoundedCLM C w))
              - slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R') (innerOuterModulus L R'))
                (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
                (q / 2, (R : ℂ), innerAmplitudes S q z (additiveAComplexBoundedCLM C w)))
            - (slopeTruncAt P (max 1 ⌊ε * R⌋₊) R' q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))
              - slopeTruncAt P (max 1 ⌊ε * R⌋₊) R q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w)))‖ ≤
            A * (1 + R) ^ P' * Real.exp (-c * R) := by
  intro d r room
  obtain ⟨K₁, c₁, hK₁, hc₁, hrem⟩ := A.formal.lateral_remainder .slope 0
  obtain ⟨K_bnd, hK_bnd, hbnd⟩ := A.formal.lateral_bound .slope 0
  set C_gev := A.formal.constant 1 (fun _ => .slope) with hC_gev_def
  have hC_gev_nonneg : 0 ≤ C_gev := (A.formal.constant_positive 1 _).le
  have h4K : 0 < 4 * K₁ + 4 := by linarith
  have hε₀_pos : 0 < min (c₁ / 4) (1 / (4 * K₁ + 4)) := lt_min (by positivity) (by positivity)
  refine ⟨min (c₁ / 4) (1 / (4 * K₁ + 4)), hε₀_pos, ?_⟩
  intro ε hε hεle
  have hε_c1 : ε ≤ c₁ / 4 := le_trans hεle (min_le_left _ _)
  have hε_K1 : ε ≤ 1 / (4 * K₁ + 4) := le_trans hεle (min_le_right _ _)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_pos : 0 < ε * Real.log 2 := mul_pos hε hlog
  set Kt := K₁ ^ 2 + (K_bnd + C_gev) / c₁ with hKt_def
  have hKt_nonneg : 0 ≤ Kt := by
    rw [hKt_def]
    apply add_nonneg (sq_nonneg K₁)
    exact div_nonneg (by linarith [hK_bnd.le, hC_gev_nonneg]) hc₁.le
  set A_const := max (2 * K₁) (2 * Kt) + 1 with hA_def
  have hA_pos : 0 < A_const := by
    have : 0 ≤ max (2 * K₁) (2 * Kt) := le_max_of_le_left (by linarith)
    linarith
  refine ⟨ε * Real.log 2, A_const, 1, hc_pos, hA_pos, one_pos, ?_⟩
  intro R R' q z w hR1 hRR hR2 hq hqR hzr hw hzd
  set q₀' := innerModulus L q R' with hq₀'def
  set R₂ := innerOuterModulus L R' with hR₂def
  set y := additiveAComplexBoundedCLM C w with hydef
  set am := innerAmplitudes S q z y with hamdef
  set u := innerUnitAmplitudes S q z y with hudef
  set J := max 1 ⌊ε * R⌋₊ with hJdef
  have hR0 : 0 < R := by linarith
  rcases eq_or_lt_of_le hRR with rfl | hRR_lt
  · simp only [sub_self, norm_zero]
    have h1R : 1 ≤ 1 + R := by linarith
    have hpos : 0 ≤ A_const * (1 + R) ^ (1 : ℝ) * Real.exp (-(ε * Real.log 2) * R) := by
      refine mul_nonneg (mul_nonneg hA_pos.le ?_) (Real.exp_pos _).le
      rw [Real.rpow_one]
      linarith
    exact hpos
  · have hRR_le : R ≤ R' := hRR_lt.le
    have hR'0 : 0 < R' := by linarith
    have hq_re : θ₀ < q.re := hq.1
    have hq_re_norm : q.re ≤ ‖q‖ := Complex.re_le_norm q
    have hq0 : 0 < ‖q‖ := by linarith [le_max_left 1 L.geometry.threshold]
    have hq_ne : q ≠ 0 := by
      rintro rfl
      simp only [Complex.zero_re] at hq_re
      linarith [le_max_left 1 L.geometry.threshold]
    have hq_thr2 : L.geometry.threshold + 2 < ‖q‖ := by linarith [le_max_right 1 L.geometry.threshold]
    have hq_thr : L.geometry.threshold < ‖q‖ := by linarith
    have hRR₂ : R' < R₂ := by
      have : 2 * R' ≤ R₂ := le_max_left (2 * R') (4 * L.geometry.threshold + 8)
      linarith
    have hqR₂ : ‖q‖ < R₂ := by
      have : 2 * R' ≤ R₂ := le_max_left (2 * R') (4 * L.geometry.threshold + 8)
      linarith [hqR, hRR]
    have hwin' := innerModulus_window L hq0 hq_thr hqR₂ le_rfl
    have hadm' : InnerAdmissible L q q₀' R₂ := ⟨hwin'.1, hwin'.2.1, hwin'.2.2.1, hwin'.2.2.2⟩
    have hIV' : InnerValid θ₀ α₀ upper d r R' q z := ⟨hq, by linarith [hqR, hRR, hR2], hzr, hzd⟩
    have hcap' := innerOuterModulus_cap (q := q) (R := R') (R' := R') L le_rfl hq_thr2
    have hmem₂ := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R' R' q₀' R₂ q z w
      hIV' hw hadm' hcap'
    have hz₂ : q / 2 ∈ L.geometry.innerRoom upper q₀' R₂ := hmem₂.1.1
    have ha₂ : am ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₂ := hmem₂.1.2.2
    obtain ⟨hqpoly₂, -, -, -⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R'
      q₀' R₂ q z w hIV' hw hadm' hcap' hRR₂ hqR₂ q (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by push_cast; ring⟩)
    have hLq : L.geometry.logarithm upper q₀' R₂ q = Complex.log q :=
      lateral_logarithm_eq_log L.geometry upper hwin'.1 hwin'.2.2.2 hqpoly₂ (Or.inl (by linarith [hq.1, le_max_left 1 L.geometry.threshold]))
    have hLh : L.geometry.logarithm upper q₀' R₂ (q / 2) = Complex.log (q / 2) :=
      lateral_logarithm_eq_log L.geometry upper hwin'.1 hwin'.2.2.2 hz₂.1 (Or.inl (by linarith [hq.1, le_max_left 1 L.geometry.threshold]))
    set Fc : ℂ → ℂ := fun w : ℂ => slowPrimitivePart S (canonicalPrimitive L upper q₀' R₂) (2 * y.1) (q / 2)
        (q / 2, w, am) -
      (P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ))).truncation 0 1 J
        (lateralFormalArguments L.geometry S upper q₀' R₂ (q, w, u))
        (L.geometry.logarithm upper q₀' R₂ w) (L.geometry.logarithm upper q₀' R₂ q)
    set Fd : ℂ → ℂ := fun w : ℂ => (L.entry .slope upper q₀' R₂ (q / 2, w, am) -
        additiveASlowPartial L A.formal.coefficient .slope J upper q₀' R₂ (q / 2, w, am)) / w
    have hpts : ∀ s ∈ Icc R R',
        (s : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀' R₂ upper ∧
          0 < (s : ℂ).re ∧ 1 ≤ ‖(s : ℂ)‖ ∧
          additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper q₀' R₂ (q / 2, (s : ℂ), am) ∧
          lateralFormalArguments L.geometry S upper q₀' R₂ (q / 2, (s : ℂ), am) ∈ formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2) :=
      fun s hs => incrAnchor_second_segment_points P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper hR1 hRR hR2 hq hqR hzr hw hzd hs
    have hd_all : ∀ s ∈ Icc R R', HasDerivAt (fun s : ℝ => Fc (s : ℂ)) (Fd (s : ℂ)) s := by
      intro s hs
      obtain ⟨hpoly, hre, -, -, hroom⟩ := hpts s hs
      have hderiv := inner_F_hasDerivAt P upper hwin'.1 hwin'.2.2.2 y J hq_ne hLq hLh hz₂ ha₂ hpoly hre hroom
      exact hderiv.comp_ofReal
    have hJ1 : 1 ≤ J := le_max_left 1 _
    have hLR : L.geometry.logarithm upper q₀' R₂ (R : ℂ) = Complex.log (R : ℂ) :=
      lateral_logarithm_eq_log L.geometry upper hwin'.1 hwin'.2.2.2 (hpts R ⟨le_rfl, hRR⟩).1 (Or.inl (hpts R ⟨le_rfl, hRR⟩).2.1)
    have hLR' : L.geometry.logarithm upper q₀' R₂ (R' : ℂ) = Complex.log (R' : ℂ) :=
      lateral_logarithm_eq_log L.geometry upper hwin'.1 hwin'.2.2.2 (hpts R' ⟨hRR, le_rfl⟩).1 (Or.inl (hpts R' ⟨hRR, le_rfl⟩).2.1)
    have hPR := inner_Pt_at_R P J upper R hR0 u hLq hLR
    have hPR' := inner_Pt_at_R P J upper R' hR'0 u hLq hLR'
    have hdiff_eq : Fc (R' : ℂ) - Fc (R : ℂ) =
        (slowPrimitivePart S (canonicalPrimitive L upper q₀' R₂) (2 * y.1) (q / 2) (q / 2, (R' : ℂ), am) -
          slowPrimitivePart S (canonicalPrimitive L upper q₀' R₂) (2 * y.1) (q / 2) (q / 2, (R : ℂ), am)) -
        (slopeTruncAt P J R' q u - slopeTruncAt P J R q u) := by
      dsimp [Fc]
      rw [hPR, hPR']
      ring
    have hfinal_bound : ‖Fc (R' : ℂ) - Fc (R : ℂ)‖ ≤ A_const * (1 + R) ^ (1 : ℝ) * Real.exp (-(ε * Real.log 2) * R) := by
      by_cases hεR : 1 ≤ ε * R
      · have hJ_le : (J : ℝ) ≤ ε * R := by
          dsimp [J]
          have h1_le_floor : 1 ≤ ⌊ε * R⌋₊ := by
            have : ((1 : ℕ) : ℝ) ≤ ε * R := by rw [Nat.cast_one]; exact hεR
            exact Nat.le_floor this
          rw [max_eq_right h1_le_floor]
          exact Nat.floor_le (by linarith)
        have hbd_all : ∀ s ∈ Icc R R', ‖Fd (s : ℂ)‖ ≤ (K₁ ^ (J + 1) * (J.factorial : ℝ)) * (s ^ (J + 1))⁻¹ := by
          intro s hs
          obtain ⟨-, hre, -, hwp, -⟩ := hpts s hs
          have hs0 : 0 < s := by linarith [hs.1]
          have hnorm_s : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
          have hJcs : (J : ℝ) ≤ c₁ * ‖(s : ℂ)‖ := by
            rw [hnorm_s]
            calc (J : ℝ) ≤ ε * R := hJ_le
              _ ≤ (c₁ / 4) * R := mul_le_mul_of_nonneg_right hε_c1 (by linarith)
              _ ≤ c₁ * R := by
                have : c₁ / 4 ≤ c₁ := by linarith
                exact mul_le_mul_of_nonneg_right this (by linarith)
              _ ≤ c₁ * s := mul_le_mul_of_nonneg_left hs.1 hc₁.le
          have hr := hrem upper q₀' R₂ (q / 2, (s : ℂ), am) [] J hwin'.1 hwin'.2.2.2 (Nat.zero_le 0) hJ1 hJcs hwp
          simp only [complexProfileJet, radialJetWeight, List.map_nil, List.sum_nil, Rat.cast_zero, zero_sub] at hr
          rw [Real.rpow_eq_pow, Real.rpow_neg (by positivity), Real.rpow_natCast] at hr
          rw [hnorm_s] at hr
          have hdiv : ‖Fd (s : ℂ)‖ = ‖L.entry .slope upper q₀' R₂ (q / 2, (s : ℂ), am) -
              additiveASlowPartial L A.formal.coefficient .slope J upper q₀' R₂ (q / 2, (s : ℂ), am)‖ / s := by
            dsimp [Fd]
            rw [norm_div, hnorm_s]
          rw [hdiv]
          calc ‖L.entry .slope upper q₀' R₂ (q / 2, (s : ℂ), am) -
                additiveASlowPartial L A.formal.coefficient .slope J upper q₀' R₂ (q / 2, (s : ℂ), am)‖ / s
              ≤ (K₁ ^ (J + 1) * (J.factorial : ℝ) * (s ^ J)⁻¹) / s := div_le_div_of_nonneg_right hr hs0.le
            _ = (K₁ ^ (J + 1) * (J.factorial : ℝ)) * ((s ^ J)⁻¹ / s) := by ring
            _ = (K₁ ^ (J + 1) * (J.factorial : ℝ)) * (s ^ (J + 1))⁻¹ := by
              congr 1
              rw [pow_succ, mul_inv, div_eq_mul_inv, mul_comm]
        have hrad := radial_tail_bound (F := fun s : ℝ => Fc (s : ℂ)) (F' := fun s : ℝ => Fd (s : ℂ))
          (a := R) (b := R') (J := J) (M := K₁ ^ (J + 1) * (J.factorial : ℝ)) hR0 hRR_le hJ1 (by positivity) hd_all hbd_all
        have harith := tail_arith hK₁ hR0 hJ1 hJ_le hε_K1
        have hhalf := half_pow_le_exp hε hR0.le
        have h1 : ‖Fc (R' : ℂ) - Fc (R : ℂ)‖ ≤ 2 * K₁ * Real.exp (-(ε * Real.log 2) * R) := by
          calc ‖Fc (R' : ℂ) - Fc (R : ℂ)‖ ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * (R ^ J)⁻¹ := hrad
            _ ≤ K₁ * (1 / 2 : ℝ) ^ J := harith
            _ ≤ K₁ * (2 * Real.exp (-(ε * Real.log 2) * R)) := mul_le_mul_of_nonneg_left hhalf hK₁.le
            _ = 2 * K₁ * Real.exp (-(ε * Real.log 2) * R) := by ring
        have h2 : 2 * K₁ ≤ A_const := by
          rw [hA_def]
          linarith [le_max_left (2 * K₁) (2 * Kt)]
        refine le_trans h1 ?_
        have h1R : 1 ≤ (1 + R) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          linarith
        have hMA1 : 2 * K₁ ≤ A_const * (1 + R) ^ (1 : ℝ) := by
          calc 2 * K₁ = 2 * K₁ * 1 := (mul_one _).symm
            _ ≤ A_const * (1 + R) ^ (1 : ℝ) := mul_le_mul h2 h1R zero_le_one hA_pos.le
        exact mul_le_mul_of_nonneg_right hMA1 (Real.exp_pos _).le
      · have hJ_eq : J = 1 := by
          have hfl : ⌊ε * R⌋₊ = 0 := Nat.floor_eq_zero.2 (not_le.1 hεR)
          dsimp [J]
          rw [hfl]
          exact max_eq_left zero_le_one
        have hbd_all : ∀ s ∈ Icc R R', ‖Fd (s : ℂ)‖ ≤ Kt * (s ^ (1 + 1))⁻¹ := by
          intro s hs
          obtain ⟨-, hre, -, hwp, hroom⟩ := hpts s hs
          have hs0 : 0 < s := by linarith [hs.1]
          have hnorm_s : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
          have hdiv : ‖Fd (s : ℂ)‖ = ‖L.entry .slope upper q₀' R₂ (q / 2, (s : ℂ), am) -
              additiveASlowPartial L A.formal.coefficient .slope 1 upper q₀' R₂ (q / 2, (s : ℂ), am)‖ / s := by
            dsimp [Fd]
            rw [hJ_eq, norm_div, hnorm_s]
          rw [hdiv]
          have hgev_room := formal_gevrey_room P hroom
          have hpart1 := slowPartial_one_le upper q₀' R₂ (q / 2, (s : ℂ), am) hgev_room
          have hA_hyp : 1 ≤ c₁ * s → ‖L.entry .slope upper q₀' R₂ (q / 2, (s : ℂ), am) -
              additiveASlowPartial L A.formal.coefficient .slope 1 upper q₀' R₂ (q / 2, (s : ℂ), am)‖ ≤ K₁ ^ 2 * s⁻¹ := by
            intro hcs
            have h1cs : ((1 : ℕ) : ℝ) ≤ c₁ * ‖(q / 2, (s : ℂ), am).2.1‖ := by
              dsimp only
              rw [hnorm_s, Nat.cast_one]
              exact hcs
            have hr := hrem upper q₀' R₂ (q / 2, (s : ℂ), am) [] 1 hwin'.1 hwin'.2.2.2 (Nat.zero_le 0) le_rfl h1cs hwp
            simp only [complexProfileJet, radialJetWeight, List.map_nil, List.sum_nil, Rat.cast_zero, zero_sub] at hr
            rw [Real.rpow_eq_pow, Real.rpow_neg (by positivity), Real.rpow_natCast] at hr
            rw [hnorm_s] at hr
            have h1fac : (Nat.factorial 1 : ℝ) = 1 := by norm_num
            rw [h1fac, mul_one, pow_one] at hr
            exact hr
          have hB_hyp : c₁ * s < 1 → ‖L.entry .slope upper q₀' R₂ (q / 2, (s : ℂ), am) -
              additiveASlowPartial L A.formal.coefficient .slope 1 upper q₀' R₂ (q / 2, (s : ℂ), am)‖ ≤ K_bnd + C_gev := by
            intro _hcs
            have hr := hbnd upper q₀' R₂ (q / 2, (s : ℂ), am) [] hwin'.1 hwin'.2.2.2 (Nat.zero_le 0) hwp
            simp only [complexProfileJet, radialJetWeight, List.map_nil, List.sum_nil, Rat.cast_zero] at hr
            rw [Real.rpow_eq_pow, Real.rpow_zero, mul_one] at hr
            have htri := norm_sub_le (L.entry .slope upper q₀' R₂ (q / 2, (s : ℂ), am))
              (additiveASlowPartial L A.formal.coefficient .slope 1 upper q₀' R₂ (q / 2, (s : ℂ), am))
            linarith [htri, hr, hpart1]
          have haux := deriv_bound_aux hs0 hc₁ (norm_nonneg _) hK_bnd.le hC_gev_nonneg rfl hA_hyp hB_hyp
          have hpow_inv : Kt / s ^ 2 = Kt * (s ^ (1 + 1))⁻¹ := by
            rw [div_eq_mul_inv]
          rw [hpow_inv] at haux
          exact haux
        have hJ1_1 : 1 ≤ 1 := le_rfl
        have hrad := radial_tail_bound (F := fun s : ℝ => Fc (s : ℂ)) (F' := fun s : ℝ => Fd (s : ℂ))
          (a := R) (b := R') (J := 1) (M := Kt) hR0 hRR_le hJ1_1 hKt_nonneg hd_all hbd_all
        rw [pow_one] at hrad
        have he := exp_neg_ge_half_of_mul_lt_one rfl (not_le.1 hεR) (by linarith)
        have h2Kt : Kt * R⁻¹ ≤ 2 * Kt * Real.exp (-(ε * Real.log 2) * R) := by
          have h1 : Kt * R⁻¹ ≤ Kt := by
            rw [mul_comm, ← div_eq_inv_mul]
            rw [div_le_iff₀ hR0]
            calc Kt = Kt * 1 := (mul_one Kt).symm
              _ ≤ Kt * R := mul_le_mul_of_nonneg_left hR1 hKt_nonneg
          have h2 : Kt ≤ 2 * Kt * Real.exp (-(ε * Real.log 2) * R) := by
            calc Kt = 2 * Kt * (1 / 2) := by ring
              _ ≤ 2 * Kt * Real.exp (-(ε * Real.log 2) * R) := mul_le_mul_of_nonneg_left he (by linarith)
          exact le_trans h1 h2
        have h1 : ‖Fc (R' : ℂ) - Fc (R : ℂ)‖ ≤ 2 * Kt * Real.exp (-(ε * Real.log 2) * R) := le_trans hrad h2Kt
        have h2 : 2 * Kt ≤ A_const := by
          rw [hA_def]
          linarith [le_max_right (2 * K₁) (2 * Kt)]
        refine le_trans h1 ?_
        have h1R : 1 ≤ (1 + R) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          linarith
        have hMA1 : 2 * Kt ≤ A_const * (1 + R) ^ (1 : ℝ) := by
          calc 2 * Kt = 2 * Kt * 1 := (mul_one _).symm
            _ ≤ A_const * (1 + R) ^ (1 : ℝ) := mul_le_mul h2 h1R zero_le_one hA_pos.le
        exact mul_le_mul_of_nonneg_right hMA1 (Real.exp_pos _).le
    rw [hdiff_eq] at hfinal_bound
    exact hfinal_bound

/-- For small normalization proportions, neighbouring anchors change the normalized slow increment at the inner point by
`e^{-c R}` with a fixed polynomial loss.
Inputs: `incrPath_geometry`, `slopeTruncAt_tail` (proved), `lateralFormalArguments_principal`
(PrincipalArgs.lean: on the principal side the lateral truncation differentiated by `slopeTruncation_hasDerivAt` is `slopeTruncAt`'s).
Proof sketch: `R₁ := innerOuterModulus L R ≤ R₂ := innerOuterModulus L R' ≤ 2 R₁`; a common admissible inner modulus
(`slowIncrement_congr`). `incr_R - incr_{R'} = [∫_{path q → R} (b_{R₁} - b_{R₂})/ζ] - [∫_{[R, R']} b_{R₂}/ζ - (N_{R'} - N_R)]`.
First bracket: the state slopes at the two outer moduli differ by `≤ C (1 + R₁)^P e^{-c R₁}` at the points of the path (the graphs by
`lateral_graph_anchor_wide`; `additiveAStateSlope` is the `v`-derivative of the field at the graph, Lipschitz in the graph value by a Cauchy
estimate of the field on the larger state disk `S.stateRadius > 4 stateRadius`), path length `≤ 3 R`, `‖ζ‖ ≥ ‖q‖/2 ≥ 1/2`. Second:
`N_{R'} - N_R = (P^J(R') - P^J(R)) + tails` with `J := max 1 ⌊ε R⌋` and the truncations at `R, R'` relative to `q`; `P^J(R') - P^J(R) =
∫_{[R, R']} b^{<J}/ζ` (`slopeTruncation_hasDerivAt` along the real interval) and `‖b - b^{<J}‖ ≤ K^{J+1} J! R^{-J} ≤ K (K ε)^J` on
`[R, R']` for `ε ≤ 1/(2K)` (`J ≤ ε R ≤ c R`); the tails `slopeTruncAt` at orders `max 1 ⌊ε R⌋` vs `max 1 ⌊ε R'⌋` at `R'` by `slopeTruncAt_tail`
(`J ≥ ε R/2`). Source: `06-additive.tex:780–781,813–826,970–976`. -/
theorem incrEntry_anchor {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ c A P' : ℝ, 0 < c ∧ 0 < A ∧ 0 < P' ∧
      ∀ (R R' : ℝ) (q z : ℂ) (w : ComplexSpace a), 1 ≤ R → R ≤ R' → R' ≤ 2 * R →
        q ∈ additiveInnerRoom θ₀ α₀ upper → ‖q‖ < 2 * R → ‖z‖ < 2 * r → w ∈ room →
        ‖z‖ ^ d * R' < 128 * ‖q‖ →
          ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) - incrEntry P upper ε R' q z (additiveAComplexBoundedCLM C w)‖ ≤
            A * (1 + R) ^ P' * Real.exp (-c * R) := by
  intro d r room
  obtain ⟨G₀, hG₀, hT⟩ := slopeTruncAt_tail P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  obtain ⟨ε₁, hε₁, hX⟩ := incrAnchor_first P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  obtain ⟨ε₂, hε₂, hY⟩ := incrAnchor_second P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  have hG0 : 0 < G₀ := lt_of_lt_of_le one_pos hG₀
  have hε4 : 0 < 1 / (4 * G₀) := by positivity
  refine ⟨min (min ε₁ ε₂) (1 / (4 * G₀)), lt_min (lt_min hε₁ hε₂) hε4, ?_⟩
  intro ε hε hεle
  have hεX : ε ≤ ε₁ := le_trans hεle (le_trans (min_le_left _ _) (min_le_left _ _))
  have hεY : ε ≤ ε₂ := le_trans hεle (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε4' : ε ≤ 1 / (4 * G₀) := le_trans hεle (min_le_right _ _)
  obtain ⟨c₁, A₁, P₁, hc₁, hA₁, hP₁, hX'⟩ := hX ε hε hεX
  obtain ⟨c₂, A₂, P₂, hc₂, hA₂, hP₂, hY'⟩ := hY ε hε hεY
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hεlog : 0 < ε * Real.log 2 := mul_pos hε hlog
  have hc_pos : 0 < min (min c₁ c₂) (ε * Real.log 2) := lt_min (lt_min hc₁ hc₂) hεlog
  have hε1 : ε ≤ 1 := by
    have h : 1 / (4 * G₀) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith only [hG₀]
    linarith only [hε4', h]
  have h4 : ε * (4 * G₀) ≤ 1 := by
    have h := hε4'
    rw [le_div_iff₀ (by positivity)] at h
    exact h
  refine ⟨min (min c₁ c₂) (ε * Real.log 2), A₁ + A₂ + 4 * G₀, max (max P₁ P₂) 1, hc_pos,
    by linarith only [hA₁, hA₂, hG₀], lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro R R' q z w hR1 hRR hR2 hq hqR hzr hw hzd
  have hR0 : (0:ℝ) ≤ R := by linarith only [hR1]
  have h1R : (1:ℝ) ≤ 1 + R := by linarith only [hR0]
  have h1R0 : (0:ℝ) ≤ 1 + R := by linarith only [hR0]
  have h4G : (0:ℝ) ≤ 4 * G₀ := by linarith only [hG0]
  have hIV : InnerValid θ₀ α₀ upper d r R' q z := by
    unfold InnerValid
    exact ⟨hq, by linarith only [hqR, hRR, hR2], hzr, hzd⟩
  -- Bound on the tail term `Z`: zero for small anchors, the truncation tail otherwise.
  have hZ : ‖slopeTruncAt P (max 1 ⌊ε * R'⌋₊) R' q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))
      - slopeTruncAt P (max 1 ⌊ε * R⌋₊) R' q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))‖
      ≤ 4 * G₀ * (1 + R) * Real.exp (-(ε * Real.log 2) * R) := by
    rcases lt_or_ge R (2 * G₀) with hsmall | hlarge
    · have hεR : ε * R < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsmall.le hε.le)
          (by linarith only [h4, mul_nonneg hε.le hG0.le])
      have hεR' : ε * R' < 1 :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith only [hR2, hsmall]) hε) h4
      have hJ1 : max 1 ⌊ε * R⌋₊ = 1 := by
        have h0 : ⌊ε * R⌋₊ = 0 := Nat.floor_eq_zero.2 hεR
        simp [h0]
      have hJ1' : max 1 ⌊ε * R'⌋₊ = 1 := by
        have h0 : ⌊ε * R'⌋₊ = 0 := Nat.floor_eq_zero.2 hεR'
        simp [h0]
      rw [hJ1, hJ1', sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg h4G h1R0) (Real.exp_nonneg _)
    · have hG2 : 2 * G₀ ≤ R' := le_trans hlarge hRR
      have hJb : ∀ T : ℝ, 2 * G₀ ≤ T → ((max 1 ⌊ε * T⌋₊ : ℕ) : ℝ) ≤ T / (2 * G₀) := by
        intro T hT2
        have hT0 : 0 ≤ T := by linarith only [hT2, hG0]
        have hdiv : 1 ≤ T / (2 * G₀) := by
          rw [le_div_iff₀ (by positivity)]
          linarith only [hT2]
        have h2 : ε * (2 * G₀) ≤ 1 := by
          linarith only [h4, mul_nonneg hε.le hG0.le]
        have hεT : ε * T ≤ T / (2 * G₀) := by
          rw [le_div_iff₀ (by positivity)]
          calc ε * T * (2 * G₀) = (ε * (2 * G₀)) * T := by ring
            _ ≤ 1 * T := mul_le_mul_of_nonneg_right h2 hT0
            _ = T := one_mul T
        rw [Nat.cast_max]
        refine max_le ?_ ?_
        · simpa using hdiv
        · exact le_trans (Nat.floor_le (mul_nonneg hε.le hT0)) hεT
      have hJJ : max 1 ⌊ε * R⌋₊ ≤ max 1 ⌊ε * R'⌋₊ :=
        max_le (le_max_left _ _)
          (le_trans (Nat.floor_le_floor (mul_le_mul_of_nonneg_left hRR hε.le)) (le_max_right _ _))
      have hT' := hT R' q z w (max 1 ⌊ε * R'⌋₊) (max 1 ⌊ε * R⌋₊) hIV hw
        (le_max_left _ _) (le_max_left _ _) (hJb R' hG2)
        (le_trans (Nat.cast_le.2 hJJ) (hJb R' hG2))
      rw [min_eq_right hJJ] at hT'
      refine le_trans hT' ?_
      have hJR : ((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) ≤ 1 + R := by
        rw [Nat.cast_max]
        refine max_le (by push_cast; linarith only [h1R]) ?_
        exact le_trans (Nat.floor_le (mul_nonneg hε.le hR0))
          (le_trans (mul_le_of_le_one_left hR0 hε1) (by linarith only [h1R]))
      have hJlow : ε * R - 1 ≤ ((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) := by
        have h1 := Nat.lt_floor_add_one (ε * R)
        have h2 : ((⌊ε * R⌋₊ : ℕ) : ℝ) ≤ ((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) :=
          Nat.cast_le.2 (le_max_right _ _)
        linarith only [h1, h2]
      have hpow : (1 / 2 : ℝ) ^ (max 1 ⌊ε * R⌋₊) ≤ 2 * Real.exp (-(ε * Real.log 2) * R) := by
        have e1 : (1 / 2 : ℝ) ^ (max 1 ⌊ε * R⌋₊)
            = Real.exp (((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) * (-Real.log 2)) := by
          rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos]
          norm_num
        have e2 : Real.exp (((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) * (-Real.log 2))
            ≤ Real.exp ((ε * R - 1) * (-Real.log 2)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hJlow (by linarith only [hlog]))
        have e3 : Real.exp ((ε * R - 1) * (-Real.log 2)) = 2 * Real.exp (-(ε * Real.log 2) * R) := by
          have hx : (ε * R - 1) * (-Real.log 2) = -(ε * Real.log 2) * R + Real.log 2 := by ring
          rw [hx, Real.exp_add, Real.exp_log two_pos]
          ring
        rw [e1]
        exact le_trans e2 (le_of_eq e3)
      calc G₀ * (((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (max 1 ⌊ε * R⌋₊)
          ≤ G₀ * (2 * (1 + R)) * (2 * Real.exp (-(ε * Real.log 2) * R)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hJR, hR0]) hG0.le) hpow
              (by positivity) (mul_nonneg hG0.le (by linarith only [h1R0]))
        _ = 4 * G₀ * (1 + R) * Real.exp (-(ε * Real.log 2) * R) := by ring
  -- Monotonicity of the bounds in the exponents.
  have hPM₁ : (1 + R) ^ P₁ ≤ (1 + R) ^ (max (max P₁ P₂) 1) :=
    Real.rpow_le_rpow_of_exponent_le h1R (le_trans (le_max_left P₁ P₂) (le_max_left _ _))
  have hPM₂ : (1 + R) ^ P₂ ≤ (1 + R) ^ (max (max P₁ P₂) 1) :=
    Real.rpow_le_rpow_of_exponent_le h1R (le_trans (le_max_right P₁ P₂) (le_max_left _ _))
  have hPM1 : (1 + R) ≤ (1 + R) ^ (max (max P₁ P₂) 1) := by
    calc (1 + R) = (1 + R) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 + R) ^ (max (max P₁ P₂) 1) :=
        Real.rpow_le_rpow_of_exponent_le h1R (le_max_right _ _)
  have hmin1 : min (min c₁ c₂) (ε * Real.log 2) ≤ c₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hmin2 : min (min c₁ c₂) (ε * Real.log 2) ≤ c₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hmin3 : min (min c₁ c₂) (ε * Real.log 2) ≤ ε * Real.log 2 := min_le_right _ _
  have hE₁ : Real.exp (-c₁ * R) ≤ Real.exp (-min (min c₁ c₂) (ε * Real.log 2) * R) :=
    Real.exp_le_exp.2 (by rw [neg_mul, neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right hmin1 hR0))
  have hE₂ : Real.exp (-c₂ * R) ≤ Real.exp (-min (min c₁ c₂) (ε * Real.log 2) * R) :=
    Real.exp_le_exp.2 (by rw [neg_mul, neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right hmin2 hR0))
  have hE₃ : Real.exp (-(ε * Real.log 2) * R) ≤ Real.exp (-min (min c₁ c₂) (ε * Real.log 2) * R) :=
    Real.exp_le_exp.2 (by rw [neg_mul, neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right hmin3 hR0))
  have hXb : A₁ * (1 + R) ^ P₁ * Real.exp (-c₁ * R)
      ≤ A₁ * (1 + R) ^ (max (max P₁ P₂) 1) * Real.exp (-min (min c₁ c₂) (ε * Real.log 2) * R) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hPM₁ hA₁.le) hE₁ (Real.exp_nonneg _)
      (mul_nonneg hA₁.le (Real.rpow_nonneg h1R0 _))
  have hYb : A₂ * (1 + R) ^ P₂ * Real.exp (-c₂ * R)
      ≤ A₂ * (1 + R) ^ (max (max P₁ P₂) 1) * Real.exp (-min (min c₁ c₂) (ε * Real.log 2) * R) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hPM₂ hA₂.le) hE₂ (Real.exp_nonneg _)
      (mul_nonneg hA₂.le (Real.rpow_nonneg h1R0 _))
  have hZb : 4 * G₀ * (1 + R) * Real.exp (-(ε * Real.log 2) * R)
      ≤ 4 * G₀ * (1 + R) ^ (max (max P₁ P₂) 1) * Real.exp (-min (min c₁ c₂) (ε * Real.log 2) * R) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hPM1 h4G) hE₃ (Real.exp_nonneg _)
      (mul_nonneg h4G (Real.rpow_nonneg h1R0 _))
  have hsum : (A₁ + A₂ + 4 * G₀) * (1 + R) ^ (max (max P₁ P₂) 1)
        * Real.exp (-min (min c₁ c₂) (ε * Real.log 2) * R)
      = A₁ * (1 + R) ^ (max (max P₁ P₂) 1) * Real.exp (-min (min c₁ c₂) (ε * Real.log 2) * R)
        + A₂ * (1 + R) ^ (max (max P₁ P₂) 1) * Real.exp (-min (min c₁ c₂) (ε * Real.log 2) * R)
        + 4 * G₀ * (1 + R) ^ (max (max P₁ P₂) 1) * Real.exp (-min (min c₁ c₂) (ε * Real.log 2) * R) := by
    ring
  -- Decomposition: the difference of the two increments is `X + Y - Z`.
  have hX0 := hX' R R' q z w hR1 hRR hR2 hq hqR hzr hw hzd
  have hY0 := hY' R R' q z w hR1 hRR hR2 hq hqR hzr hw hzd
  have hid : incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w)
      - incrEntry P upper ε R' q z (additiveAComplexBoundedCLM C w) =
      ((slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R) (innerOuterModulus L R))
            (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
            (innerPoint S q z (additiveAComplexBoundedCLM C w))
          - slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R) (innerOuterModulus L R))
            (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
            (q / 2, (R : ℂ), innerAmplitudes S q z (additiveAComplexBoundedCLM C w)))
        - (slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R') (innerOuterModulus L R'))
            (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
            (innerPoint S q z (additiveAComplexBoundedCLM C w))
          - slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R') (innerOuterModulus L R'))
            (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
            (q / 2, (R : ℂ), innerAmplitudes S q z (additiveAComplexBoundedCLM C w))))
        + ((slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R') (innerOuterModulus L R'))
            (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
            (q / 2, (R' : ℂ), innerAmplitudes S q z (additiveAComplexBoundedCLM C w))
          - slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R') (innerOuterModulus L R'))
            (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
            (q / 2, (R : ℂ), innerAmplitudes S q z (additiveAComplexBoundedCLM C w)))
          - (slopeTruncAt P (max 1 ⌊ε * R⌋₊) R' q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))
            - slopeTruncAt P (max 1 ⌊ε * R⌋₊) R q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))))
        - (slopeTruncAt P (max 1 ⌊ε * R'⌋₊) R' q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))
            - slopeTruncAt P (max 1 ⌊ε * R⌋₊) R' q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))) := by
    simp only [incrEntry, incrValue, slowChargeNormalization_eq]
    ring
  have hXall := le_trans hX0 hXb
  have hYall := le_trans hY0 hYb
  have hZall := le_trans hZ hZb
  rw [hid]
  refine le_trans (norm_sub_le _ _) ?_
  refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
  exact (add_le_add (add_le_add hXall hYall) hZall).trans (le_of_eq hsum.symm)

end Hilbert16.AdditiveA
