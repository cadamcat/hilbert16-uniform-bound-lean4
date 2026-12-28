import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ChargeSeries
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrCongr
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrPath
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrTail
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrTrunc
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointMem
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.InnerPointWorking
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.SlopeTruncationDeriv
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.SlowPartDeriv
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Split
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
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
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The uniform bound of the slow increment -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private lemma incrSlowWeight_last (S : SlowProfileList) :
    additiveSlowWeight S (Fin.last S.count) = -1 := by
  have h : Fin.last S.count = Fin.natAdd S.count (0 : Fin 1) := rfl
  rw [h]
  simp [additiveSlowWeight, Fin.append_right]

/-- The clock-correction lateral profile is `δ q / z` at the endpoint `z` (copy of the passage-clock lemma). -/
private lemma incrLateralLast_profile {S : AdditiveASpec} (G : AdditiveLateralGeometry)
    (upper : Bool) (q' R : ℝ) (q z δ : ℂ)
    (ζ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hζ : ζ (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ)
    (hexq : Complex.exp (G.logarithm upper q' R q) = q)
    (hexz : Complex.exp (G.logarithm upper q' R z) = z) :
    lateralSlowProfiles G S.slow upper q' R (q, z, ζ) (Fin.last S.slow.count) = δ * q / z := by
  have hneg : ¬ (0 < (-1 : ℚ)) := by norm_num
  have hexp : Complex.exp (((-1 : ℚ) : ℂ) * (G.logarithm upper q' R z - G.logarithm upper q' R q))
      = q / z := by
    rw [show ((-1 : ℚ) : ℂ) * (G.logarithm upper q' R z - G.logarithm upper q' R q) =
        G.logarithm upper q' R q - G.logarithm upper q' R z by push_cast; ring,
      Complex.exp_sub, hexq, hexz]
  unfold lateralSlowProfiles
  dsimp only
  rw [hζ, incrSlowWeight_last, if_neg hneg, hexp]
  ring

/-- The slow primitive at the inner clock `q'` has derivative `L.entry .slope / ζ` along the endpoint.
Proof sketch: `canonicalPrimitive_spec` gives `IsSlopePrimitive`; the last lateral profile in `additiveALinearSlope` is
`δ exp (-(log_L ζ - log_L q')) = δ q' / ζ` (principal logarithms by `lateral_logarithm_eq_log`), which cancels the derivative
`sign (1 + δ q' / ζ)` of the damped action. Compare `slowPart_hasDerivAt` (SlowPartDeriv.lean:206). -/
private theorem incrSlowPart_hasDerivAt {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    (upper : Bool) {q₀ R₀ : ℝ} (hq₀ : L.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) (δ q' ζ : ℂ)
    (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (hδ : a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = δ)
    (hζ : (q', ζ, a) ∈ lateralPolygonDomain L upper q₀ R₀) (hre : 0 < ζ.re) :
    HasDerivAt (fun ζ' => slowPrimitivePart S (canonicalPrimitive L upper q₀ R₀) δ q' (q', ζ', a))
      (L.entry .slope upper q₀ R₀ (q', ζ, a) / ζ) ζ := by
  have hd1 : HasDerivAt (fun w' : ℂ => canonicalPrimitive L upper q₀ R₀ (q', w', a))
      (additiveALinearSlope L.geometry S upper q₀ R₀ (q', ζ, a) (L.graph upper q₀ R₀ (q', ζ, a))) ζ :=
    (canonicalPrimitive_spec L upper hq₀ hR₀).2 _ hζ
  have hslit : ζ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hlog : HasDerivAt Complex.log ζ⁻¹ ζ := Complex.hasDerivAt_log hslit
  have hlin : HasDerivAt (fun w' : ℂ => w' + δ * q' * Complex.log w') (1 + δ * q' * ζ⁻¹) ζ :=
    (hasDerivAt_id ζ).add (hlog.const_mul (δ * q'))
  have hfull := hd1.sub (hlin.const_mul (S.sign : ℂ))
  have hexq : Complex.exp (L.geometry.logarithm upper q₀ R₀ q') = q' :=
    L.geometry.exponential upper q₀ R₀ q' hq₀ hR₀ (Or.inl (Or.inl hζ.1.1))
  have hexz : Complex.exp (L.geometry.logarithm upper q₀ R₀ ζ) = ζ :=
    L.geometry.exponential upper q₀ R₀ ζ hq₀ hR₀ (Or.inl (Or.inl hζ.2.1))
  have hlast := incrLateralLast_profile L.geometry upper q₀ R₀ q' ζ δ a hδ hexq hexz
  refine hfull.congr_deriv ?_
  unfold additiveALinearSlope
  rw [hlast]
  simp only [AdditiveALateralLinearization.entry]
  ring

/-- Four-term decomposition used by the assembly: the increment equals the path error, the inner truncation, the
normalization difference and the clock-shift error, so the norms add. -/
private theorem norm_decomp_four (Vq Vr N Tq Tr N1 : ℂ) {M D G C : ℝ}
    (h1 : ‖(Vq - Vr) - (Tq - Tr)‖ ≤ M) (h2 : ‖Tq‖ ≤ D) (h3 : ‖N - N1‖ ≤ G) (h4 : ‖Tr - N1‖ ≤ C) :
    ‖Vq - Vr + N‖ ≤ M + D + G + C := by
  have key : Vq - Vr + N = (((Vq - Vr) - (Tq - Tr)) + Tq + (N - N1)) - (Tr - N1) := by ring
  rw [key]
  have h5 := norm_sub_le (((Vq - Vr) - (Tq - Tr)) + Tq + (N - N1)) (Tr - N1)
  have h6 := norm_add_le (((Vq - Vr) - (Tq - Tr)) + Tq) (N - N1)
  have h7 := norm_add_le ((Vq - Vr) - (Tq - Tr)) Tq
  linarith

/-- Order-two arithmetic of the inner modulus: the average of the larger of `θ` and `n/4` and the smaller of `n` and `R₀/4`
lies strictly between `θ`, `n/4`, `n` and `R₀/4`, where `R₀ = max (2R) (4θ+8)` and `n = ‖q‖ ≥ θ + 2`. -/
private lemma inner_arith (θ n R : ℝ) (hθ : 0 ≤ θ) (hθn : θ + 2 ≤ n) (hnR : n < 2 * R) :
    (θ < (max θ (n / 4) + min n (max (2 * R) (4 * θ + 8) / 4)) / 2 ∧
      n / 4 < (max θ (n / 4) + min n (max (2 * R) (4 * θ + 8) / 4)) / 2 ∧
      (max θ (n / 4) + min n (max (2 * R) (4 * θ + 8) / 4)) / 2 < n ∧
      4 * ((max θ (n / 4) + min n (max (2 * R) (4 * θ + 8) / 4)) / 2) < max (2 * R) (4 * θ + 8)) ∧
    (max (2 * R) (4 * θ + 8) ≤ 2 * R ∨ max (2 * R) (4 * θ + 8) ≤ 4 * n) ∧
    R < max (2 * R) (4 * θ + 8) ∧ n < max (2 * R) (4 * θ + 8) := by
  have hn0 : 0 ≤ n := by linarith
  have hM1 : 2 * R ≤ max (2 * R) (4 * θ + 8) := le_max_left _ _
  have hM2 : 4 * θ + 8 ≤ max (2 * R) (4 * θ + 8) := le_max_right _ _
  have hA1 : θ ≤ max θ (n / 4) := le_max_left _ _
  have hA2 : n / 4 ≤ max θ (n / 4) := le_max_right _ _
  have hA3 : max θ (n / 4) < n := max_lt (by linarith) (by linarith)
  have hA4 : max θ (n / 4) < max (2 * R) (4 * θ + 8) / 4 := max_lt (by linarith) (by linarith)
  have hB1 : min n (max (2 * R) (4 * θ + 8) / 4) ≤ n := min_le_left _ _
  have hB2 : min n (max (2 * R) (4 * θ + 8) / 4) ≤ max (2 * R) (4 * θ + 8) / 4 := min_le_right _ _
  have hB3 : n / 4 < min n (max (2 * R) (4 * θ + 8) / 4) := lt_min (by linarith) (by linarith)
  have hB4 : θ + 2 ≤ min n (max (2 * R) (4 * θ + 8) / 4) := le_min hθn (by linarith)
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_, by linarith, by linarith⟩
  rcases le_total (4 * θ + 8) (2 * R) with h | h
  · exact Or.inl (max_le (by linarith) h)
  · exact Or.inr (max_le (by linarith) (by linarith))

/-- For an inner point of the inner room with `‖q‖ < 2R`, the inner modulus is admissible for the outer modulus, the outer
modulus dominates the anchor and `‖q‖`, and the disjunction of the inner point lemmas holds. -/
private lemma innerModulus_facts {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {θ₀ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) {R : ℝ} {q : ℂ} (hq : θ₀ < q.re) (hR : ‖q‖ < 2 * R) :
    InnerAdmissible L q (innerModulus L q R) (innerOuterModulus L R) ∧
      (innerOuterModulus L R ≤ 2 * R ∨ innerOuterModulus L R ≤ 4 * ‖q‖) ∧
      R < innerOuterModulus L R ∧ ‖q‖ < innerOuterModulus L R := by
  have hθ : L.geometry.threshold + 2 ≤ θ₀ := by
    linarith [le_max_right 1 L.geometry.threshold]
  have hθ0 : 0 ≤ L.geometry.threshold := by linarith [L.geometry.threshold_large]
  have hn : θ₀ < ‖q‖ := lt_of_lt_of_le hq (Complex.re_le_norm q)
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ :=
    inner_arith L.geometry.threshold ‖q‖ R hθ0 (by linarith) hR
  exact ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩

/-- A point of the common formal room lies in the room of the order-one formal slope primitive, in the form of its Gevrey
and log-degree hypotheses. Source: `06-additive.tex:773–779`. -/
private lemma formal_room_of_slow {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A)
    {x : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hx : x ∈ formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2)) :
    ‖fun a : Fin (S.slow.count + 1) => x (Fin.castAdd S.ordinaryDimension a)‖ <
        (P.formal 1 (fun _ => .slope) (fun _ => 0)).profileRadius ∧
      ‖(fun a : Fin S.ordinaryDimension => x (Fin.natAdd (S.slow.count + 1) a)) -
          (A.formal.series (fun _ : Fin 1 => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ))).parameterCenter‖ <
        (P.formal 1 (fun _ => .slope) (fun _ => 0)).parameterRadius := by
  obtain ⟨h1, h2⟩ := hx
  have hB := P.formal_profile 1 (fun _ => .slope) (fun _ => 0)
  have hBq := P.formal_parameter 1 (fun _ => .slope) (fun _ => 0)
  have hpr := P.profileRadius_positive
  have hpar := P.parameterRadius_positive
  exact ⟨by linarith, lt_of_lt_of_le h2 (by linarith)⟩

/-- The order-one truncation of the formal slope primitive is its order-zero polynomial at the logarithmic difference. -/
private lemma truncation_one_eq {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A)
    (X : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)) (ℓ₁ ℓ₂ : ℂ) :
    (P.formal 1 (fun _ => .slope) (fun _ => 0)).truncation 0 1 1 X ℓ₁ ℓ₂ =
      ((P.formal 1 (fun _ => .slope) (fun _ => 0)).polynomial 0 1 0 X).eval (ℓ₁ - ℓ₂) := by
  have hdeg : slowWordDegree
      (A.formal.series (fun _ : Fin 1 => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ))).degree 0 1 = 0 := by
    simp [slowWordDegree, AdditiveAFormalCoefficients.series]
  unfold FormalSlowPrimitives.truncation
  rw [hdeg]
  simp

/-- A polynomial of degree at most one, evaluated at `t`, is bounded by the sum of its two coefficient norms times `1 + ‖t‖`. -/
private lemma poly_eval_norm_le (p : Polynomial ℂ) (hp : p.natDegree ≤ 1) (t : ℂ) :
    ‖p.eval t‖ ≤ (‖p.coeff 0‖ + ‖p.coeff 1‖) * (1 + ‖t‖) := by
  rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  have h1 := norm_add_le (p.coeff 0) (p.coeff 1 * t)
  have h2 : ‖p.coeff 1 * t‖ = ‖p.coeff 1‖ * ‖t‖ := norm_mul _ _
  have h4 : 0 ≤ ‖p.coeff 0‖ := norm_nonneg _
  have h5 : 0 ≤ ‖t‖ := norm_nonneg _
  nlinarith [norm_nonneg (p.coeff 1)]

/-- The complex logarithm of two is the real logarithm of two. -/
private lemma complex_log_two : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
  have := Complex.ofReal_log (x := 2) (by norm_num)
  simpa using this.symm

/-- The logarithm of `q / 2` is `log q - log 2` for `q ≠ 0`. -/
private lemma complex_log_half {q : ℂ} (hq : q ≠ 0) :
    Complex.log (q / 2) = Complex.log q - Complex.log 2 := by
  have h2 : q / 2 = ((1 / 2 : ℝ) : ℂ) * q := by push_cast; ring
  rw [h2, Complex.log_ofReal_mul (by norm_num) hq, complex_log_two, one_div, Real.log_inv]
  push_cast
  ring

/-- Difference of a polynomial of degree at most one at two points. -/
private lemma poly_eval_sub_norm_le (p : Polynomial ℂ) (hp : p.natDegree ≤ 1) (t₁ t₂ : ℂ) :
    ‖p.eval t₁ - p.eval t₂‖ ≤ ‖p.coeff 1‖ * ‖t₁ - t₂‖ := by
  rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega), Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
  have h : p.coeff 0 + p.coeff 1 * t₁ - (p.coeff 0 + p.coeff 1 * t₂) = p.coeff 1 * (t₁ - t₂) := by ring
  rw [h, norm_mul]

/-- At the anchor `R` the lateral formal arguments at the inner clock `q/2` are the principal formal arguments at `R`
with the inner unit amplitudes: the logarithms at `R` and at `q/2` are principal, and the factors `2^{±e}` of the
negative slots and of the correction slot cancel. Source: `06-additive.tex:773–779,813–826`. -/
private lemma lateralFormalArguments_anchor {S : AdditiveASpec} (G : AdditiveLateralGeometry) (upper : Bool)
    (q₀ R₀ : ℝ) {q z : ℂ} (hq : q ≠ 0) (y : AdditiveABoundedPoint S) (R : ℝ)
    (hlogR : G.logarithm upper q₀ R₀ (R : ℂ) = Complex.log (R : ℂ))
    (hlogh : G.logarithm upper q₀ R₀ (q / 2) = Complex.log (q / 2)) :
    lateralFormalArguments G S upper q₀ R₀ (q / 2, (R : ℂ), innerAmplitudes S q z y) =
      principalFormalArguments S q (R : ℂ) (innerUnitAmplitudes S q z y) := by
  have hexp2 : Complex.exp (Complex.log 2) = 2 := Complex.exp_log two_ne_zero
  have hinv2 : Complex.exp (-Complex.log 2) * 2 = 1 := by
    rw [Complex.exp_neg, hexp2]
    field_simp
  have hlast : Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) := rfl
  have hlastA : innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
    rw [hlast]
    simp [innerAmplitudes, Fin.append_left, Fin.append_right]
  have hlastU : innerUnitAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = y.1 := by
    rw [hlast]
    simp [innerUnitAmplitudes, Fin.append_left, Fin.append_right]
  have hweight : ∀ j : Fin S.slow.count, additiveSlowWeight S.slow (Fin.castSucc j) = S.slow.exponent j := by
    intro j
    unfold additiveSlowWeight
    exact Fin.append_left _ _ j
  funext i
  unfold lateralFormalArguments principalFormalArguments
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    induction i using Fin.lastCases with
    | last =>
      unfold lateralSlowProfiles
      simp only [incrSlowWeight_last, hlastA, hlastU, if_neg (show ¬ ((0 : ℚ) < -1) by norm_num)]
      rw [hlogR, hlogh, complex_log_half hq]
      have e1 : Complex.exp (-(Complex.log (R : ℂ) - (Complex.log q - Complex.log 2))) =
          Complex.exp (-(Complex.log (R : ℂ) - Complex.log q)) * Complex.exp (-Complex.log 2) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      push_cast
      simp only [neg_one_mul]
      rw [e1]
      linear_combination (y.1 * Complex.exp (-(Complex.log (R : ℂ) - Complex.log q))) * hinv2
    | cast j =>
      unfold lateralSlowProfiles
      simp only [hweight j]
      have ha : innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
          y.2.1 j * (if S.slow.exponent j < 0 then
            Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)
          else z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
        simp [innerAmplitudes, Fin.append_left, Fin.castSucc]
      have hu : innerUnitAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.castSucc j)) =
          y.2.1 j * (if S.slow.exponent j < 0 then 1
          else z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)) := by
        simp [innerUnitAmplitudes, Fin.append_left, Fin.castSucc]
      rw [ha, hu, hlogR, hlogh, complex_log_half hq]
      rcases lt_trichotomy (S.slow.exponent j) 0 with he | he | he
      · have hk : Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2) *
            Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2) = 1 := by
          rw [← Complex.exp_add, show -((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2 +
            ((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2 = 0 by ring, Complex.exp_zero]
        have e2 : Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
            (Complex.log (R : ℂ) - (Complex.log q - Complex.log 2))) =
            Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log (R : ℂ) - Complex.log q)) *
              Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        simp only [he, not_lt.2 he.le, if_true, if_false, ite_true, ite_false, mul_one]
        rw [e2]
        linear_combination (y.2.1 j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
          (Complex.log (R : ℂ) - Complex.log q))) * hk
      · simp [he, innerPositivePower]
      · simp only [not_lt.2 he.le, he, if_true, if_false, ite_true, ite_false]
  | right i =>
    simp only [Fin.append_right]
    simp [innerAmplitudes, innerUnitAmplitudes, Fin.append_right]

/-- The correction amplitude of the inner point is `2 δ`. -/
private lemma innerAmplitudes_last {S : AdditiveASpec} (q z : ℂ) (y : AdditiveABoundedPoint S) :
    innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
  rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) from rfl]
  simp [innerAmplitudes, Fin.append_left, Fin.append_right]

/-- Pointwise bound of a derivative of size `Kt / ‖ζ‖²`: below `c ‖ζ‖ = 1` the first bound applies, above it the second. -/
private lemma deriv_bound_aux {X n K K₁ C c Kt : ℝ} (hn : 0 < n) (hc : 0 < c) (hX : 0 ≤ X) (hK1 : 0 ≤ K₁)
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
  · have hcn' : c * n < 1 := lt_of_not_ge hcn
    have h1 : X / n ≤ (K₁ + C) / n := div_le_div_of_nonneg_right (hB hcn') hn.le
    have h2 : (K₁ + C) / n ≤ Kt / n ^ 2 := by
      rw [hKt, div_le_div_iff₀ hn (by positivity)]
      have h3 : (K₁ + C) * n ≤ (K₁ + C) / c := by
        rw [le_div_iff₀ hc]
        have : 0 ≤ K₁ + C := by linarith
        nlinarith
      have h4 : (K₁ + C) / n * n ^ 2 = (K₁ + C) * n := by field_simp
      nlinarith [sq_nonneg n, hK2]
    linarith

/-- The real-segment increment bound: a function whose derivative on `[a, b]` is bounded by `Kt / s²` has increment at most
`Kt / a` from `a` to `b`. -/
private lemma real_piece_bound (f f' : ℝ → ℂ) {Kt a b : ℝ} (hKt : 0 ≤ Kt) (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s) (hb : ∀ s ∈ Icc a b, ‖f' s‖ ≤ Kt / s ^ 2) :
    ‖f b - f a‖ ≤ Kt / a := by
  have hcont : ContinuousOn (fun s => f s - f a) (Icc a b) := fun s hs =>
    ((hd s hs).continuousAt.sub continuousAt_const).continuousWithinAt
  have hBc : ContinuousOn (fun s : ℝ => Kt * (a⁻¹ - s⁻¹)) (Icc a b) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.inv₀ continuousOn_id
    intro s hs
    exact ne_of_gt (lt_of_lt_of_le ha hs.1)
  have hBd : ∀ s ∈ Ico a b, HasDerivWithinAt (fun s : ℝ => Kt * (a⁻¹ - s⁻¹)) (Kt * (s ^ 2)⁻¹) (Ici s) s := by
    intro s hs
    have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hs.1)
    have h1 := ((hasDerivAt_inv hs0).const_sub a⁻¹).const_mul Kt
    exact (h1.congr_deriv (by ring)).hasDerivWithinAt
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun s => f s - f a) (f' := f') hcont
    (fun x hx => ((hd x (Ico_subset_Icc_self hx)).sub_const (f a)).hasDerivWithinAt)
    (B := fun s : ℝ => Kt * (a⁻¹ - s⁻¹)) (B' := fun s : ℝ => Kt * (s ^ 2)⁻¹)
    (by simp) hBc hBd (fun x hx => by
      have := hb x ⟨hx.1, hx.2.le⟩
      rw [div_eq_mul_inv] at this
      exact this)
  have hbinv : 0 ≤ Kt * b⁻¹ := mul_nonneg hKt (inv_nonneg.2 (le_trans ha.le hab))
  have hfin : Kt * (a⁻¹ - b⁻¹) ≤ Kt / a := by
    rw [div_eq_mul_inv, mul_sub]
    linarith
  have key2 : ‖f b - f a‖ ≤ Kt * (a⁻¹ - b⁻¹) := key (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  exact le_trans key2 hfin

/-- Under the formal room of the inner points, the profile and parameter coordinates lie in the room of the Gevrey
bounds of the actual formal coefficients. -/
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

/-- The order-one partial sum of the slow coefficient at a point whose formal arguments lie in the formal room is bounded by
the Gevrey constant. -/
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

/-- Along the inward path the difference of the inner slow primitive and its order-one truncation has a uniform bound.
Proof sketch: the path of `incrPath_geometry` (real segment `[R, ‖q‖]`, then `[‖q‖, q]`) lies in the polygon with
`Re > 0` and `‖ζ‖ ≥ ‖q‖ / 2`. `incrSlowPart_hasDerivAt` and `slopeTruncation_hasDerivAt` (order `1`) give derivatives `b / ζ`
and `b^{<1} / ζ`, so the difference has derivative `(b - b^{<1}) / ζ`. For `‖ζ‖ ≥ 1/c`, `‖b - b^{<1}‖ ≤ K² ‖ζ‖⁻¹`
(`lateral_remainder`, `J = 1`); on the bounded part `‖ζ‖ < 1/c` use `‖b‖ ≤ K` (`lateral_bound`). Integrate on each segment.
Source: `06-additive.tex:813–826`. -/
private theorem incrEntry_pathIntegral {S : AdditiveASpec}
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
    ∃ M : ℝ, ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖(slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R) (innerOuterModulus L R))
            (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
            (innerPoint S q z (additiveAComplexBoundedCLM C w)) -
          slowPrimitivePart S (canonicalPrimitive L upper (innerModulus L q R) (innerOuterModulus L R))
            (2 * (additiveAComplexBoundedCLM C w).1) (q / 2)
            (q / 2, (R : ℂ), innerAmplitudes S q z (additiveAComplexBoundedCLM C w))) -
        ((P.formal 1 (fun _ => .slope) (fun _ => 0)).truncation 0 1 1
            (lateralFormalArguments L.geometry S upper (innerModulus L q R) (innerOuterModulus L R)
              (innerPoint S q z (additiveAComplexBoundedCLM C w)))
            (L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) q)
            (L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) (q / 2)) -
          (P.formal 1 (fun _ => .slope) (fun _ => 0)).truncation 0 1 1
            (lateralFormalArguments L.geometry S upper (innerModulus L q R) (innerOuterModulus L R)
              (q / 2, (R : ℂ), innerAmplitudes S q z (additiveAComplexBoundedCLM C w)))
            (L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) (R : ℂ))
            (L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) (q / 2)))‖ ≤ M := by
  intro d r room
  obtain ⟨K, c, hK, hc, hrem⟩ := A.formal.lateral_remainder .slope 0
  obtain ⟨K₁, hK₁, hbnd⟩ := A.formal.lateral_bound .slope 0
  have hCst : 0 < A.formal.constant 1 (fun _ => .slope) := A.formal.constant_positive 1 _
  have hθpos : 0 < θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  obtain ⟨Kt, hKt_def⟩ : ∃ Kt : ℝ, Kt = K ^ 2 + (K₁ + A.formal.constant 1 (fun _ => .slope)) / c :=
    ⟨_, rfl⟩
  have hKt : 0 ≤ Kt := by
    rw [hKt_def]
    exact add_nonneg (sq_nonneg K) (div_nonneg (by linarith) hc.le)
  refine ⟨10 * Kt / θ₀, fun R q z w hI hw => ?_⟩
  have hq' : θ₀ < q.re := hI.1.1
  obtain ⟨hadm, hdisj, hRR, hqR⟩ := innerModulus_facts L hθ₀ hq' hI.2.1
  obtain ⟨hdom, -, -, -, -⟩ := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R R
    (innerModulus L q R) (innerOuterModulus L R) q z w hI hw hadm hdisj
  have hqn : θ₀ ≤ ‖q‖ := le_trans hq'.le (Complex.re_le_norm q)
  have hqpos : 0 < ‖q‖ := by linarith
  have hRpos : 0 < R := by linarith [hI.2.1, norm_nonneg q]
  have hpath := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R
    (innerModulus L q R) (innerOuterModulus L R) q z w hI hw hadm hdisj hRR hqR
  have hq₀ := hadm.1
  have hR₀ := hadm.2.2.2
  set y := additiveAComplexBoundedCLM C w with hy
  set a := innerAmplitudes S q z y with ha
  set q₀ := innerModulus L q R with hq₀def
  set R₀ := innerOuterModulus L R with hR₀def
  set F : ℂ → ℂ := fun ζ => slowPrimitivePart S (canonicalPrimitive L upper q₀ R₀) (2 * y.1) (q / 2)
      (q / 2, ζ, a) - (P.formal 1 (fun _ => .slope) (fun _ => 0)).truncation 0 1 1
        (lateralFormalArguments L.geometry S upper q₀ R₀ (q / 2, ζ, a))
        (L.geometry.logarithm upper q₀ R₀ ζ) (L.geometry.logarithm upper q₀ R₀ (q / 2)) with hF
  set E : ℂ → ℂ := fun ζ => L.entry .slope upper q₀ R₀ (q / 2, ζ, a) with hE
  set Pa : ℂ → ℂ := fun ζ => additiveASlowPartial L A.formal.coefficient .slope 1 upper q₀ R₀
    (q / 2, ζ, a) with hPa
  -- derivative of F on the path
  have hdiff : ∀ ζ : ℂ, ((∃ s ∈ uIcc R ‖q‖, ζ = (s : ℂ)) ∨
      (∃ t ∈ Icc (0 : ℝ) 1, ζ = (‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖))) → HasDerivAt F ((E ζ - Pa ζ) / ζ) ζ := by
    intro ζ hζ
    obtain ⟨hpoly, hre, -, -, hX⟩ := hpath ζ hζ
    have hV := incrSlowPart_hasDerivAt upper hq₀ hR₀ (2 * y.1) (q / 2) ζ a
      (innerAmplitudes_last q z y) ⟨hdom.1, hpoly, hdom.2.2⟩ hre
    have hT := slopeTruncation_hasDerivAt P upper hq₀ hR₀ (q / 2, ζ, a) (Or.inl (Or.inl hpoly)) hX 1
    have h := hV.sub hT
    exact h.congr_deriv (by simp only [hE, hPa]; ring)
  -- size of the derivative on the path
  have hbound : ∀ ζ : ℂ, ((∃ s ∈ uIcc R ‖q‖, ζ = (s : ℂ)) ∨
      (∃ t ∈ Icc (0 : ℝ) 1, ζ = (‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖))) → ‖(E ζ - Pa ζ) / ζ‖ ≤ Kt / ‖ζ‖ ^ 2 := by
    intro ζ hζ
    obtain ⟨hpoly, hre, hnorm, hwp, hX⟩ := hpath ζ hζ
    have hn : 0 < ‖ζ‖ := lt_of_lt_of_le (by linarith) hnorm
    have hEb : ‖E ζ‖ ≤ K₁ := by
      have h1 := hbnd upper q₀ R₀ (q / 2, ζ, a) [] hq₀ hR₀ (by simp) hwp
      simpa [hE, complexProfileJet, radialJetWeight] using h1
    have hPab : ‖Pa ζ‖ ≤ A.formal.constant 1 (fun _ => .slope) := by
      have hr := formal_gevrey_room P hX
      simpa [hPa] using slowPartial_one_le upper q₀ R₀ (q / 2, ζ, a) hr
    rw [norm_div]
    apply deriv_bound_aux hn hc (norm_nonneg _) hK₁.le hCst.le hKt_def
    · intro hcn
      have h1 := hrem upper q₀ R₀ (q / 2, ζ, a) [] 1 hq₀ hR₀ (by simp) le_rfl (by simpa using hcn) hwp
      simp only [complexProfileJet, radialJetWeight] at h1
      norm_num [Real.rpow_neg_one] at h1
      exact h1
    · intro _
      calc ‖E ζ - Pa ζ‖ ≤ ‖E ζ‖ + ‖Pa ζ‖ := norm_sub_le _ _
        _ ≤ K₁ + A.formal.constant 1 (fun _ => .slope) := add_le_add hEb hPab
  -- the complex piece from `‖q‖` to `q`
  have hcomplex : ‖F q - F ((‖q‖ : ℝ) : ℂ)‖ ≤ 8 * Kt / ‖q‖ := by
    set γ : ℝ → ℂ := fun t => ((‖q‖ : ℝ) : ℂ) + (t : ℂ) * (q - ((‖q‖ : ℝ) : ℂ)) with hγ
    have hγd : ∀ t : ℝ, HasDerivAt γ (q - ((‖q‖ : ℝ) : ℂ)) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have h2 := (h1.mul_const (q - ((‖q‖ : ℝ) : ℂ))).const_add ((‖q‖ : ℝ) : ℂ)
      simpa [hγ] using h2
    have hpt : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → (γ x) = (‖q‖ : ℂ) + (x : ℂ) * (q - ‖q‖) := fun x _ => rfl
    have hG := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun t : ℝ => F (γ t))
      (f' := fun x : ℝ => (q - ((‖q‖ : ℝ) : ℂ)) * ((E (γ x) - Pa (γ x)) / γ x))
      (C := 8 * Kt / ‖q‖)
      (fun x hx => ((hdiff (γ x) (Or.inr ⟨x, hx, hpt x hx⟩)).scomp x (hγd x)).hasDerivWithinAt)
      (fun x hx => by
        have hx1 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
        have hγn := (hpath (γ x) (Or.inr ⟨x, hx1, hpt x hx1⟩)).2.2.1
        have hb := hbound (γ x) (Or.inr ⟨x, hx1, hpt x hx1⟩)
        have hsq : Kt / ‖γ x‖ ^ 2 ≤ 4 * Kt / ‖q‖ ^ 2 := by
          have hpos : 0 < ‖q‖ / 2 := by linarith
          have h4 : ‖q‖ / 2 ≤ ‖γ x‖ := hγn
          have hsq2 : (‖q‖ / 2) ^ 2 ≤ ‖γ x‖ ^ 2 := pow_le_pow_left₀ hpos.le h4 2
          have : Kt / ‖γ x‖ ^ 2 ≤ Kt / (‖q‖ / 2) ^ 2 :=
            div_le_div_of_nonneg_left hKt (by positivity) hsq2
          calc Kt / ‖γ x‖ ^ 2 ≤ Kt / (‖q‖ / 2) ^ 2 := this
            _ = 4 * Kt / ‖q‖ ^ 2 := by field_simp; ring
        have hqlen : ‖q - ((‖q‖ : ℝ) : ℂ)‖ ≤ 2 * ‖q‖ := by
          have := norm_sub_le q ((‖q‖ : ℝ) : ℂ)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] at this
          linarith
        rw [norm_mul, norm_div]
        calc ‖q - ((‖q‖ : ℝ) : ℂ)‖ * (‖E (γ x) - Pa (γ x)‖ / ‖γ x‖)
            = ‖q - ((‖q‖ : ℝ) : ℂ)‖ * (‖(E (γ x) - Pa (γ x)) / γ x‖) := by rw [norm_div]
          _ ≤ (2 * ‖q‖) * (4 * Kt / ‖q‖ ^ 2) := by
            apply mul_le_mul hqlen (le_trans hb hsq) (norm_nonneg _) (by positivity)
          _ = 8 * Kt / ‖q‖ := by field_simp; ring)
    have h1 := hG 1 ⟨zero_le_one, le_rfl⟩
    have hγ1 : γ 1 = q := by simp [hγ]
    have hγ0 : γ 0 = ((‖q‖ : ℝ) : ℂ) := by simp [hγ]
    simp only [hγ1, hγ0, sub_zero, mul_one] at h1
    exact h1
  -- the real segment between `‖q‖` and `R`
  have hreal : ‖F (R : ℂ) - F ((‖q‖ : ℝ) : ℂ)‖ ≤ 2 * Kt / ‖q‖ := by
    set a₀ := min R ‖q‖ with ha₀def
    set b₀ := max R ‖q‖ with hb₀def
    have hab : a₀ ≤ b₀ := le_trans (min_le_left _ _) (le_max_left _ _)
    have ha₀ : 0 < a₀ := lt_min hRpos hqpos
    have ha₀2 : ‖q‖ / 2 ≤ a₀ := le_min (by linarith [hI.2.1]) (by linarith)
    have hsub : Icc a₀ b₀ ⊆ uIcc R ‖q‖ := by
      intro s hs
      rw [Set.mem_uIcc]
      rcases le_total R ‖q‖ with h | h
      · left
        have e1 : a₀ = R := min_eq_left h
        have e2 : b₀ = ‖q‖ := max_eq_right h
        rw [e1, e2] at hs
        exact hs
      · right
        have e1 : a₀ = ‖q‖ := min_eq_right h
        have e2 : b₀ = R := max_eq_left h
        rw [e1, e2] at hs
        exact hs
    have hd : ∀ s ∈ Icc a₀ b₀, HasDerivAt (fun s : ℝ => F (s : ℂ)) ((E (s : ℂ) - Pa (s : ℂ)) / (s : ℂ)) s := by
      intro s hs
      exact (hdiff (s : ℂ) (Or.inl ⟨s, hsub hs, rfl⟩)).comp_ofReal
    have hb : ∀ s ∈ Icc a₀ b₀, ‖(E (s : ℂ) - Pa (s : ℂ)) / (s : ℂ)‖ ≤ Kt / s ^ 2 := by
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le ha₀ hs.1
      have h1 := hbound (s : ℂ) (Or.inl ⟨s, hsub hs, rfl⟩)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0] at h1
      exact h1
    have hR1 := real_piece_bound (fun s : ℝ => F (s : ℂ)) (fun s : ℝ => (E (s : ℂ) - Pa (s : ℂ)) / (s : ℂ))
      hKt ha₀ hab hd hb
    have hK2 : Kt / a₀ ≤ 2 * Kt / ‖q‖ := by
      calc Kt / a₀ ≤ Kt / (‖q‖ / 2) := div_le_div_of_nonneg_left hKt (by linarith) ha₀2
        _ = 2 * Kt / ‖q‖ := by rw [div_div_eq_mul_div]; ring
    have hfin := le_trans hR1 hK2
    rcases le_total R ‖q‖ with h | h
    · have e1 : a₀ = R := min_eq_left h
      have e2 : b₀ = ‖q‖ := max_eq_right h
      rw [e1, e2] at hfin
      rw [norm_sub_rev]
      exact hfin
    · have e1 : a₀ = ‖q‖ := min_eq_right h
      have e2 : b₀ = R := max_eq_left h
      rw [e1, e2] at hfin
      exact hfin
  have hsplit : F q - F (R : ℂ) = (F q - F ((‖q‖ : ℝ) : ℂ)) + (F ((‖q‖ : ℝ) : ℂ) - F (R : ℂ)) := by ring
  have hfinal : ‖F q - F (R : ℂ)‖ ≤ 10 * Kt / ‖q‖ := by
    rw [hsplit]
    have h2 : ‖F ((‖q‖ : ℝ) : ℂ) - F (R : ℂ)‖ ≤ 2 * Kt / ‖q‖ := by
      rw [norm_sub_rev]
      exact hreal
    calc ‖(F q - F ((‖q‖ : ℝ) : ℂ)) + (F ((‖q‖ : ℝ) : ℂ) - F (R : ℂ))‖
        ≤ ‖F q - F ((‖q‖ : ℝ) : ℂ)‖ + ‖F ((‖q‖ : ℝ) : ℂ) - F (R : ℂ)‖ := norm_add_le _ _
      _ ≤ 8 * Kt / ‖q‖ + 2 * Kt / ‖q‖ := add_le_add hcomplex h2
      _ = 10 * Kt / ‖q‖ := by ring
  have hmono : 10 * Kt / ‖q‖ ≤ 10 * Kt / θ₀ := div_le_div_of_nonneg_left (by linarith) hθpos hqn
  refine le_trans (le_of_eq (congrArg norm ?_)) (le_trans hfinal hmono)
  simp only [hF, innerPoint, ← ha]
  ring

/-- The inner truncation of the formal slope primitive is uniformly bounded (order `1`, clock `q`, inner endpoint).
Proof sketch: the lateral arguments at the inner point are `innerFormalArguments S z y` (`innerPoint_working`), which lie in the
formal room; the degree of the one-letter word is `0` (`slowWordDegree`), so the truncation is the order-zero polynomial at
`ℓ = log_L q - log_L (q/2) = log 2` (`lateral_logarithm_eq_log`). `gevrey` (`i = 0`, `k = 1`, `j = 0`) bounds the coefficients
of that polynomial by `constant`. Source: `06-additive.tex:773–779`. -/
private theorem incrEntry_innerTruncation {S : AdditiveASpec}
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
    ∃ D : ℝ, ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖(P.formal 1 (fun _ => .slope) (fun _ => 0)).truncation 0 1 1
          (lateralFormalArguments L.geometry S upper (innerModulus L q R) (innerOuterModulus L R)
            (innerPoint S q z (additiveAComplexBoundedCLM C w)))
          (L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) q)
          (L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) (q / 2))‖ ≤ D := by
  intro d r room
  refine ⟨(P.formal 1 (fun _ => .slope) (fun _ => 0)).constant * (1 + |Real.log 2|),
    fun R q z w hI hw => ?_⟩
  have hq' : θ₀ < q.re := hI.1.1
  obtain ⟨hadm, hdisj, hRR, hqR⟩ := innerModulus_facts L hθ₀ hq' hI.2.1
  obtain ⟨hdom, hqre, hqhre, -, -⟩ := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R R
    (innerModulus L q R) (innerOuterModulus L R) q z w hI hw hadm hdisj
  have hhalf : (q / 2 : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt (innerModulus L q R) (innerOuterModulus L R) upper := hdom.1.1
  have hlogh : L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) (q / 2) =
      Complex.log (q / 2) :=
    lateral_logarithm_eq_log L.geometry upper hadm.1 hadm.2.2.2 hhalf (Or.inl hqhre)
  obtain ⟨hpq, hqre0, -, -, hX⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R
    (innerModulus L q R) (innerOuterModulus L R) q z w hI hw hadm hdisj hRR hqR q
    (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩)
  have hlogq : L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) q =
      Complex.log q :=
    lateral_logarithm_eq_log L.geometry upper hadm.1 hadm.2.2.2 hpq (Or.inl hqre0)
  have hq0 : q ≠ 0 := fun h => by simp [h] at hqre0
  have hlog2 : Complex.log q - Complex.log (q / 2) = ((Real.log 2 : ℝ) : ℂ) := by
    have h2 : q / 2 = ((1 / 2 : ℝ) : ℂ) * q := by push_cast; ring
    rw [h2, Complex.log_ofReal_mul (by norm_num) hq0]
    have hl : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hl]
    push_cast
    ring
  have hX' : lateralFormalArguments L.geometry S upper (innerModulus L q R) (innerOuterModulus L R)
      (innerPoint S q z (additiveAComplexBoundedCLM C w)) ∈ formalSlowRoom S (P.profileRadius / 2)
        (P.parameterRadius / 2) := hX
  have hG := (P.formal 1 (fun _ => .slope) (fun _ => 0)).gevrey 0 1 0
    (lateralFormalArguments L.geometry S upper (innerModulus L q R) (innerOuterModulus L R)
      (innerPoint S q z (additiveAComplexBoundedCLM C w)))
    (by norm_num) (le_refl 1) (formal_room_of_slow P hX').1 (formal_room_of_slow P hX').2
  have hdeg := (P.formal 1 (fun _ => .slope) (fun _ => 0)).log_degree 0 1 0
    (lateralFormalArguments L.geometry S upper (innerModulus L q R) (innerOuterModulus L R)
      (innerPoint S q z (additiveAComplexBoundedCLM C w)))
    (by norm_num) (le_refl 1) (formal_room_of_slow P hX').1 (formal_room_of_slow P hX').2
  simp [Finset.sum_range_succ] at hG
  have hdeg1 : ((P.formal 1 (fun _ => .slope) (fun _ => 0)).polynomial 0 1 0
      (lateralFormalArguments L.geometry S upper (innerModulus L q R) (innerOuterModulus L R)
        (innerPoint S q z (additiveAComplexBoundedCLM C w)))).natDegree ≤ 1 := by
    simpa using hdeg
  rw [truncation_one_eq, hlogq, hlogh, hlog2]
  have hev := poly_eval_norm_le _ hdeg1 ((Real.log 2 : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at hev
  refine le_trans hev (mul_le_mul_of_nonneg_right ?_ (by positivity))
  simpa using hG

/-- The lateral order-one truncation at the anchor equals the normalization truncation up to a bounded error.
Proof sketch: at `(q/2, R, a)` the lateral arguments equal `principalFormalArguments S q R u`: positive slots `χ z^{d e} q^{-e} R^e`
agree; negative slots `χ 2^{-e} (R/(q/2))^e = χ (R/q)^e`; the clock correction `2 δ (q/2)/R = δ q / R`. The logarithms
differ by `log 2`, and the order-zero polynomial is linear in its logarithm (`log_degree`), so the difference is
`c₁ log 2` with `|c₁| ≤ constant` (`gevrey`). Source: `06-additive.tex:773–779,813–826`. -/
private theorem incrEntry_clockShift {S : AdditiveASpec}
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
    ∃ C₁ : ℝ, ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖(P.formal 1 (fun _ => .slope) (fun _ => 0)).truncation 0 1 1
          (lateralFormalArguments L.geometry S upper (innerModulus L q R) (innerOuterModulus L R)
            (q / 2, (R : ℂ), innerAmplitudes S q z (additiveAComplexBoundedCLM C w)))
          (L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) (R : ℂ))
          (L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) (q / 2)) -
        slopeTruncAt P 1 R q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))‖ ≤ C₁ := by
  intro d r room
  refine ⟨(P.formal 1 (fun _ => .slope) (fun _ => 0)).constant * |Real.log 2|,
    fun R q z w hI hw => ?_⟩
  have hq' : θ₀ < q.re := hI.1.1
  obtain ⟨hadm, hdisj, hRR, hqR⟩ := innerModulus_facts L hθ₀ hq' hI.2.1
  obtain ⟨hdom, hqre, hqhre, -, -⟩ := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R R
    (innerModulus L q R) (innerOuterModulus L R) q z w hI hw hadm hdisj
  have hhalf : (q / 2 : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt (innerModulus L q R) (innerOuterModulus L R) upper := hdom.1.1
  have hlogh : L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) (q / 2) =
      Complex.log (q / 2) :=
    lateral_logarithm_eq_log L.geometry upper hadm.1 hadm.2.2.2 hhalf (Or.inl hqhre)
  have hq0 : q ≠ 0 := fun h => by simp [h] at hqre
  obtain ⟨hRpoly, hRre, -, -, hX⟩ := incrPath_geometry P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper R
    (innerModulus L q R) (innerOuterModulus L R) q z w hI hw hadm hdisj hRR hqR (R : ℂ)
    (Or.inl ⟨R, Set.left_mem_uIcc, rfl⟩)
  have hR0 : 0 < R := by simpa using hRre
  have hlogR : L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) (R : ℂ) =
      Complex.log (R : ℂ) :=
    lateral_logarithm_eq_log L.geometry upper hadm.1 hadm.2.2.2 hRpoly (Or.inl hRre)
  have hLFA := lateralFormalArguments_anchor (z := z) L.geometry upper (innerModulus L q R)
    (innerOuterModulus L R) hq0 (additiveAComplexBoundedCLM C w) R hlogR hlogh
  rw [hLFA] at hX
  have hG := (P.formal 1 (fun _ => .slope) (fun _ => 0)).gevrey 0 1 0
    (principalFormalArguments S q (R : ℂ) (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w)))
    (by norm_num) (le_refl 1) (formal_room_of_slow P hX).1 (formal_room_of_slow P hX).2
  have hdeg := (P.formal 1 (fun _ => .slope) (fun _ => 0)).log_degree 0 1 0
    (principalFormalArguments S q (R : ℂ) (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w)))
    (by norm_num) (le_refl 1) (formal_room_of_slow P hX).1 (formal_room_of_slow P hX).2
  simp [Finset.sum_range_succ] at hG
  have hdeg1 : ((P.formal 1 (fun _ => .slope) (fun _ => 0)).polynomial 0 1 0
      (principalFormalArguments S q (R : ℂ) (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w)))).natDegree
        ≤ 1 := by
    simpa using hdeg
  have hlogR' : L.geometry.logarithm upper (innerModulus L q R) (innerOuterModulus L R) (R : ℂ) =
      ((Real.log R : ℝ) : ℂ) := by
    rw [hlogR, ← Complex.ofReal_log hR0.le]
  unfold slopeTruncAt
  rw [hLFA, truncation_one_eq, truncation_one_eq, hlogR', hlogh, complex_log_half hq0]
  have hdiff := poly_eval_sub_norm_le _ hdeg1
    (((Real.log R : ℝ) : ℂ) - (Complex.log q - Complex.log 2)) (((Real.log R : ℝ) : ℂ) - Complex.log q)
  have hA : (((Real.log R : ℝ) : ℂ) - (Complex.log q - Complex.log 2)) -
      (((Real.log R : ℝ) : ℂ) - Complex.log q) = Complex.log 2 := by ring
  have hn : ‖Complex.log 2‖ = |Real.log 2| := by rw [complex_log_two, Complex.norm_real, Real.norm_eq_abs]
  rw [hA, hn] at hdiff
  refine le_trans hdiff (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) hG

/-- The normalized slow increment at the inner point is bounded uniformly in the anchor.
Proof sketch: split the inward path (`incrPath_geometry`) at modulus `ρ₀ := max ‖q‖ (2/c)` (`c` the cutoff of
`A.formal.lateral_remainder .slope 0`). On the part of modulus `≥ ρ₀` compare with the order-one truncation as in
`incrEntry_comparison` (`J = 1`: `‖b - b^{<1}‖ ≤ K² ‖ζ‖^{-1}`, dyadic pieces give `≤ 4 K²`); on the part of modulus `≤ ρ₀` (only when
`‖q‖ < 2/c`: a bounded piece of length `≤ 4/c + 2 ‖q‖`, `‖ζ‖ ≥ ‖q‖/2 ≥ 1/2`) bound `b` by `A.formal.lateral_bound .slope 0` (`≤ K`).
`slopeTruncAt` at orders `1` and `max 1 ⌊ε R⌋` differ by `slopeTruncAt_tail`'s bound (`≤ 2 G₀`) when `R ≥ 2 G₀`, and both are bounded by the
Gevrey bound otherwise (`R` bounded); the order-one truncations at `ρ₀` and at `q` are bounded (`FormalSlowPrimitives.gevrey`,
`|log (ρ₀/q)| ≤ log (2/c) + π`). Source: `06-additive.tex:813–826`. -/
theorem incrEntry_bounded {S : AdditiveASpec}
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
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (R : ℝ) (q z : ℂ) (w : ComplexSpace a), InnerValid θ₀ α₀ upper d r R q z → w ∈ room →
      ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w)‖ ≤ G := by
  intro d r room
  obtain ⟨G₀, hG₀1, hG₀⟩ := slopeTruncAt_tail P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  obtain ⟨M, hM⟩ := incrEntry_pathIntegral P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  obtain ⟨D, hD⟩ := incrEntry_innerTruncation P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  obtain ⟨C₁, hC₁⟩ := incrEntry_clockShift P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  have hG₀pos : 0 < 2 * G₀ := by linarith
  refine ⟨1 / (2 * G₀), div_pos one_pos hG₀pos, fun ε hε hεle =>
    ⟨|M| + |D| + |C₁| + G₀ + 1, ?_, fun R q z w hI hw => ?_⟩⟩
  · have := abs_nonneg M
    have := abs_nonneg D
    have := abs_nonneg C₁
    linarith
  · have hNN : ‖slowChargeNormalization P ε R q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w)) -
        slopeTruncAt P 1 R q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))‖ ≤ G₀ := by
      rw [slowChargeNormalization_eq]
      have h1 : ε * (2 * G₀) ≤ 1 := (le_div_iff₀ hG₀pos).mp hεle
      rcases lt_or_ge R (2 * G₀) with hR2 | hR2
      · have hεR : ε * R < 1 := by
          have := mul_lt_mul_of_pos_left hR2 hε
          linarith
        have hfl : ⌊ε * R⌋₊ = 0 := Nat.floor_eq_zero.mpr hεR
        have hmax : max 1 ⌊ε * R⌋₊ = 1 := by rw [hfl]; norm_num
        rw [hmax, sub_self, norm_zero]
        linarith
      · have hR0 : 0 ≤ R := by linarith
        have hJ1 : (1 : ℝ) ≤ R / (2 * G₀) := by
          rw [le_div_iff₀ hG₀pos]
          linarith
        have hεR2 : ε * R ≤ R / (2 * G₀) := by
          rw [le_div_iff₀ hG₀pos]
          have := mul_le_mul_of_nonneg_left h1 hR0
          nlinarith
        have hfloor : (⌊ε * R⌋₊ : ℝ) ≤ R / (2 * G₀) :=
          le_trans (Nat.floor_le (mul_nonneg hε.le hR0)) hεR2
        have hJmax : ((max 1 ⌊ε * R⌋₊ : ℕ) : ℝ) ≤ R / (2 * G₀) := by
          rw [Nat.cast_max]
          push_cast
          exact max_le hJ1 hfloor
        have hT := hG₀ R q z w 1 (max 1 ⌊ε * R⌋₊) hI hw le_rfl (le_max_left _ _)
          (by exact_mod_cast hJ1) hJmax
        have hmin : min 1 (max 1 ⌊ε * R⌋₊) = 1 := min_eq_left (le_max_left _ _)
        rw [hmin] at hT
        rw [norm_sub_rev]
        refine le_trans hT (le_of_eq ?_)
        push_cast
        ring
    unfold incrEntry incrValue
    have hE := hM R q z w hI hw
    have hTq := hD R q z w hI hw
    have hTR := hC₁ R q z w hI hw
    refine le_trans (norm_decomp_four _ _ _ _ _ _ hE hTq hNN hTR) ?_
    linarith [le_abs_self M, le_abs_self D, le_abs_self C₁]

end Hilbert16.AdditiveA
