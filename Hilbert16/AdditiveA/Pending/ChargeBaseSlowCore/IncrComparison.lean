import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ChargeSeries
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageExistence
import Hilbert16.AdditiveA.PassageRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrCongr
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.IncrPath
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
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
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
import Hilbert16.Blueprint.Elimination.FormalPrimitives.InnerTruncation
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Inward comparison of the slow increment with the formal slope primitive -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Integrated decay along a real ray: if `‖F' s‖ ≤ M s^{-(J+1)}` on `[a, b]` with `a > 0`, then `‖F b - F a‖ ≤ M a^{-J}`. -/
private lemma radial_tail_bound {F F' : ℝ → ℂ} {a b : ℝ} {J : ℕ} {M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hJ : 1 ≤ J) (hM : 0 ≤ M) (hd : ∀ s ∈ Icc a b, HasDerivAt F (F' s) s)
    (hbd : ∀ s ∈ Icc a b, ‖F' s‖ ≤ M * (s ^ (J + 1))⁻¹) :
    ‖F b - F a‖ ≤ M * (a ^ J)⁻¹ := by
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := ⟨J - 1, by omega⟩
  have hpos : ∀ s ∈ Icc a b, 0 < s := fun s hs => lt_of_lt_of_le ha hs.1
  -- the boundary function `B s = M (a^J)⁻¹ - M (s^J)⁻¹` has derivative `M J (s^(J+1))⁻¹`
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

/-- Mean value inequality on a complex segment with a constant bound on the derivative. -/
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

/-- The principal logarithm of a clock splits at the half clock. -/
private lemma log_eq_log_two_add_log_half {q : ℂ} (hq : q ≠ 0) :
    Complex.log q = Complex.log 2 + Complex.log (q / 2) := by
  have hq2 : q / 2 ≠ 0 := div_ne_zero hq two_ne_zero
  have h := Complex.log_ofReal_mul (r := 2) (by norm_num) hq2
  have hc : ((2 : ℝ) : ℂ) * (q / 2) = q := by push_cast; ring
  rw [hc, Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)] at h
  simpa using h

/-- The lateral formal arguments at the inner point `(q / 2, ζ, innerAmplitudes)` and at the clock point
`(q, ζ, innerUnitAmplitudes)` coincide when the lateral logarithms at `q` and `q / 2` are principal. -/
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
      simp only [hw, hneg, if_false, ite_false, hAlast, hUlast]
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
        simp only [hnp, h, if_true, if_false, ite_true, ite_false, mul_one]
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
        simp only [h, hnn, if_true, if_false, ite_true, ite_false]
  · rw [Fin.append_right, Fin.append_right]
    simp [innerAmplitudes, innerUnitAmplitudes, Fin.append_right]

/-- With principal lateral logarithms at the two points, the lateral formal arguments are the principal ones. -/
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

/-- At the inner endpoint `ζ = q` the principal formal arguments of the unit amplitudes are the inner formal arguments. -/
private lemma innerUnit_principal_eq_formal {S : AdditiveASpec} (q z : ℂ)
    (y : AdditiveABoundedPoint S) :
    principalFormalArguments S q q (innerUnitAmplitudes S q z y) = innerFormalArguments S z y := by
  funext k
  unfold principalFormalArguments innerUnitAmplitudes innerFormalArguments
  refine Fin.addCases (fun k' => ?_) (fun i => ?_) k
  · simp only [Fin.append_left]
    refine Fin.lastCases ?_ (fun j => ?_) k'
    · rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) from rfl]
      have hw : additiveSlowWeight S.slow (Fin.natAdd S.slow.count (0 : Fin 1)) = -1 := by
        simp [additiveSlowWeight, Fin.append_right]
      have hneg : ¬ (0 : ℚ) < -1 := by norm_num
      simp only [hw, hneg, if_false, ite_false, sub_self, mul_zero, Complex.exp_zero, mul_one]
      rw [Fin.append_right, Fin.append_right]
    · have hw : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        unfold additiveSlowWeight
        exact Fin.append_left _ _ j
      simp only [Fin.castSucc, hw, Fin.append_left]
      rcases lt_trichotomy (S.slow.exponent j) 0 with h | h | h
      · have hnp : ¬ (0 : ℚ) < S.slow.exponent j := not_lt.2 h.le
        simp only [hnp, h, if_false, if_true, ite_false, ite_true, mul_one, Complex.exp_zero, sub_self,
          mul_zero, Complex.ofReal_zero]
      · simp [h]
      · have hnn : ¬ S.slow.exponent j < 0 := not_lt.2 h.le
        have hinv : Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q) *
            Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * Complex.log q) = 1 := by
          rw [← Complex.exp_add, show -((S.slow.exponent j : ℚ) : ℂ) * Complex.log q +
            ((S.slow.exponent j : ℚ) : ℂ) * Complex.log q = 0 by ring, Complex.exp_zero]
        simp only [h, hnn, if_true, if_false, ite_true, ite_false, sub_self, mul_zero, Complex.exp_zero,
          mul_one]
        linear_combination (y.2.1 j * z ^ innerPositivePower S j) * hinv
  · rw [Fin.append_right, Fin.append_right]
    simp [Fin.append_right]

/-- The clock-correction lateral profile at the endpoint `ζ` is `δ q' / ζ`, where `q'` is the lateral clock point. -/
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

/-- The slow part of the canonical slope primitive at the inner clock `q / 2`, as a function of its endpoint `ζ`, has
derivative `b(ζ) / ζ` at the inner point: `b` is the state slope at the graph of the lateral construction.
Proof: as `slowPart_hasDerivAt` (SlowPartDeriv.lean), with the endpoint in the lateral polygon domain, using
`canonicalPrimitive_spec` and `inner_last_profile`. Source: `06-additive.tex:729–733,813–826`. -/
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
  simp only [AdditiveALateralLinearization.entry, slowPrimitivePart]
  ring

/-- Obstacle gap at the inner clock: `η + tilt·x - obstacle·q₀ ≥ tilt·n/2` for `|q| = n`, `re q = x > 0`. -/
private lemma inner_gap_q_lower {upper : Bool} {tilt obs α₀ x y n q₀ : ℝ}
    (ht : 0 < tilt) (htl : tilt < 1 / 8) (hα : 0 ≤ α₀) (hα' : α₀ ≤ tilt / 64)
    (ho : 0 < obs) (hob : obs < tilt / 4) (hq₀ : 0 < q₀) (hq₀n : q₀ < n)
    (hx : 0 < x) (hn0 : 0 ≤ n) (hn : n ^ 2 = x ^ 2 + y ^ 2)
    (hcone : -(α₀ * x) < (if upper then y else -y)) :
    tilt * n / 2 ≤ (if upper then y else -y) + tilt * x - obs * q₀ := by
  have hxn : x ≤ n := by nlinarith [sq_nonneg y]
  have hobn : obs * q₀ ≤ tilt / 4 * n := by
    have h1 : obs * q₀ ≤ obs * n := mul_le_mul_of_nonneg_left hq₀n.le ho.le
    have h2 : obs * n ≤ tilt / 4 * n := mul_le_mul_of_nonneg_right hob.le hn0
    linarith
  have hη2 : (if upper then y else -y) ^ 2 = y ^ 2 := by
    cases upper <;> simp
  generalize hη : (if upper then y else -y) = η at hcone hη2 ⊢
  rcases le_or_gt 0 η with hpos | hneg
  · have hsq : (n - x) ^ 2 ≤ η ^ 2 := by
      rw [hη2]; nlinarith
    have hηge : n - x ≤ η := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hxn (by linarith : (0 : ℝ) ≤ 1 - tilt)]
  · have hαx : α₀ * x ≤ tilt / 64 * x := mul_le_mul_of_nonneg_right hα' hx.le
    have hηabs : -η < tilt / 64 * x := by linarith
    have hy2 : η ^ 2 < (x / 512) ^ 2 := by
      have hlt : tilt / 64 * x < x / 512 := by nlinarith
      nlinarith
    have hx2 : (99 / 100 * n) ^ 2 ≤ x ^ 2 := by nlinarith
    have hxn99 : 99 / 100 * n ≤ x := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hxn99 ht.le]

/-- The inner clock lies in the polygon of the lateral construction. -/
private lemma inner_poly_q {upper : Bool} (G : AdditiveLateralGeometry) {q₀ R₀ α₀ : ℝ} {q : ℂ}
    (hfac : 8 < G.factor) (hslope : 2 < G.slope) (ht : 0 < G.tilt) (htl : G.tilt < 1 / 8)
    (hα : 0 ≤ α₀) (hα' : α₀ ≤ G.tilt / 64) (ho : 0 < G.obstacle) (hob : G.obstacle < G.tilt / 4)
    (hq₀ : 0 < q₀) (hq₀n : q₀ < ‖q‖) (hR : ‖q‖ < R₀) (hx : 0 < q.re)
    (hcone : -(α₀ * q.re) < (if upper then q.im else -q.im)) :
    q ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper := by
  have hn0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hn : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hgap := inner_gap_q_lower ht htl hα hα' ho hob hq₀ hq₀n hx hn0 hn hcone
  have hre1 : |q.re| = q.re := abs_of_pos hx
  have hR0 : 0 < R₀ := lt_of_le_of_lt hn0 hR
  have hreN : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have himN : |q.im| ≤ ‖q‖ := Complex.abs_im_le_norm q
  unfold additivePolygon
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hab : |q.re| ≤ ‖q‖ := Complex.abs_re_le_norm q
    have h1 : 7 * R₀ ≤ G.factor * R₀ - |q.re| := by nlinarith
    have h2 : 2 * (7 * R₀) ≤ G.slope * (G.factor * R₀ - |q.re|) :=
      mul_le_mul hslope.le h1 (by linarith) (by linarith)
    nlinarith [himN, hR]
  · rw [hre1]
    have := hgap
    nlinarith

/-- Points of the real ray between `‖q‖/2` and `max R ‖q‖` lie in the polygon of the lateral construction. -/
private lemma inner_poly_real {G : AdditiveLateralGeometry} {upper : Bool} {q₀ R₀ n s : ℝ}
    (hfac : 8 < G.factor) (hslope : 2 < G.slope) (ho : 0 < G.obstacle) (hob : G.obstacle < G.tilt / 4)
    (hq₀ : 0 < q₀) (hq₀n : q₀ < n) (hs : n / 2 ≤ s) (hsR : s ≤ R₀) (hR0 : 0 < R₀) :
    (s : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper := by
  have hs0 : 0 < s := by linarith
  have ht : 0 < G.tilt := by nlinarith
  unfold additivePolygon
  simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, mul_zero, zero_lt_iff, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have h1 : 0 < G.factor * R₀ - s := by nlinarith
    have h2 : 0 < G.slope * (G.factor * R₀ - |s|) := by
      rw [abs_of_pos hs0]; exact mul_pos (by linarith) h1
    simpa using h2
  · rw [abs_of_pos hs0]
    cases upper <;> simp <;> nlinarith

set_option maxHeartbeats 1000000 in
/-- The segment from `‖q‖` to the inner clock: membership in the polygon, the obstacle gap, and the modulus bounds. -/
private lemma inner_poly_seg {upper : Bool} (G : AdditiveLateralGeometry) {q₀ R₀ α₀ : ℝ} {q : ℂ} {t : ℝ}
    (hfac : 8 < G.factor) (hslope : 2 < G.slope) (ht : 0 < G.tilt) (htl : G.tilt < 1 / 8)
    (hα : 0 ≤ α₀) (hα' : α₀ ≤ G.tilt / 64) (ho : 0 < G.obstacle) (hob : G.obstacle < G.tilt / 4)
    (hq₀ : 0 < q₀) (hq₀n : q₀ < ‖q‖) (hR : ‖q‖ < R₀) (hx : 0 < q.re)
    (hcone : -(α₀ * q.re) < (if upper then q.im else -q.im)) (htI : t ∈ Icc (0 : ℝ) 1) :
    (‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper ∧
    G.tilt * ‖q‖ / 2 ≤ (if upper then ((‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)).im else -((‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)).im)
      + G.tilt * ((‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)).re - G.obstacle * q₀ ∧
    ‖(‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)‖ ≤ ‖q‖ ∧ ‖q‖ / 2 ≤ ‖(‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)‖ ∧
    0 < ((‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)).re := by
  set n := ‖q‖ with hndef
  set x := q.re with hxdef
  set y := q.im with hydef
  have hn0 : 0 < n := lt_of_lt_of_le hq₀ hq₀n.le
  have hn : n ^ 2 = x ^ 2 + y ^ 2 := by
    rw [hndef, Complex.sq_norm, Complex.normSq_apply, hxdef, hydef]; ring
  have hxn : x ≤ n := Complex.re_le_norm q
  have hyn : |y| ≤ n := Complex.abs_im_le_norm q
  have ht0 : 0 ≤ t := htI.1
  have ht1 : t ≤ 1 := htI.2
  have hgapq := inner_gap_q_lower ht htl hα hα' ho hob hq₀ (by simpa using hq₀n) hx hn0.le hn hcone
  set ζ : ℂ := (n : ℂ) + (t : ℂ) * (q - n) with hζdef
  have hζre : ζ.re = (1 - t) * n + t * x := by
    rw [hζdef]; simp [Complex.add_re, Complex.mul_re, Complex.sub_re]; ring
  have hζim : ζ.im = t * y := by
    rw [hζdef]; simp [Complex.mul_im, hydef]
  have hηζ : (if upper then ζ.im else -ζ.im) = t * (if upper then y else -y) := by
    rw [hζim]; cases upper <;> simp <;> ring
  have hgapn : G.tilt * n / 2 ≤ G.tilt * n - G.obstacle * q₀ := by
    have h1 : G.obstacle * q₀ ≤ G.tilt / 4 * n := by
      have h2 : G.obstacle * q₀ ≤ G.obstacle * n := mul_le_mul_of_nonneg_left hq₀n.le ho.le
      have h3 : G.obstacle * n ≤ G.tilt / 4 * n := mul_le_mul_of_nonneg_right hob.le hn0.le
      linarith
    nlinarith
  have hgap_total : G.tilt * n / 2 ≤ (if upper then ζ.im else -ζ.im) + G.tilt * ζ.re - G.obstacle * q₀ := by
    rw [hηζ, hζre]
    have hsplit : t * (if upper then y else -y) + G.tilt * ((1 - t) * n + t * x) - G.obstacle * q₀ =
        (1 - t) * (G.tilt * n - G.obstacle * q₀) + t * ((if upper then y else -y) + G.tilt * x - G.obstacle * q₀) := by
      ring
    rw [hsplit]
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hgapn), mul_nonneg ht0 (sub_nonneg.2 hgapq)]
  have hζpos : 0 < ζ.re := by
    rw [hζre]; nlinarith
  have hζle : ‖ζ‖ ≤ n := by
    have hsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq2 : ‖ζ‖ ^ 2 ≤ n ^ 2 := by
      rw [hsq, hζre, hζim]
      nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1), mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) hn0.le]
    exact (pow_le_pow_iff_left₀ (norm_nonneg ζ) hn0.le two_ne_zero).1 hsq2
  have hζge : n / 2 ≤ ‖ζ‖ := by
    have hsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq2 : (n / 2) ^ 2 ≤ ‖ζ‖ ^ 2 := by
      rw [hsq, hζre, hζim]
      nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1), mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1)) hn0.le,
        mul_nonneg (mul_nonneg ht0 hx.le) hn0.le, sq_nonneg (t - 1/2)]
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg ζ) two_ne_zero).1 hsq2
  refine ⟨?_, hgap_total, hζle, hζge, hζpos⟩
  unfold additivePolygon
  simp only [Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hab : |ζ.re| = ζ.re := abs_of_pos hζpos
    have hre_le : ζ.re ≤ n := by rw [hζre]; nlinarith
    have h1 : 7 * R₀ ≤ G.factor * R₀ - |ζ.re| := by rw [hab]; nlinarith
    have h2 : 2 * (7 * R₀) ≤ G.slope * (G.factor * R₀ - |ζ.re|) :=
      mul_le_mul hslope.le h1 (by linarith) (by linarith)
    have h3 : |ζ.im| ≤ n := by
      rw [hζim, abs_mul, abs_of_nonneg ht0]
      nlinarith [abs_nonneg y]
    nlinarith
  · rw [abs_of_pos hζpos]
    have htn : 0 < G.tilt * n := mul_pos ht hn0
    linarith [hgap_total]

/-- The padding constant of the lateral geometry satisfies `padding · sqrt(1 + tilt²) ≤ tilt`, from the radial room at `q₀`. -/
private lemma inner_padding_le (G : AdditiveLateralGeometry) {upper : Bool} {q₀ R₀ : ℝ}
    (hq₀ : G.threshold < q₀) (hR₀ : 4 * q₀ < R₀) (ht : 0 < G.tilt) (htl : G.tilt < 1 / 8)
    (ho : 0 < G.obstacle) (hob : G.obstacle < G.tilt / 4) :
    G.padding * Real.sqrt (1 + G.tilt ^ 2) ≤ G.tilt := by
  have hq0 : 0 < q₀ := lt_trans zero_lt_one (lt_trans G.threshold_large hq₀)
  have hradial := G.radial_room upper q₀ R₀ q₀ hq₀ hR₀ ⟨le_rfl, by linarith⟩
  have hball := hradial.2
  set N := Real.sqrt (1 + G.tilt ^ 2) with hNdef
  have hNpos : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hNsq : N ^ 2 = 1 + G.tilt ^ 2 := Real.sq_sqrt (by positivity)
  have hN1 : 1 ≤ N := by nlinarith
  have hpad_pos : 0 < G.padding := G.padding_positive
  have hpad1 : G.padding ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    have h0 : (0 : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper := by
      apply hball
      rw [Metric.mem_ball, dist_zero_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
      nlinarith
    have hPc := (show (0 : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper from h0).2.2.2
    have hneg : G.obstacle * q₀ < 0 := by
      cases upper
      · simpa using hPc
      · simpa using hPc
    nlinarith [mul_pos ho hq0]
  -- witnesses at distance `u N` from `q₀` give `u N² < (tilt - obstacle) q₀`
  have key : ∀ u : ℝ, 0 ≤ u → u * N < G.padding * q₀ → u * N ^ 2 < (G.tilt - G.obstacle) * q₀ := by
    intro u hu0 hu
    set w₀ : ℂ := ⟨q₀ - u * G.tilt, if upper then -u else u⟩ with hw₀
    have hre : w₀.re = q₀ - u * G.tilt := rfl
    have him : w₀.im = if upper then -u else u := rfl
    have hsq : ‖w₀ - (q₀ : ℂ)‖ ^ 2 = (u * N) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hre, him,
        Complex.ofReal_re, Complex.ofReal_im]
      have hsame : (u * N) ^ 2 = u ^ 2 * (1 + G.tilt ^ 2) := by rw [mul_pow, hNsq]
      cases upper <;> simp <;> rw [hsame] <;> ring
    have hdist : dist w₀ (q₀ : ℂ) = u * N := by
      rw [dist_eq_norm]
      exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg hu0 hNpos.le) two_ne_zero).1 hsq
    have hmem : w₀ ∈ Metric.ball (q₀ : ℂ) (G.padding * |q₀|) := by
      rw [Metric.mem_ball, hdist, abs_of_pos hq0]
      exact hu
    have hpoly := hball hmem
    have hule : u ≤ u * N := by nlinarith
    have hu_small : u * G.tilt < q₀ := by
      have : u < q₀ := lt_of_le_of_lt hule (lt_of_lt_of_le hu (by nlinarith))
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : G.tilt ≤ 1) hu0]
    have hre_pos : 0 < w₀.re := by rw [hre]; linarith
    unfold additivePolygon at hpoly
    have hPc := hpoly.2.2.2
    rw [abs_of_pos hre_pos, him, hre] at hPc
    have hPc' : G.obstacle * q₀ - G.tilt * (q₀ - u * G.tilt) < -u := by
      cases upper
      · simpa using hPc
      · simpa using hPc
    rw [hNsq]
    nlinarith
  -- choose `u` so that `u N < padding q₀` but `u N² ≥ (tilt - obstacle) q₀` when `padding N > tilt`
  by_contra hcon
  push_neg at hcon
  have hbig : (G.tilt - G.obstacle) * q₀ < G.padding * q₀ * N := by nlinarith
  set u : ℝ := ((G.tilt - G.obstacle) * q₀ / N ^ 2 + G.padding * q₀ / N) / 2 with hudef
  have hu0 : 0 ≤ u := by
    have h1 : 0 ≤ (G.tilt - G.obstacle) * q₀ / N ^ 2 := by
      apply div_nonneg _ (by positivity)
      apply mul_nonneg _ hq0.le
      linarith
    have h2 : 0 ≤ G.padding * q₀ / N := div_nonneg (by positivity) hNpos.le
    rw [hudef]; linarith
  have hun : u * N = ((G.tilt - G.obstacle) * q₀ / N + G.padding * q₀) / 2 := by
    rw [hudef]; field_simp
  have hu_lt : u * N < G.padding * q₀ := by
    rw [hun]
    have : (G.tilt - G.obstacle) * q₀ / N < G.padding * q₀ := by
      rw [div_lt_iff₀ hNpos]; linarith
    linarith
  have hk := key u hu0 hu_lt
  have hun2 : u * N ^ 2 = ((G.tilt - G.obstacle) * q₀ + G.padding * q₀ * N) / 2 := by
    rw [hudef]; field_simp
  rw [hun2] at hk
  linarith

set_option maxHeartbeats 1000000 in
/-- A ball about a point `ζ` of the lateral domain, of radius `padding/2` times `‖ζ‖`, lies in the polygon when the
obstacle gap at `ζ` is at least `tilt ‖ζ‖ / 2`. Proof: the gap is affine with gradient of norm `sqrt(1 + tilt²)`. -/
private lemma inner_ball_polygon {upper : Bool} (G : AdditiveLateralGeometry) {q₀ R₀ : ℝ} {ζ : ℂ}
    (hfac : 8 < G.factor) (hslope : 2 < G.slope) (ht : 0 < G.tilt) (htl : G.tilt < 1 / 8)
    (hpad : 0 < G.padding)
    (hpadN : G.padding * Real.sqrt (1 + G.tilt ^ 2) ≤ G.tilt) (hR0 : 0 < R₀)
    (hζR : ‖ζ‖ ≤ R₀) (hζre : 0 < ζ.re)
    (hgap : G.tilt * ‖ζ‖ / 2 ≤ (if upper then ζ.im else -ζ.im) + G.tilt * ζ.re - G.obstacle * q₀) :
    Metric.ball ζ (G.padding / 2 * ‖ζ‖) ⊆ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper := by
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  set δ : ℂ := w - ζ with hδ
  have hwδ : w = ζ + δ := by rw [hδ]; ring
  set N := Real.sqrt (1 + G.tilt ^ 2) with hNdef
  have hNpos : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hNsq : N ^ 2 = 1 + G.tilt ^ 2 := Real.sq_sqrt (by positivity)
  have hN1 : 1 ≤ N := by nlinarith
  have hpad1 : G.padding ≤ 1 := by nlinarith
  have hζn0 : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  have hζre_le : ζ.re ≤ ‖ζ‖ := Complex.re_le_norm ζ
  have hδre : |δ.re| ≤ ‖δ‖ := Complex.abs_re_le_norm δ
  have hδim : |δ.im| ≤ ‖δ‖ := Complex.abs_im_le_norm δ
  have hsqδ : ‖δ‖ ^ 2 = δ.re ^ 2 + δ.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hη2 : (if upper then δ.im else -δ.im) ^ 2 = δ.im ^ 2 := by cases upper <;> simp
  have hCS : |G.tilt * δ.re + (if upper then δ.im else -δ.im)| ≤ N * ‖δ‖ := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    have h1 : (N * ‖δ‖) ^ 2 = (1 + G.tilt ^ 2) * (δ.re ^ 2 + δ.im ^ 2) := by
      rw [mul_pow, hNsq, hsqδ]
    rw [h1]
    nlinarith [sq_nonneg (δ.re - G.tilt * (if upper then δ.im else -δ.im))]
  -- the gap at `w` is the gap at `ζ` plus the linear increment
  have hgapw : (if upper then w.im else -w.im) + G.tilt * w.re - G.obstacle * q₀ =
      ((if upper then ζ.im else -ζ.im) + G.tilt * ζ.re - G.obstacle * q₀) +
        (G.tilt * δ.re + (if upper then δ.im else -δ.im)) := by
    rw [hwδ]
    simp only [Complex.add_re, Complex.add_im]
    cases upper <;> simp <;> ring
  have hδlt : N * ‖δ‖ < N * (G.padding / 2 * ‖ζ‖) := mul_lt_mul_of_pos_left hw hNpos
  have hpadN2 : N * (G.padding / 2 * ‖ζ‖) ≤ G.tilt / 2 * ‖ζ‖ := by
    have : N * G.padding ≤ G.tilt := by linarith [mul_comm N G.padding]
    nlinarith
  have hgap_pos : 0 < (if upper then w.im else -w.im) + G.tilt * w.re - G.obstacle * q₀ := by
    rw [hgapw]
    have := abs_le.1 hCS
    linarith [this.1]
  have hwre_abs : |w.re| ≤ 2 * R₀ := by
    have hwre : w.re = ζ.re + δ.re := by rw [hwδ]; simp
    have h0 : |w.re| ≤ ‖ζ‖ + ‖δ‖ := by
      rw [hwre]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_pos hζre]
      linarith [hδre]
    nlinarith [hδlt, hpad1, hpad]
  have hwim_abs : |w.im| ≤ 2 * R₀ := by
    have hwim : w.im = ζ.im + δ.im := by rw [hwδ]; simp
    have h0 : |w.im| ≤ ‖ζ‖ + ‖δ‖ := by
      rw [hwim]
      refine (abs_add_le _ _).trans ?_
      linarith [hδim, Complex.abs_im_le_norm ζ]
    nlinarith [hδlt, hpad1, hpad]
  have h3 : 12 * R₀ ≤ G.slope * (G.factor * R₀ - |w.re|) := by
    have h4 : 6 * R₀ ≤ G.factor * R₀ - |w.re| := by nlinarith
    nlinarith
  unfold additivePolygon
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (abs_le.1 hwre_abs).1
    nlinarith
  · have := (abs_le.1 hwre_abs).2
    nlinarith
  · linarith [hwim_abs, h3, hR0]
  · have htw : G.tilt * w.re ≤ G.tilt * |w.re| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
    linarith [hgap_pos, htw]

/-- The modulus of `exp (e log w)` for a rational exponent `e` and a nonzero `w`. -/
private lemma norm_exp_rat_mul_log {e : ℚ} {w : ℂ} (hw : w ≠ 0) :
    ‖Complex.exp (((e : ℚ) : ℂ) * Complex.log w)‖ = ‖w‖ ^ (e : ℝ) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 hw)]
  congr 1
  simp only [Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, Complex.log_re]
  ring

/-- The positive power of the profile ratio carried by a slow amplitude, for a nonnegative exponent,
is the real number `d e`. -/
private lemma innerPositivePower_cast' (S : AdditiveASpec) (j : Fin S.slow.count)
    (hj : 0 ≤ S.slow.exponent j) :
    ((innerPositivePower S j : ℕ) : ℝ) =
      (additiveASlowDenominator S : ℝ) * ((S.slow.exponent j : ℚ) : ℝ) := by
  obtain ⟨k, hk⟩ := additiveASlowDenominator_dvd S j
  have hkey : S.slow.exponent j * (additiveASlowDenominator S : ℚ) =
      ((((S.slow.exponent j).num * (k : ℤ)) : ℤ) : ℚ) := by
    rw [hk]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hnn : 0 ≤ (S.slow.exponent j).num * (k : ℤ) :=
    mul_nonneg (Rat.num_nonneg.2 hj) (by positivity)
  have hN : ((innerPositivePower S j : ℕ) : ℤ) = (S.slow.exponent j).num * (k : ℤ) := by
    unfold innerPositivePower
    rw [hkey, Rat.num_intCast, Int.toNat_of_nonneg hnn]
  have hQ : ((innerPositivePower S j : ℕ) : ℚ) =
      S.slow.exponent j * (additiveASlowDenominator S : ℚ) := by
    rw [hkey]
    exact_mod_cast hN
  have hR := congrArg (fun q : ℚ => (q : ℝ)) hQ
  push_cast at hR
  linarith

/-- The modulus of `exp (-e log w)` for a rational exponent `e` and a nonzero `w`. -/
private lemma norm_exp_neg_rat_mul_log {e : ℚ} {w : ℂ} (hw : w ≠ 0) :
    ‖Complex.exp (-((e : ℚ) : ℂ) * Complex.log w)‖ = ‖w‖ ^ (-(e : ℝ)) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (norm_pos_iff.2 hw)]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ratCast_re, Complex.ratCast_im,
    Complex.log_re]
  ring

/-- A positive slot of the inner point: `‖z ^ N exp(-e log q)‖ R^e ≤ M^e` when `‖z‖^d R ≤ M ‖q‖`, `N = d e`. -/
private lemma innerSlot_norm_le' {z q : ℂ} {N d : ℕ} {R M : ℝ} {e : ℚ} (hq : q ≠ 0) (hR : 0 < R)
    (he : 0 ≤ (e : ℝ)) (hN : (N : ℝ) = (d : ℝ) * (e : ℝ)) (hM : ‖z‖ ^ d * R ≤ M * ‖q‖) :
    ‖z ^ N * Complex.exp (-((e : ℚ) : ℂ) * Complex.log q)‖ * R ^ (e : ℝ) ≤ M ^ (e : ℝ) := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq
  have hzn : 0 ≤ ‖z‖ := norm_nonneg z
  have hX0 : 0 ≤ ‖z‖ ^ d * R / ‖q‖ := div_nonneg (by positivity) hqn.le
  have hXM : ‖z‖ ^ d * R / ‖q‖ ≤ M := (div_le_iff₀ hqn).2 hM
  have hkey : (‖z‖ ^ d * R / ‖q‖) ^ (e : ℝ) = ‖z‖ ^ N * ‖q‖ ^ (-(e : ℝ)) * R ^ (e : ℝ) := by
    rw [Real.div_rpow (by positivity) hqn.le, Real.mul_rpow (by positivity) hR.le,
      Real.rpow_neg hqn.le, ← Real.rpow_natCast ‖z‖ d, ← Real.rpow_mul hzn, ← hN,
      Real.rpow_natCast]
    ring
  rw [norm_mul, norm_pow, norm_exp_neg_rat_mul_log hq, ← hkey]
  exact Real.rpow_le_rpow hX0 hXM he

/-- Every lateral profile of the inner point at the endpoint `ζ`, with `‖ζ‖ ≥ ‖q‖ / 2`, is bounded by `M^E B`
when the amplitudes are bounded by `B`, the exponents are bounded by `E`, and `‖z‖^d ‖ζ‖ ≤ M ‖q‖`. -/
private lemma inner_profile_le {S : AdditiveASpec} (G : AdditiveLateralGeometry) (upper : Bool) (q₀ R₀ : ℝ)
    {q z ζ : ℂ} {M B : ℝ} {E : ℕ} (hq : q ≠ 0) (hζ : ζ ≠ 0) (hζq : ‖q‖ / 2 ≤ ‖ζ‖)
    (hM : 2 ≤ M) (hB : 0 ≤ B) (y : AdditiveABoundedPoint S) (hy1 : ‖y.1‖ ≤ B)
    (hyj : ∀ j, ‖y.2.1 j‖ ≤ B) (hexp : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ))
    (hcap : ‖z‖ ^ additiveASlowDenominator S * ‖ζ‖ ≤ M * ‖q‖)
    (hLζ : G.logarithm upper q₀ R₀ ζ = Complex.log ζ) (hLh : G.logarithm upper q₀ R₀ (q / 2) = Complex.log (q / 2))
    (k : Fin (S.slow.count + 1)) :
    ‖lateralSlowProfiles G S.slow upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y) k‖ ≤ 2 * M ^ E * B := by
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq
  have hq2 : q / 2 ≠ 0 := div_ne_zero hq two_ne_zero
  have hq2n : ‖q / 2‖ = ‖q‖ / 2 := by rw [norm_div]; norm_num
  have hBM : 0 ≤ M ^ E * B := mul_nonneg (pow_nonneg (by linarith) _) hB
  have hM1 : 1 ≤ M := by linarith
  refine Fin.lastCases ?_ (fun j => ?_) k
  · -- the clock correction slot has weight `-1`
    have hw : additiveSlowWeight S.slow (Fin.last S.slow.count) = -1 := by
      rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) from rfl]
      simp [additiveSlowWeight, Fin.append_right]
    have hA : innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
      rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) from rfl]
      simp [innerAmplitudes]
    have hneg : ¬ (0 : ℚ) < -1 := by norm_num
    unfold lateralSlowProfiles
    dsimp only
    rw [hw, if_neg hneg, hA, hLζ, hLh, norm_mul]
    have hexp1 : ‖Complex.exp (((-1 : ℚ) : ℂ) * (Complex.log ζ - Complex.log (q / 2)))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (((-1 : ℚ) : ℂ) * (Complex.log ζ - Complex.log (q / 2))).re =
          -(Real.log ‖ζ‖ - Real.log (‖q‖ / 2)) := by
        simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ratCast_re, Complex.ratCast_im,
          Complex.log_re, hq2n, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
        ring
      rw [hre]
      have : Real.log (‖q‖ / 2) ≤ Real.log ‖ζ‖ := Real.log_le_log (by positivity) hζq
      linarith
    have hy2 : ‖(2 : ℂ) * y.1‖ ≤ 2 * B := by
      rw [norm_mul]
      have : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [this]
      nlinarith [hy1]
    have hMB : 2 * B ≤ 2 * M ^ E * B := by
      have : 1 ≤ M ^ E := one_le_pow₀ hM1
      nlinarith
    calc ‖(2 : ℂ) * y.1‖ * ‖Complex.exp (((-1 : ℚ) : ℂ) * (Complex.log ζ - Complex.log (q / 2)))‖
        ≤ 2 * B * 1 := mul_le_mul hy2 hexp1 (norm_nonneg _) (by positivity)
      _ ≤ 2 * M ^ E * B := by linarith
  · -- the slow slots
    have hw : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
      unfold additiveSlowWeight
      exact Fin.append_left _ _ j
    have hEj := hexp j
    have hyjB := hyj j
    unfold lateralSlowProfiles
    dsimp only
    simp only [Fin.castSucc, hw, innerAmplitudes, Fin.append_left]
    have hM1E : 1 ≤ M ^ E := one_le_pow₀ hM1
    have hMreal : ∀ x : ℝ, 0 ≤ x → x ≤ (E : ℝ) → M ^ x ≤ M ^ E := by
      intro x hx0 hxE
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hM1 hxE
    rcases lt_trichotomy (S.slow.exponent j) 0 with h | h | h
    · -- negative exponent: amplitude `y 2^{-e}`, profile factor of modulus at most one
      have hnp : ¬ (0 : ℚ) < S.slow.exponent j := not_lt.2 h.le
      simp only [h, hnp, if_true, if_false, ite_true, ite_false]
      rw [hLζ, hLh, norm_mul, norm_mul]
      have hA2 : ‖Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)‖ =
          (2 : ℝ) ^ (-(S.slow.exponent j : ℝ)) := by
        rw [norm_exp_neg_rat_mul_log (by norm_num : (2 : ℂ) ≠ 0)]
        norm_num
      have hP : ‖Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log ζ - Complex.log (q / 2)))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ratCast_re, Complex.ratCast_im,
          Complex.log_re, hq2n]
        have hlog : Real.log (‖q‖ / 2) ≤ Real.log ‖ζ‖ := Real.log_le_log (by positivity) hζq
        have he : ((S.slow.exponent j : ℚ) : ℝ) < 0 := by exact_mod_cast h
        nlinarith [mul_nonneg (neg_nonneg.2 he.le) (sub_nonneg.2 hlog)]
      have hneg_e : 0 ≤ -(S.slow.exponent j : ℝ) := by
        have : (S.slow.exponent j : ℝ) < 0 := by exact_mod_cast h
        linarith
      have hneg_E : -(S.slow.exponent j : ℝ) ≤ (E : ℝ) := by
        have := hEj
        have h1 : -((S.slow.exponent j : ℚ) : ℝ) ≤ |((S.slow.exponent j : ℚ) : ℝ)| := neg_le_abs _
        push_cast at h1 ⊢
        linarith
      have h2le : (2 : ℝ) ^ (-(S.slow.exponent j : ℝ)) ≤ M ^ E := by
        calc (2 : ℝ) ^ (-(S.slow.exponent j : ℝ)) ≤ M ^ (-(S.slow.exponent j : ℝ)) :=
              Real.rpow_le_rpow (by norm_num) hM hneg_e
          _ ≤ M ^ E := hMreal _ hneg_e hneg_E
      rw [hA2]
      have h2nn : 0 ≤ (2 : ℝ) ^ (-(S.slow.exponent j : ℝ)) := by positivity
      calc ‖y.2.1 j‖ * (2 : ℝ) ^ (-(S.slow.exponent j : ℝ)) *
          ‖Complex.exp (((S.slow.exponent j : ℚ) : ℂ) * (Complex.log ζ - Complex.log (q / 2)))‖
          ≤ B * M ^ E * 1 := by
            apply mul_le_mul _ hP (norm_nonneg _) (by positivity)
            exact mul_le_mul (hyjB) h2le h2nn hB
        _ ≤ 2 * M ^ E * B := by nlinarith
    · -- zero exponent: amplitude and profile are `y`
      have hN0 : innerPositivePower S j = 0 := by
        unfold innerPositivePower; rw [h]; simp
      simp only [h, lt_irrefl, if_false, ite_false, hN0, pow_zero, neg_zero, zero_mul, Complex.exp_zero,
        mul_one, Nat.cast_zero, Rat.cast_zero, Complex.ofReal_zero, sub_self, lt_self_iff_false]
      have hBle : B ≤ 2 * M ^ E * B := by nlinarith [hM1E, hB]
      linarith [hyjB]
    · -- positive exponent: the cap bounds the profile by `M^e`
      have hnn : ¬ S.slow.exponent j < 0 := not_lt.2 h.le
      simp only [h, hnn, if_true, if_false, ite_true, ite_false]
      rw [hLζ, norm_mul, norm_mul, norm_exp_rat_mul_log hζ]
      have hN := innerPositivePower_cast' S j h.le
      have hslot := innerSlot_norm_le' (z := z) (q := q) (N := innerPositivePower S j)
        (d := additiveASlowDenominator S) (R := ‖ζ‖) (M := M) (e := S.slow.exponent j) hq
        (norm_pos_iff.2 hζ) (by exact_mod_cast h.le) hN hcap
      have hMe : M ^ (S.slow.exponent j : ℝ) ≤ M ^ E :=
        hMreal _ (by exact_mod_cast h.le) (by linarith [hEj, le_abs_self ((S.slow.exponent j : ℚ) : ℝ)])
      calc ‖y.2.1 j‖ * ‖z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)‖
            * ‖ζ‖ ^ (S.slow.exponent j : ℝ)
          = ‖y.2.1 j‖ * (‖z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)‖
            * ‖ζ‖ ^ (S.slow.exponent j : ℝ)) := by ring
        _ ≤ B * M ^ E := by
            apply mul_le_mul (hyjB) (hslot.trans hMe) (by positivity) hB
        _ ≤ 2 * M ^ E * B := by nlinarith

/-- Each scaled profile of the inner amplitudes in the radial box at the outer modulus `R₀` is bounded by `2 M^E B`. -/
private lemma inner_box_le {S : AdditiveASpec} {q z : ℂ} {M B R₀ : ℝ} {E : ℕ} (hq : q ≠ 0) (hR₀ : 0 < R₀)
    (hM : 2 ≤ M) (hB : 0 ≤ B) (y : AdditiveABoundedPoint S) (hy1 : ‖y.1‖ ≤ B)
    (hyj : ∀ j, ‖y.2.1 j‖ ≤ B) (hexp : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ))
    (hcap : ‖z‖ ^ additiveASlowDenominator S * R₀ ≤ M * ‖q‖)
    (k : Fin (S.slow.count + 1)) :
    ‖innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension k) *
      (if 0 < additiveSlowWeight S.slow k then ((Real.rpow R₀ (additiveSlowWeight S.slow k : ℝ) : ℝ) : ℂ) else 1)‖
      ≤ 2 * M ^ E * B := by
  have hM1 : 1 ≤ M := by linarith
  have hM1E : 1 ≤ M ^ E := one_le_pow₀ hM1
  have hMreal : ∀ x : ℝ, 0 ≤ x → x ≤ (E : ℝ) → M ^ x ≤ M ^ E := by
    intro x hx0 hxE
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM1 hxE
  refine Fin.lastCases ?_ (fun j => ?_) k
  · have hw : additiveSlowWeight S.slow (Fin.last S.slow.count) = -1 := by
      rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) from rfl]
      simp [additiveSlowWeight, Fin.append_right]
    have hA : innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = 2 * y.1 := by
      rw [show Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) from rfl]
      simp [innerAmplitudes]
    have hneg : ¬ (0 : ℚ) < -1 := by norm_num
    rw [hw, hA, if_neg hneg, mul_one, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have : 1 ≤ M ^ E := hM1E
    nlinarith [hy1]
  · have hw : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
      unfold additiveSlowWeight
      exact Fin.append_left _ _ j
    have hEj := hexp j
    have hyjB := hyj j
    simp only [Fin.castSucc, hw, innerAmplitudes, Fin.append_left]
    rcases lt_trichotomy (S.slow.exponent j) 0 with h | h | h
    · have hnp : ¬ (0 : ℚ) < S.slow.exponent j := not_lt.2 h.le
      simp only [h, hnp, if_true, if_false, ite_true, ite_false, mul_one]
      have hA2 : ‖Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log 2)‖ =
          (2 : ℝ) ^ (-(S.slow.exponent j : ℝ)) := by
        rw [norm_exp_neg_rat_mul_log (by norm_num : (2 : ℂ) ≠ 0)]
        norm_num
      have hneg_e : 0 ≤ -(S.slow.exponent j : ℝ) := by
        have : (S.slow.exponent j : ℝ) < 0 := by exact_mod_cast h
        linarith
      have hneg_E : -(S.slow.exponent j : ℝ) ≤ (E : ℝ) := by
        have h1 : -((S.slow.exponent j : ℚ) : ℝ) ≤ |((S.slow.exponent j : ℚ) : ℝ)| := neg_le_abs _
        push_cast at h1 ⊢
        linarith
      have h2le : (2 : ℝ) ^ (-(S.slow.exponent j : ℝ)) ≤ M ^ E := by
        calc (2 : ℝ) ^ (-(S.slow.exponent j : ℝ)) ≤ M ^ (-(S.slow.exponent j : ℝ)) :=
              Real.rpow_le_rpow (by norm_num) hM hneg_e
          _ ≤ M ^ E := hMreal _ hneg_e hneg_E
      rw [norm_mul, hA2]
      have h2nn : 0 ≤ (2 : ℝ) ^ (-(S.slow.exponent j : ℝ)) := by positivity
      have hBM : B * (2 : ℝ) ^ (-(S.slow.exponent j : ℝ)) ≤ B * M ^ E := mul_le_mul_of_nonneg_left h2le hB
      nlinarith [hyjB, hBM, mul_le_mul_of_nonneg_left h2le (norm_nonneg (y.2.1 j))]
    · have hN0 : innerPositivePower S j = 0 := by
        unfold innerPositivePower; rw [h]; simp
      simp only [h, lt_irrefl, if_false, ite_false, hN0, pow_zero, neg_zero, zero_mul, Complex.exp_zero,
        mul_one, Nat.cast_zero, Rat.cast_zero, Complex.ofReal_zero, sub_self, lt_self_iff_false]
      have hBle : B ≤ 2 * M ^ E * B := by nlinarith [hM1E, hB]
      linarith [hyjB]
    · have hnn : ¬ S.slow.exponent j < 0 := not_lt.2 h.le
      simp only [h, hnn, if_true, if_false, ite_true, ite_false]
      have hfac : ‖((Real.rpow R₀ (S.slow.exponent j : ℝ) : ℝ) : ℂ)‖ = R₀ ^ (S.slow.exponent j : ℝ) := by
        rw [Complex.norm_real]
        exact Real.norm_of_nonneg (Real.rpow_nonneg hR₀.le _)
      rw [norm_mul, norm_mul, hfac]
      have hN := innerPositivePower_cast' S j h.le
      have hslot := innerSlot_norm_le' (z := z) (q := q) (N := innerPositivePower S j)
        (d := additiveASlowDenominator S) (R := R₀) (M := M) (e := S.slow.exponent j) hq hR₀
        (by exact_mod_cast h.le) hN hcap
      have hMe : M ^ (S.slow.exponent j : ℝ) ≤ M ^ E :=
        hMreal _ (by exact_mod_cast h.le) (by linarith [hEj, le_abs_self ((S.slow.exponent j : ℚ) : ℝ)])
      calc ‖y.2.1 j‖ * ‖z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)‖
            * R₀ ^ (S.slow.exponent j : ℝ)
          = ‖y.2.1 j‖ * (‖z ^ innerPositivePower S j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log q)‖
            * R₀ ^ (S.slow.exponent j : ℝ)) := by ring
        _ ≤ B * M ^ E := by
            apply mul_le_mul hyjB (hslot.trans hMe)
              (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hR₀.le _)) hB
        _ ≤ 2 * M ^ E * B := by nlinarith

/-- The constants of the inner room: `M = (8 r)^d ≥ 256`, `E` the exponent bound, and `c' M^E ≤ 1/2000`. -/
private lemma inner_room_constants {S : AdditiveASpec} {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) :
    256 ≤ (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^ additiveASlowDenominator S ∧
    c' * ((8 * additiveAChargeRadius (additiveASlowDenominator S)) ^ additiveASlowDenominator S) ^
      additiveARoomExponentBound (additiveARoomData S) ≤ 1 / 2000 := by
  have hd1 : 1 ≤ additiveASlowDenominator S := additiveASlowDenominator_pos S
  have hr_def : additiveAChargeRadius (additiveASlowDenominator S) =
      16 * (additiveASlowDenominator S : ℝ) + 32 := rfl
  have hr32 : (32 : ℝ) ≤ additiveAChargeRadius (additiveASlowDenominator S) := by
    rw [hr_def]; have : (0 : ℝ) ≤ (additiveASlowDenominator S : ℝ) := Nat.cast_nonneg _; linarith
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
      additiveASlowDenominator S := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = additiveARoomExponentBound (additiveARoomData S) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hMdef]; exact one_le_pow₀ (by linarith)
  have hM256 : 256 ≤ M := by
    rw [hMdef]
    have h := le_self_pow₀ (show (1 : ℝ) ≤ 8 * additiveAChargeRadius (additiveASlowDenominator S) by linarith)
      (show additiveASlowDenominator S ≠ 0 by omega)
    linarith
  have hcc' : c' ≤ passageFraction (additiveARoomData S) /
      (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^ (additiveASlowDenominator S * (1 + E)) := by
    rw [hEdef]; exact hcc
  have hpF : passageFraction (additiveARoomData S) ≤ 1 / 2000 := by
    unfold passageFraction; exact min_le_left _ _
  have hQpos : 0 < (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^
      (additiveASlowDenominator S * (1 + E)) := by
    have : 0 < 8 * additiveAChargeRadius (additiveASlowDenominator S) := by linarith
    positivity
  have hcQ := (le_div_iff₀ hQpos).1 hcc'
  have hQ : (8 * additiveAChargeRadius (additiveASlowDenominator S)) ^ (additiveASlowDenominator S * (1 + E)) =
      M ^ E * M := by
    rw [hMdef, pow_mul, add_comm, pow_succ, mul_comm]
  refine ⟨by rw [← hMdef]; exact hM256, ?_⟩
  rw [← hEdef, ← hMdef]
  have hKM : c' * M ^ E ≤ c' * M ^ E * M := by
    have : 0 ≤ c' * M ^ E := by positivity
    nlinarith
  rw [hQ] at hcQ
  linarith

set_option maxHeartbeats 1000000 in
/-- The inner point at a path endpoint `ζ` is a working point of the formal rooms, and its lateral formal arguments
lie in the common formal room. -/
private lemma inner_working_room {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (upper : Bool)
    {q₀ R₀ : ℝ} {q z ζ : ℂ} (y : AdditiveABoundedPoint S) {c' m M B : ℝ} {E : ℕ}
    (hc' : 0 < c') (hm : 0 < m) (hmP : m ≤ P.profileRadius) (hM : 2 ≤ M) (hB : B = 7 / 4 * (c' * m))
    (hcK : c' * M ^ E ≤ 1 / 2000)
    (hy1 : ‖y.1‖ < B) (hyj : ∀ j, ‖y.2.1 j‖ < B)
    (hord : ‖(fun i : Fin S.ordinaryDimension => y.2.2.2 i) - complexify S.parameterCenter‖ <
      7 / 4 * (c' * P.parameterRadius))
    (hexp : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ))
    (hq : q ≠ 0) (hζ : ζ ≠ 0) (hζq : ‖q‖ / 2 ≤ ‖ζ‖) (hζR : ‖ζ‖ ≤ R₀)
    (hcapR : ‖z‖ ^ additiveASlowDenominator S * R₀ ≤ M * ‖q‖)
    (hLζ : L.geometry.logarithm upper q₀ R₀ ζ = Complex.log ζ)
    (hLh : L.geometry.logarithm upper q₀ R₀ (q / 2) = Complex.log (q / 2))
    (hqh : q / 2 ∈ L.geometry.innerRoom upper q₀ R₀)
    (hζP : ζ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₀ upper)
    (hζre : 0 < ζ.re)
    (hgap : L.geometry.tilt * ‖ζ‖ / 2 ≤
      (if upper then ζ.im else -ζ.im) + L.geometry.tilt * ζ.re - L.geometry.obstacle * q₀)
    (hR₀ : 0 < R₀)
    (hpadN : L.geometry.padding * Real.sqrt (1 + L.geometry.tilt ^ 2) ≤ L.geometry.tilt)
    (hfac : 8 < L.geometry.factor) (hslope : 2 < L.geometry.slope) (ht : 0 < L.geometry.tilt)
    (htl : L.geometry.tilt < 1 / 8) :
    additiveAWorkingPoint L A.formal.profileRadius A.formal.parameterRadius upper q₀ R₀
        (q / 2, ζ, innerAmplitudes S q z y) ∧
      lateralFormalArguments L.geometry S upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y) ∈
        formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2) := by
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hyB1 : ‖y.1‖ ≤ B := hy1.le
  have hyjB : ∀ j, ‖y.2.1 j‖ ≤ B := fun j => (hyj j).le
  have hcapζ : ‖z‖ ^ additiveASlowDenominator S * ‖ζ‖ ≤ M * ‖q‖ :=
    le_trans (mul_le_mul_of_nonneg_left hζR (by positivity)) hcapR
  -- the bound `2 M^E B ≤ m`
  have hbd : 2 * M ^ E * B ≤ m := by
    rw [hB]
    have h1 : 0 ≤ M ^ E := by positivity
    nlinarith
  have hpadPos : 0 < L.geometry.padding := L.geometry.padding_positive
  -- the profile box at the outer modulus with the formal radii
  have hbox_prof : ‖fun i : Fin (S.slow.count + 1) => innerAmplitudes S q z y (Fin.castAdd S.ordinaryDimension i) *
      (if 0 < additiveSlowWeight S.slow i then ((Real.rpow R₀ (additiveSlowWeight S.slow i : ℝ) : ℝ) : ℂ) else 1)‖ <
      A.formal.profileRadius := by
    have h := (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 2 * M ^ E * B by positivity)).2
      (fun i => inner_box_le (S := S) (q := q) (z := z) (M := M) (B := B) (R₀ := R₀) hq hR₀ hM hB0 y hyB1 hyjB
        hexp hcapR i)
    have h2 : 2 * M ^ E * B ≤ P.profileRadius := hbd.trans (hmP)
    have h3 := P.profile_inside
    linarith
  have hbox_ord : ‖(fun i : Fin S.ordinaryDimension => innerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < A.formal.parameterRadius := by
    have e : (fun i : Fin S.ordinaryDimension => innerAmplitudes S q z y (Fin.natAdd (S.slow.count + 1) i)) =
        fun i : Fin S.ordinaryDimension => y.2.2.2 i := by
      funext i; simp [innerAmplitudes, Fin.append_right]
    rw [e]
    have h3 := P.parameter_inside
    have hME1 : 1 ≤ M ^ E := one_le_pow₀ (by linarith)
    have hcsmall : c' ≤ 1 / 2000 := by nlinarith
    have h4 : 7 / 4 * (c' * P.parameterRadius) ≤ P.parameterRadius := by
      nlinarith [P.parameterRadius_positive]
    refine lt_of_lt_of_le hord ?_
    linarith [P.parameterRadius_positive]
  have hdom : (q / 2, ζ, innerAmplitudes S q z y) ∈
      additiveAParameterDomain L.geometry S A.formal.profileRadius A.formal.parameterRadius upper q₀ R₀ :=
    ⟨hqh, Or.inl (Or.inl hζP), ⟨hbox_prof, hbox_ord⟩⟩
  have hball := inner_ball_polygon L.geometry hfac hslope ht htl hpadPos hpadN hR₀ hζR hζre hgap
  refine ⟨⟨hdom, hζP, hball⟩, ?_⟩
  have hprof : ‖fun i : Fin (S.slow.count + 1) =>
      lateralFormalArguments L.geometry S upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y)
        (Fin.castAdd S.ordinaryDimension i)‖ ≤ 2 * M ^ E * B := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)
    have hl : lateralFormalArguments L.geometry S upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y)
        (Fin.castAdd S.ordinaryDimension i) =
        lateralSlowProfiles L.geometry S.slow upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y) i := by
      unfold lateralFormalArguments
      exact Fin.append_left _ _ i
    rw [hl]
    exact inner_profile_le L.geometry upper q₀ R₀ (M := M) (B := B) (E := E) hq hζ hζq hM hB0 y hyB1 hyjB hexp
      hcapζ hLζ hLh i
  have hordF : ‖(fun i : Fin S.ordinaryDimension =>
      lateralFormalArguments L.geometry S upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y)
        (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ < 4 * (P.parameterRadius / 2) := by
    have e : (fun i : Fin S.ordinaryDimension =>
        lateralFormalArguments L.geometry S upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y)
          (Fin.natAdd (S.slow.count + 1) i)) = fun i : Fin S.ordinaryDimension => y.2.2.2 i := by
      funext i
      unfold lateralFormalArguments
      rw [Fin.append_right]
      simp [innerAmplitudes, Fin.append_right]
    rw [e]
    refine lt_of_lt_of_le hord ?_
    have h5 : (0 : ℝ) < P.parameterRadius := P.parameterRadius_positive
    have hcsmall : c' ≤ 1 / 2000 := by
      have hME1 : 1 ≤ M ^ E := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith
  refine ⟨?_, hordF⟩
  show ‖_‖ < 4 * (P.profileRadius / 2)
  have h6 : (0 : ℝ) < P.profileRadius := P.profileRadius_positive
  have hm' : m ≤ P.profileRadius := hmP
  have h7 : 2 * M ^ E * B ≤ m := hbd
  linarith

/-- Along the inner path, `F(w) = σ̃(w) - P^J(w)` has derivative `(b - b^{<J}) / w` at a point `ζ`, where `b` and
`b^{<J}` are the state slope and its truncation at the inner point. -/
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

/-- Division by the clock turns a bound `Mc ‖ζ‖^{-J}` into `Mc ‖ζ‖^{-(J+1)}`. -/
private lemma inner_deriv_norm_bound {x ζ : ℂ} {Mc : ℝ} {J : ℕ} (hζ : ζ ≠ 0)
    (hx : ‖x‖ ≤ Mc * (‖ζ‖ ^ J)⁻¹) : ‖x / ζ‖ ≤ Mc * (‖ζ‖ ^ (J + 1))⁻¹ := by
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
  rw [norm_div, pow_succ, ← div_eq_mul_inv]
  calc ‖x‖ / ‖ζ‖ ≤ Mc * (‖ζ‖ ^ J)⁻¹ / ‖ζ‖ := div_le_div_of_nonneg_right hx hζn.le
    _ = Mc * (‖ζ‖ ^ J * ‖ζ‖)⁻¹ := by field_simp

/-- On the real ray, the obstacle gap is at least `tilt s / 2` when `‖q‖ / 2 ≤ s` and `q₀ < ‖q‖`. -/
private lemma inner_gap_real {upper : Bool} {tilt obs s q₀ n : ℝ} (ht : 0 < tilt) (ho : 0 < obs)
    (hob : obs < tilt / 4) (hq₀n : q₀ < n) (hs : n / 2 ≤ s) (hn : 0 ≤ n) (hs0 : 0 < s) (hq₀ : 0 < q₀) :
    tilt * s / 2 ≤ (if upper then (0 : ℝ) else -0) + tilt * s - obs * q₀ := by
  have h1 : obs * q₀ ≤ tilt / 4 * (2 * s) := by
    have a1 : obs * q₀ ≤ obs * n := mul_le_mul_of_nonneg_left hq₀n.le ho.le
    have a2 : obs * n ≤ tilt / 4 * n := mul_le_mul_of_nonneg_right hob.le hn
    have a3 : tilt / 4 * n ≤ tilt / 4 * (2 * s) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  simp only [neg_zero, add_zero]
  cases upper <;> simp <;> nlinarith

/-- The ratio cap at the outer modulus: `‖z‖^d R₀ ≤ (8 r)^d ‖q‖`. -/
private lemma inner_cap {z q : ℂ} {d : ℕ} {r R R₀ : ℝ} (hd1 : 1 ≤ d) (hr : r = 16 * (d : ℝ) + 32)
    (hR : R₀ ≤ 2 * R ∨ R₀ ≤ 4 * ‖q‖) (hzd : ‖z‖ ^ d * R < 128 * ‖q‖) (hzr : ‖z‖ < 2 * r)
    (hqpos : 0 < ‖q‖) (hR₀ : 0 ≤ R₀) :
    ‖z‖ ^ d * R₀ ≤ (8 * r) ^ d * ‖q‖ := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hr32 : (32 : ℝ) ≤ r := by rw [hr]; linarith
  have hM256 : 256 ≤ (8 * r) ^ d := by
    have h := le_self_pow₀ (show (1 : ℝ) ≤ 8 * r by linarith) (show d ≠ 0 by omega)
    linarith
  rcases hR with h | h
  · have h1 : ‖z‖ ^ d * R₀ ≤ ‖z‖ ^ d * (2 * R) := mul_le_mul_of_nonneg_left h (by positivity)
    have h2 : ‖z‖ ^ d * (2 * R) = 2 * (‖z‖ ^ d * R) := by ring
    have h3 : 256 * ‖q‖ ≤ (8 * r) ^ d * ‖q‖ := mul_le_mul_of_nonneg_right hM256 hqpos.le
    linarith
  · have h1 : ‖z‖ ^ d * R₀ ≤ ‖z‖ ^ d * (4 * ‖q‖) := mul_le_mul_of_nonneg_left h (by positivity)
    have h2 : ‖z‖ ^ d ≤ (2 * r) ^ d := pow_le_pow_left₀ (norm_nonneg z) hzr.le d
    have h3 : ‖z‖ ^ d * (4 * ‖q‖) ≤ (2 * r) ^ d * (4 * ‖q‖) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : 4 * (2 * r) ^ d ≤ (8 * r) ^ d := by
      have hfac : (8 * r) ^ d = 4 ^ d * (2 * r) ^ d := by
        rw [← mul_pow]; ring_nf
      have h4d : (4 : ℝ) ≤ 4 ^ d := by
        calc (4 : ℝ) = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hd1
      rw [hfac]
      exact mul_le_mul_of_nonneg_right h4d (by positivity)
    have h5 : (4 * (2 * r) ^ d) * ‖q‖ ≤ (8 * r) ^ d * ‖q‖ := mul_le_mul_of_nonneg_right h4 hqpos.le
    nlinarith

/-- The exponents of the slow profiles are bounded by the room exponent bound. -/
private lemma inner_exponent_abs_le (S : AdditiveASpec) (j : Fin S.slow.count) :
    |((S.slow.exponent j : ℚ) : ℝ)| ≤ (additiveARoomExponentBound (additiveARoomData S) : ℝ) := by
  have h1 : ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊ ≤ additiveARoomExponentBound (additiveARoomData S) :=
    Finset.single_le_sum (f := fun j : Fin S.slow.count => ⌈|((S.slow.exponent j : ℚ) : ℝ)|⌉₊)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact (Nat.le_ceil _).trans (by exact_mod_cast h1)

/-- The inner modulus and the outer modulus of the anchor `R` are admissible. -/
private lemma inner_modulus_admissible {S : AdditiveASpec} (L : AdditiveALateralLinearization S) {q : ℂ}
    {R θ₀ : ℝ} (hθ : L.geometry.threshold + 2 ≤ θ₀) (hθq : θ₀ < q.re) (hn : ‖q‖ < 2 * R) (hR : 0 < R) :
    InnerAdmissible L q (innerModulus L q R) (innerOuterModulus L R) ∧
      (innerOuterModulus L R ≤ 2 * R ∨ innerOuterModulus L R ≤ 4 * ‖q‖) ∧
      ‖q‖ < innerOuterModulus L R ∧ R < innerOuterModulus L R := by
  have hreN : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hθn : L.geometry.threshold + 2 ≤ ‖q‖ := by linarith
  unfold innerModulus innerOuterModulus InnerAdmissible
  set θ := L.geometry.threshold with hθdef
  have hθ1 : 1 < θ := L.geometry.threshold_large
  have hR2 : 2 * R ≤ max (2 * R) (4 * θ + 8) := le_max_left _ _
  have hR8 : 4 * θ + 8 ≤ max (2 * R) (4 * θ + 8) := le_max_right _ _
  set R₀ := max (2 * R) (4 * θ + 8) with hR₀def
  have hmlt : max θ (‖q‖ / 4) < min ‖q‖ (R₀ / 4) := by
    apply lt_min
    · apply max_lt
      · linarith
      · linarith
    · apply max_lt
      · linarith
      · linarith
  have hm1 : θ ≤ max θ (‖q‖ / 4) := le_max_left _ _
  have hm2 : ‖q‖ / 4 ≤ max θ (‖q‖ / 4) := le_max_right _ _
  have hM1 : min ‖q‖ (R₀ / 4) ≤ ‖q‖ := min_le_left _ _
  have hM2 : min ‖q‖ (R₀ / 4) ≤ R₀ / 4 := min_le_right _ _
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · rcases le_total (4 * θ + 8) (2 * R) with h | h
    · left
      rw [hR₀def, max_eq_left h]
    · right
      rw [hR₀def, max_eq_right h]
      linarith
  · linarith
  · linarith

/-- On the real ray, the lateral polygon contains the point and the gap bound holds. -/
private lemma inner_real_point {upper : Bool} (G : AdditiveLateralGeometry) {q₀ R₀ n s : ℝ}
    (hfac : 8 < G.factor) (hslope : 2 < G.slope) (ht : 0 < G.tilt) (ho : 0 < G.obstacle)
    (hob : G.obstacle < G.tilt / 4) (hq₀ : 0 < q₀) (hq₀n : q₀ < n) (hn : 0 ≤ n)
    (hs : n / 2 ≤ s) (hsR : s ≤ R₀) (hR0 : 0 < R₀) :
    ((s : ℝ) : ℂ) ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₀ upper ∧
      G.tilt * ‖((s : ℝ) : ℂ)‖ / 2 ≤
        (if upper then ((s : ℝ) : ℂ).im else -((s : ℝ) : ℂ).im) + G.tilt * ((s : ℝ) : ℂ).re - G.obstacle * q₀ := by
  have hs0 : 0 < s := by linarith
  have hnorm : ‖((s : ℝ) : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
  refine ⟨inner_poly_real (G := G) (upper := upper) hfac hslope ho hob hq₀ hq₀n hs hsR hR0, ?_⟩
  rw [hnorm]
  have := inner_gap_real (upper := upper) ht ho hob hq₀n hs hn hs0 hq₀
  simpa using this

/-- At the inner endpoint the principal-clock truncation is the inner sum `∑ q⁻¹^j innerFormalSlope`. -/
private lemma inner_Pt_at_q {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (J : ℕ) (upper : Bool)
    {q₀ R₀ : ℝ} {q z : ℂ} (hq : q ≠ 0) (y : AdditiveABoundedPoint S)
    (hL : L.geometry.logarithm upper q₀ R₀ q = Complex.log q) :
    (P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ))).truncation 0 1 J
        (lateralFormalArguments L.geometry S upper q₀ R₀ (q, q, innerUnitAmplitudes S q z y))
        (L.geometry.logarithm upper q₀ R₀ q) (L.geometry.logarithm upper q₀ R₀ q) =
      ∑ j ∈ Finset.range J, innerFormalSlope P j z y * q⁻¹ ^ j := by
  rw [lateral_args_principal L.geometry upper q₀ R₀ (innerUnitAmplitudes S q z y) hL hL,
    innerUnit_principal_eq_formal q z y, hL]
  rw [FormalSlowPrimitives.inner_truncation]
  have hdeg : slowWordDegree (A.formal.series (fun _ : Fin 1 => AdditiveASlowEntry.slope)
      (fun _ => (0 : ℚ))).degree 0 1 = 0 := by
    simp [slowWordDegree, AdditiveAFormalCoefficients.series]
  rw [hdeg]
  simp only [Rat.cast_zero, zero_mul, Complex.exp_zero, one_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [show Complex.exp (-Complex.log q) = q⁻¹ by rw [Complex.exp_neg, Complex.exp_log hq]]
  unfold innerFormalSlope
  ring

/-- At the anchor the principal-clock truncation is `slopeTruncAt`. -/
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

/-- The two path contributions sum to at most the stated bound with constant `5 K` and `J + 1` factors. -/
private lemma inner_final_arith {K n : ℝ} {J : ℕ} (hK : 0 < K) (hn : 0 < n) :
    K ^ (J + 1) * (J.factorial : ℝ) * (((n / 2) ^ (J + 1))⁻¹ * (2 * n) + ((n / 2) ^ J)⁻¹) ≤
      (5 * K) ^ (J + 1) * (J.factorial : ℝ) * (2 / n) ^ J := by
  have e1 : ((n / 2) ^ (J + 1))⁻¹ * (2 * n) + ((n / 2) ^ J)⁻¹ = 5 * 2 ^ J * (n ^ J)⁻¹ := by
    have hn0 : n ≠ 0 := hn.ne'
    rw [div_pow, div_pow, pow_succ]
    field_simp
    ring
  have e2 : (2 / n) ^ J = 2 ^ J * (n ^ J)⁻¹ := by rw [div_pow]; ring
  rw [e1, e2]
  have hfac : (0 : ℝ) ≤ K ^ (J + 1) * (J.factorial : ℝ) * (2 ^ J * (n ^ J)⁻¹) := by positivity
  have h5 : (5 : ℝ) ≤ (5 * K) ^ (J + 1) / K ^ (J + 1) := by
    rw [mul_pow, le_div_iff₀ (by positivity)]
    have : (5 : ℝ) ≤ 5 ^ (J + 1) := by
      calc (5 : ℝ) = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [pow_pos hK (J + 1)]
  have hpos : 0 ≤ K ^ (J + 1) * (J.factorial : ℝ) * (2 ^ J * (n ^ J)⁻¹) := hfac
  have key : K ^ (J + 1) * (J.factorial : ℝ) * (5 * 2 ^ J * (n ^ J)⁻¹) ≤
      (5 * K) ^ (J + 1) * (J.factorial : ℝ) * (2 ^ J * (n ^ J)⁻¹) := by
    have hk : 0 ≤ (J.factorial : ℝ) * (2 ^ J * (n ^ J)⁻¹) := by positivity
    have hK1 : 5 * K ^ (J + 1) ≤ (5 * K) ^ (J + 1) := by
      have := h5
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have := mul_le_mul_of_nonneg_right hK1 hk
    nlinarith [this]
  linarith [key]

/-- The normalized slow increment at the inner point is the truncated formal slope primitive at the inner endpoint plus the
difference of the normalization and the truncation at the anchor, up to the formal remainder `C K^{J+1} J! (2/‖q‖)^J`, uniformly in `R`.
Proof sketch (as `slowChargeIncrement_formal`, OuterSlowFormal.lean, along the inward path of `incrPath_geometry`). With
`F(ζ) := σ̃(q/2, ζ, a') - P^J_q(ζ)`, `P^J_q(ζ)` the truncation at the lateral formal arguments with clock `q/2` and logarithms
`(log_L ζ, log_L q)` (its derivative is `b^{<J}(ζ)/ζ`, `slopeTruncation_hasDerivAt` with the point `(q, ζ, innerUnitAmplitudes)`, whose
lateral formal arguments equal those at `(q/2, ζ, a')`, `lateralProfiles_congr`), `F' = (b - b^{<J})/ζ` (`slowPart_hasDerivAt`-type
derivative at the inner point; `slowIncrement_congr` to pass between the clocks), `‖b - b^{<J}‖ ≤ K^{J+1} J! ‖ζ‖^{-J}`
(`A.formal.lateral_remainder .slope 0`, `J ≤ c ‖ζ‖`). On the real piece use dyadic pieces `[2^k ‖q‖, 2^{k+1} ‖q‖]` with the mean value
inequality on each (`∑_k 2^k ‖q‖ K^{J+1} J! (2^k ‖q‖)^{-J-1} ≤ 2 K^{J+1} J! ‖q‖^{-J}`), on the segment `[‖q‖, q]` the mean value inequality
(length `≤ 2 ‖q‖`, `‖ζ‖ ≥ ‖q‖/2`). At `ζ = q`: `P^J_q(q) = ∑_{j<J} q^{-j} innerFormalSlope P j z y` (`inner_truncation`, the lateral
logarithms are principal and `L = 0`); at `ζ = R`: `P^J_q(R) = slopeTruncAt P J R q (innerUnitAmplitudes S q z y)`. Source:
`06-additive.tex:813–826,851–948`. -/
theorem incrEntry_comparison {S : AdditiveASpec}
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
    ∃ K₀ c₀ : ℝ, 0 < K₀ ∧ 0 < c₀ ∧ ∀ (ε R : ℝ) (q z : ℂ) (w : ComplexSpace a) (J : ℕ),
      InnerValid θ₀ α₀ upper d r R q z → w ∈ room → 1 ≤ J → (J : ℝ) ≤ c₀ * ‖q‖ →
        ‖incrEntry P upper ε R q z (additiveAComplexBoundedCLM C w) -
            ((∑ j ∈ Finset.range J, innerFormalSlope P j z (additiveAComplexBoundedCLM C w) * q⁻¹ ^ j) +
              (slowChargeNormalization P ε R q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w)) -
                slopeTruncAt P J R q (innerUnitAmplitudes S q z (additiveAComplexBoundedCLM C w))))‖ ≤
          K₀ ^ (J + 1) * (J.factorial : ℝ) * (2 / ‖q‖) ^ J := by
  intro d r room
  have hθ1 : 1 ≤ θ₀ := by linarith [le_max_left 1 L.geometry.threshold]
  obtain ⟨K₁, c₁, hK₁, hc₁, hrem⟩ := A.formal.lateral_remainder .slope 0
  refine ⟨5 * K₁, c₁ / 2, by positivity, by positivity, ?_⟩
  intro ε R q z w J hIV hw hJ1 hJc
  have hIV0 := hIV
  obtain ⟨hqin, hnR, hzr, hzd⟩ := hIV
  obtain ⟨hθq, hyq⟩ : θ₀ < q.re ∧ -(α₀ * q.re) < (if upper then q.im else -q.im) := hqin
  have hθL : L.geometry.threshold + 2 ≤ θ₀ := by linarith [le_max_right 1 L.geometry.threshold]
  have hreN : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hRpos : 0 < R := by linarith [L.geometry.threshold_large]
  obtain ⟨hadm, hR₀, hnR₀', hRR₀⟩ := inner_modulus_admissible L hθL hθq hnR hRpos
  set q₀ := innerModulus L q R with hq₀def
  set R₀ := innerOuterModulus L R with hR₀def
  have hthq : L.geometry.threshold < q₀ := hadm.1
  have hq4 : ‖q‖ / 4 < q₀ := hadm.2.1
  have hq₀n : q₀ < ‖q‖ := hadm.2.2.1
  have h4q : 4 * q₀ < R₀ := hadm.2.2.2
  have hq₀pos : 0 < q₀ := by linarith [L.geometry.threshold_large]
  have hR₀pos : 0 < R₀ := by linarith
  have hqpos : 0 < ‖q‖ := by linarith [L.geometry.threshold_large]
  have hq0 : q ≠ 0 := by
    intro h
    rw [h] at hθq
    simp at hθq
    linarith [L.geometry.threshold_large]
  -- the inner point and the room of the charge
  have hIP := innerPoint_mem P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper false 0 R R q₀ R₀ q z w hIV0 hw hadm hR₀
  obtain ⟨hIPdom, hqre, hq2re, hnR₀, -⟩ := hIP
  have hqh : q / 2 ∈ L.geometry.innerRoom upper q₀ R₀ := hIPdom.1
  have hIbox := hIPdom.2.2
  set y := additiveAComplexBoundedCLM C w with hy
  -- polygon facts for the clock and the logarithms
  have hfac := L.geometry.factor_large
  have hslope := L.geometry.slope_large
  have htpos := L.geometry.tilt_positive
  have htl := L.geometry.tilt_small
  have hobpos := L.geometry.obstacle_positive
  have hob := L.geometry.obstacle_small
  have hqP : q ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₀ upper :=
    inner_poly_q L.geometry hfac hslope htpos htl hα₀.le hα₀t hobpos hob hq₀pos hq₀n hnR₀ hqre hyq
  have hLq : L.geometry.logarithm upper q₀ R₀ q = Complex.log q :=
    lateral_logarithm_eq_log L.geometry upper hthq h4q hqP (Or.inl hqre)
  have hLh : L.geometry.logarithm upper q₀ R₀ (q / 2) = Complex.log (q / 2) :=
    lateral_logarithm_eq_log L.geometry upper hthq h4q hqh.1 (Or.inl hq2re)
  have hpadN : L.geometry.padding * Real.sqrt (1 + L.geometry.tilt ^ 2) ≤ L.geometry.tilt :=
    inner_padding_le L.geometry (upper := upper) hthq h4q htpos htl hobpos hob
  -- constants of the room
  obtain ⟨hM256, hcK0⟩ := inner_room_constants hc' hcc
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (8 * r) ^ d := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = additiveARoomExponentBound (additiveARoomData S) := ⟨_, rfl⟩
  have hM2 : 2 ≤ M := by
    have h256 : (256 : ℝ) ≤ (8 * r) ^ d := hM256
    rw [hMdef]; linarith
  have hcK : c' * M ^ E ≤ 1 / 2000 := by rw [hMdef, hEdef]; exact hcK0
  have hexp : ∀ j : Fin S.slow.count, |((S.slow.exponent j : ℚ) : ℝ)| ≤ (E : ℝ) := fun j => by
    rw [hEdef]; exact inner_exponent_abs_le S j
  have hcapR : ‖z‖ ^ additiveASlowDenominator S * R₀ ≤ M * ‖q‖ := by
    rw [hMdef]
    exact inner_cap (d := additiveASlowDenominator S) (r := r) (R := R) (R₀ := R₀)
      (additiveASlowDenominator_pos S) rfl hR₀ hzd hzr hqpos (by linarith)
  -- the room of the amplitudes
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt :=
    ⟨_, rfl⟩
  have hbox : y ∈ additiveABoundedBox S (7 / 4 * (c' * m)) (7 / 4 * (c' * P.parameterRadius)) := by
    rw [hmdef]; exact hw.1
  simp only [additiveABoundedBox, Set.mem_setOf_eq] at hbox
  obtain ⟨hy1, hy2, -, hy4⟩ := hbox
  have hm : 0 < m := by
    rw [hmdef]
    exact lt_min (lt_min P.profileRadius_positive A.formal.fiberRadius_positive) L.geometry.tilt_positive
  have hmP : m ≤ P.profileRadius := by
    rw [hmdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hyj : ∀ j, ‖y.2.1 j‖ < 7 / 4 * (c' * m) := fun j => (norm_le_pi_norm y.2.1 j).trans_lt hy2
  have hord : ‖(fun i : Fin S.ordinaryDimension => y.2.2.2 i) - complexify S.parameterCenter‖ <
      7 / 4 * (c' * P.parameterRadius) := hy4
  -- the derivative of the increment along the path and its bound
  set Fc : ℂ → ℂ := fun w : ℂ => slowPrimitivePart S (canonicalPrimitive L upper q₀ R₀) (2 * y.1) (q / 2)
      (q / 2, w, innerAmplitudes S q z y) -
    (P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ))).truncation 0 1 J
      (lateralFormalArguments L.geometry S upper q₀ R₀ (q, w, innerUnitAmplitudes S q z y))
      (L.geometry.logarithm upper q₀ R₀ w) (L.geometry.logarithm upper q₀ R₀ q) with hFc
  set Fd : ℂ → ℂ := fun w : ℂ => (L.entry .slope upper q₀ R₀ (q / 2, w, innerAmplitudes S q z y) -
      additiveASlowPartial L A.formal.coefficient .slope J upper q₀ R₀ (q / 2, w, innerAmplitudes S q z y)) / w
    with hFd
  have key : ∀ ζ : ℂ, ζ ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q₀ R₀ upper → 0 < ζ.re → ‖q‖ / 2 ≤ ‖ζ‖ → ‖ζ‖ ≤ R₀ →
      L.geometry.tilt * ‖ζ‖ / 2 ≤ (if upper then ζ.im else -ζ.im) + L.geometry.tilt * ζ.re -
        L.geometry.obstacle * q₀ →
      HasDerivAt Fc (Fd ζ) ζ ∧ ‖Fd ζ‖ ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * (‖ζ‖ ^ (J + 1))⁻¹ := by
    intro ζ hζP hζre hζq hζR hgap
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      simp at hζre
    have hζL : L.geometry.logarithm upper q₀ R₀ ζ = Complex.log ζ :=
      lateral_logarithm_eq_log L.geometry upper hthq h4q hζP (Or.inl hζre)
    have hwrk := inner_working_room P upper y (c' := c') (m := m) (M := M) (E := E)
      (B := 7 / 4 * (c' * m)) hc' hm hmP hM2 rfl hcK hy1 hyj hord hexp hq0 hζ0 hζq hζR hcapR hζL hLh hqh hζP
      hζre hgap hR₀pos hpadN hfac hslope htpos htl
    have hderiv := inner_F_hasDerivAt P upper hthq h4q y J hq0 hLq hLh hqh hIbox hζP hζre hwrk.2
    have hJcζ : (J : ℝ) ≤ c₁ * ‖ζ‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hζq hc₁.le]
    have hr1 := hrem upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y) [] J hthq h4q (Nat.zero_le 0) hJ1
      hJcζ hwrk.1
    simp only [complexProfileJet, radialJetWeight, List.map_nil, List.sum_nil, Rat.cast_zero, zero_sub,
      Prod.mk.eta] at hr1
    rw [Real.rpow_eq_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast] at hr1
    have hr2 : ‖L.entry .slope upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y) -
        additiveASlowPartial L A.formal.coefficient .slope J upper q₀ R₀ (q / 2, ζ, innerAmplitudes S q z y)‖ ≤
        K₁ ^ (J + 1) * (J.factorial : ℝ) * (‖ζ‖ ^ J)⁻¹ := hr1
    exact ⟨hderiv, inner_deriv_norm_bound hζ0 hr2⟩
  -- the segment from `‖q‖` to the inner clock
  have hn := hqpos
  have hsegment : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Fc (Fd ((‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)))
        ((‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)) ∧
      ‖Fd ((‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖))‖ ≤
        K₁ ^ (J + 1) * (J.factorial : ℝ) * ((‖q‖ / 2) ^ (J + 1))⁻¹ := by
    intro t ht
    obtain ⟨hmem, hgapS, hζleN, hζgeN, hζreS⟩ := inner_poly_seg L.geometry hfac hslope htpos htl hα₀.le hα₀t
      hobpos hob hq₀pos hq₀n hnR₀ hqre hyq ht
    have hgap' : L.geometry.tilt * ‖(‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)‖ / 2 ≤
        (if upper then ((‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)).im else -((‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)).im) +
          L.geometry.tilt * ((‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)).re - L.geometry.obstacle * q₀ := by
      have : L.geometry.tilt * ‖(‖q‖ : ℂ) + (t : ℂ) * (q - ‖q‖)‖ ≤ L.geometry.tilt * ‖q‖ :=
        mul_le_mul_of_nonneg_left hζleN htpos.le
      linarith [hgapS]
    obtain ⟨hd, hb⟩ := key _ hmem hζreS hζgeN (hζleN.trans (by linarith)) hgap'
    refine ⟨hd, hb.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by positivity) hζgeN _
  have hseg_bound := segment_mean_bound (F := Fc) (F' := Fd) (p := (‖q‖ : ℂ)) (q := q)
    (C := K₁ ^ (J + 1) * (J.factorial : ℝ) * ((‖q‖ / 2) ^ (J + 1))⁻¹)
    (fun t ht => (hsegment t ht).1) (fun t ht => (hsegment t ht).2)
  -- the radial ray between `‖q‖` and the anchor
  have hrad_pt : ∀ s : ℝ, ‖q‖ / 2 ≤ s → s ≤ R₀ →
      HasDerivAt (fun s : ℝ => Fc (s : ℂ)) (Fd (s : ℂ)) s ∧
        ‖Fd (s : ℂ)‖ ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * (s ^ (J + 1))⁻¹ := by
    intro s hs hsR
    have hs0 : 0 < s := by linarith
    obtain ⟨hmemR, hgapR⟩ := inner_real_point L.geometry (upper := upper) hfac hslope htpos hobpos hob hq₀pos
      hq₀n hqpos.le hs hsR hR₀pos
    have hnormS : ‖((s : ℝ) : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
    obtain ⟨hd, hb⟩ := key ((s : ℝ) : ℂ) hmemR (by simpa using hs0) (by rw [hnormS]; exact hs)
      (by rw [hnormS]; exact hsR) (by rw [hnormS] at hgapR ⊢; exact hgapR)
    refine ⟨hd.comp_ofReal, ?_⟩
    rw [hnormS] at hb
    exact hb
  have hRpt : ((R : ℝ) : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
      L.geometry.tilt q₀ R₀ upper := (inner_real_point L.geometry (upper := upper) hfac hslope htpos hobpos hob
      hq₀pos hq₀n hqpos.le (by linarith) (by linarith) hR₀pos).1
  have hLR : L.geometry.logarithm upper q₀ R₀ (R : ℂ) = Complex.log (R : ℂ) :=
    lateral_logarithm_eq_log L.geometry upper hthq h4q hRpt (Or.inl (by simpa using hRpos))
  have hMc0 : 0 ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) := by positivity
  have hbnd_rad : ‖Fc (‖q‖ : ℂ) - Fc (R : ℂ)‖ ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * ((‖q‖ / 2) ^ J)⁻¹ := by
    rcases le_total R ‖q‖ with hRn | hRn
    · have hR2 : ‖q‖ / 2 ≤ R := by linarith
      have hd_all : ∀ s ∈ Icc R ‖q‖, HasDerivAt (fun s : ℝ => Fc (s : ℂ)) (Fd (s : ℂ)) s :=
        fun s hs => (hrad_pt s (by linarith [hs.1]) (by linarith [hs.2])).1
      have hb_all : ∀ s ∈ Icc R ‖q‖, ‖Fd (s : ℂ)‖ ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * (s ^ (J + 1))⁻¹ :=
        fun s hs => (hrad_pt s (by linarith [hs.1]) (by linarith [hs.2])).2
      have hrad := radial_tail_bound (F := fun s : ℝ => Fc (s : ℂ)) (F' := fun s : ℝ => Fd (s : ℂ))
        (a := R) (b := ‖q‖) (J := J) (M := K₁ ^ (J + 1) * (J.factorial : ℝ)) hRpos hRn hJ1 hMc0 hd_all hb_all
      have hinv : (R ^ J)⁻¹ ≤ ((‖q‖ / 2) ^ J)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hR2 _)
      have hrad' : ‖Fc (‖q‖ : ℂ) - Fc (R : ℂ)‖ ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * (R ^ J)⁻¹ := by
        simpa using hrad
      calc ‖Fc (‖q‖ : ℂ) - Fc (R : ℂ)‖ ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * (R ^ J)⁻¹ := hrad'
        _ ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * ((‖q‖ / 2) ^ J)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hMc0
    · have hd_all : ∀ s ∈ Icc ‖q‖ R, HasDerivAt (fun s : ℝ => Fc (s : ℂ)) (Fd (s : ℂ)) s :=
        fun s hs => (hrad_pt s (by linarith [hs.1]) (by linarith [hs.2])).1
      have hb_all : ∀ s ∈ Icc ‖q‖ R, ‖Fd (s : ℂ)‖ ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * (s ^ (J + 1))⁻¹ :=
        fun s hs => (hrad_pt s (by linarith [hs.1]) (by linarith [hs.2])).2
      have hrad := radial_tail_bound (F := fun s : ℝ => Fc (s : ℂ)) (F' := fun s : ℝ => Fd (s : ℂ))
        (a := ‖q‖) (b := R) (J := J) (M := K₁ ^ (J + 1) * (J.factorial : ℝ)) hqpos hRn hJ1 hMc0 hd_all hb_all
      have hinv : (‖q‖ ^ J)⁻¹ ≤ ((‖q‖ / 2) ^ J)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
      have hrad' : ‖Fc (‖q‖ : ℂ) - Fc (R : ℂ)‖ ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * (‖q‖ ^ J)⁻¹ := by
        rw [norm_sub_rev]
        simpa using hrad
      calc ‖Fc (‖q‖ : ℂ) - Fc (R : ℂ)‖ ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * (‖q‖ ^ J)⁻¹ := hrad'
        _ ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * ((‖q‖ / 2) ^ J)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hMc0
  -- the bound of the difference `F(q) - F(R)`
  have hfin : ‖Fc q - Fc (R : ℂ)‖ ≤ (5 * K₁) ^ (J + 1) * (J.factorial : ℝ) * (2 / ‖q‖) ^ J := by
    have hsplitF : Fc q - Fc (R : ℂ) = (Fc q - Fc (‖q‖ : ℂ)) + (Fc (‖q‖ : ℂ) - Fc (R : ℂ)) := by ring
    rw [hsplitF]
    have h2n : ‖q - (‖q‖ : ℂ)‖ ≤ 2 * ‖q‖ := by
      calc ‖q - (‖q‖ : ℂ)‖ ≤ ‖q‖ + ‖(‖q‖ : ℂ)‖ := norm_sub_le _ _
        _ = 2 * ‖q‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q)]; ring
    have hseg2 : ‖Fc q - Fc (‖q‖ : ℂ)‖ ≤
        K₁ ^ (J + 1) * (J.factorial : ℝ) * ((‖q‖ / 2) ^ (J + 1))⁻¹ * (2 * ‖q‖) := by
      calc ‖Fc q - Fc (‖q‖ : ℂ)‖ ≤
            (K₁ ^ (J + 1) * (J.factorial : ℝ) * ((‖q‖ / 2) ^ (J + 1))⁻¹) * ‖q - (‖q‖ : ℂ)‖ := hseg_bound
        _ ≤ (K₁ ^ (J + 1) * (J.factorial : ℝ) * ((‖q‖ / 2) ^ (J + 1))⁻¹) * (2 * ‖q‖) :=
          mul_le_mul_of_nonneg_left h2n (by positivity)
    calc ‖(Fc q - Fc (‖q‖ : ℂ)) + (Fc (‖q‖ : ℂ) - Fc (R : ℂ))‖
        ≤ ‖Fc q - Fc (‖q‖ : ℂ)‖ + ‖Fc (‖q‖ : ℂ) - Fc (R : ℂ)‖ := norm_add_le _ _
      _ ≤ K₁ ^ (J + 1) * (J.factorial : ℝ) * ((‖q‖ / 2) ^ (J + 1))⁻¹ * (2 * ‖q‖) +
          K₁ ^ (J + 1) * (J.factorial : ℝ) * ((‖q‖ / 2) ^ J)⁻¹ := add_le_add hseg2 hbnd_rad
      _ = K₁ ^ (J + 1) * (J.factorial : ℝ) * (((‖q‖ / 2) ^ (J + 1))⁻¹ * (2 * ‖q‖) +
          ((‖q‖ / 2) ^ J)⁻¹) := by ring
      _ ≤ (5 * K₁) ^ (J + 1) * (J.factorial : ℝ) * (2 / ‖q‖) ^ J := inner_final_arith hK₁ hqpos
  -- the identities of the truncations at the inner endpoint and at the anchor
  have hPq := inner_Pt_at_q P J upper (q₀ := q₀) (R₀ := R₀) (z := z) hq0 y hLq
  have hPR := inner_Pt_at_R P J upper (q₀ := q₀) (R₀ := R₀) (q := q) R hRpos (innerUnitAmplitudes S q z y) hLq hLR
  have hsplit : incrEntry P upper ε R q z y -
      ((∑ j ∈ Finset.range J, innerFormalSlope P j z y * q⁻¹ ^ j) +
        (slowChargeNormalization P ε R q (innerUnitAmplitudes S q z y) -
          slopeTruncAt P J R q (innerUnitAmplitudes S q z y))) = Fc q - Fc (R : ℂ) := by
    rw [← hPq, ← hPR]
    simp only [hFc, incrEntry, incrValue, innerPoint, ← hq₀def, ← hR₀def]
    ring
  rw [hsplit]
  exact hfin

end Hilbert16.AdditiveA
