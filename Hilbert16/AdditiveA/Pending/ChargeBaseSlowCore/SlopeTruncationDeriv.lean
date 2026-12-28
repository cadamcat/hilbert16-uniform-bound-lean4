import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.RadialSlow
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowProfileEuler
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordForcing
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordPolynomials
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.PrimitiveModels
/-! # The derivative of the truncated formal slope primitive -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- A set of points whose profile and ordinary coordinates lie in open balls is open. -/
private lemma isOpen_formalSlowBall {s p : ℕ} (c : ComplexSpace p) (r r' : ℝ) :
    IsOpen {y : ComplexSpace (s + p) | ‖fun a : Fin s => y (Fin.castAdd p a)‖ < r ∧
      ‖(fun a : Fin p => y (Fin.natAdd s a)) - c‖ < r'} := by
  rw [Set.ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)

/-- A polynomial of degree at most one is its constant term plus its linear coefficient times the
argument. -/
private lemma eval_eq_coeff_add_of_natDegree_le_one (q : Polynomial ℂ) (hq : q.natDegree ≤ 1)
    (t : ℂ) : q.eval t = q.coeff 0 + q.coeff 1 * t := by
  rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
  simp [Finset.sum_range_succ]

/-- The derivative along a velocity whose profile components are the Euler weights times the
profile values divided by `z`, and whose ordinary components vanish, is `z⁻¹` times the Euler
operator. -/
private lemma fderiv_eq_euler {s p : ℕ} (r : Fin s → ℚ) (f : ComplexSpace (s + p) → ℂ)
    (x V : ComplexSpace (s + p)) (z : ℂ)
    (hV : ∀ i : Fin s, V (Fin.castAdd p i) = (r i : ℂ) * x (Fin.castAdd p i) * z⁻¹)
    (hV' : ∀ i : Fin p, V (Fin.natAdd s i) = 0) :
    fderiv ℂ f x V = z⁻¹ * slowProfileEuler r f x := by
  conv_lhs => rw [pi_eq_sum_univ' V]
  rw [map_sum, Fin.sum_univ_add, slowProfileEuler, Finset.mul_sum]
  simp only [map_smul, smul_eq_mul, hV, hV', zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- One term `exp(-ℓ)^j · P(X)(ℓ - ℓq)` of the truncation. Its derivative at `z0` is
`exp(-ℓ z0)^j · A / z0`, provided the coefficients of `P` satisfy the two equations of the
formal primitive at `X z0`. -/
private lemma slopeTerm_hasDerivAt {s p : ℕ} (r : Fin s → ℚ)
    (Q : ComplexSpace (s + p) → Polynomial ℂ) (U : Set (ComplexSpace (s + p)))
    (hU : IsOpen U) (hdeg : ∀ y ∈ U, (Q y).natDegree ≤ 1)
    (han : ∀ l : ℕ, AnalyticOnNhd ℂ (fun y => (Q y).coeff l) U)
    (X : ℂ → ComplexSpace (s + p)) (V x0 : ComplexSpace (s + p))
    (ℓ : ℂ → ℂ) (ℓq z0 A : ℂ) (j : ℕ)
    (hXd : HasDerivAt X V z0) (hXz0 : X z0 = x0) (hx0 : x0 ∈ U)
    (hℓ : HasDerivAt ℓ z0⁻¹ z0)
    (hV : ∀ f : ComplexSpace (s + p) → ℂ,
      fderiv ℂ f x0 V = z0⁻¹ * slowProfileEuler r f x0)
    (h0 : -(j : ℂ) * (Q x0).coeff 0 + slowProfileEuler r (fun y => (Q y).coeff 0) x0 +
      (Q x0).coeff 1 = A)
    (h1 : -(j : ℂ) * (Q x0).coeff 1 + slowProfileEuler r (fun y => (Q y).coeff 1) x0 = 0) :
    HasDerivAt (fun z => Complex.exp (-ℓ z) ^ j * (Q (X z)).eval (ℓ z - ℓq))
      (Complex.exp (-ℓ z0) ^ j * A / z0) z0 := by
  have hUev : ∀ᶠ z in nhds z0, X z ∈ U :=
    hXd.continuousAt.preimage_mem_nhds (by rw [hXz0]; exact hU.mem_nhds hx0)
  have hEv : (fun z => Complex.exp (-ℓ z) ^ j * (Q (X z)).eval (ℓ z - ℓq)) =ᶠ[nhds z0]
      (fun z => Complex.exp ((j : ℂ) * -ℓ z) *
        ((Q (X z)).coeff 0 + (Q (X z)).coeff 1 * (ℓ z - ℓq))) := by
    filter_upwards [hUev] with z hz
    rw [← Complex.exp_nat_mul, eval_eq_coeff_add_of_natDegree_le_one _ (hdeg _ hz)]
  have hc : ∀ l : ℕ, HasDerivAt (fun z => (Q (X z)).coeff l)
      (z0⁻¹ * slowProfileEuler r (fun y => (Q y).coeff l) x0) z0 := by
    intro l
    have hdiff : DifferentiableAt ℂ (fun y => (Q y).coeff l) x0 :=
      (han l x0 hx0).differentiableAt
    have hd : HasFDerivAt (fun y => (Q y).coeff l) (fderiv ℂ (fun y => (Q y).coeff l) x0)
        (X z0) := by
      rw [hXz0]
      exact hdiff.hasFDerivAt
    rw [← hV]
    exact hd.comp_hasDerivAt z0 hXd
  have hℓj : HasDerivAt (fun z => (j : ℂ) * -ℓ z) ((j : ℂ) * -z0⁻¹) z0 :=
    (hℓ.neg).const_mul _
  have hE := hℓj.cexp
  have hT : HasDerivAt (fun z => ℓ z - ℓq) z0⁻¹ z0 := hℓ.sub_const ℓq
  have hI := (hc 0).add ((hc 1).mul hT)
  have hG := hE.mul hI
  refine (hG.congr_of_eventuallyEq hEv).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [hXz0, ← Complex.exp_nat_mul]
  linear_combination (Complex.exp ((j : ℂ) * -ℓ z0) * z0⁻¹) * h0 +
    (Complex.exp ((j : ℂ) * -ℓ z0) * z0⁻¹ * (ℓ z0 - ℓq)) * h1

/-- The slow forcing of a single consecutive word with empty tail is the constant coefficient of the
convolution, namely `C` of the normalized coefficient of the slow series. -/
private lemma slowWordForcing_single {S : SlowProfileList} {p length : ℕ}
    (A : AdditiveSlowSeries S p length) (Bp : SlowWordPolynomials (S.count + 1) p)
    (e : Fin length) (k j : ℕ) (x : ComplexSpace (S.count + 1 + p))
    (he : ∀ m, Bp (e.val + 1) k m x = if m = 0 then 1 else 0) :
    slowWordForcing A Bp e k j x = Polynomial.C (A.coefficient e j x) := by
  unfold slowWordForcing
  rw [Finset.sum_eq_single j]
  · simp [he]
  · intro a ha hne
    have hj : j - a ≠ 0 := by
      have := Finset.mem_range.1 ha
      omega
    simp [he, hj]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self j)) h

/-- The truncated formal slope primitive at the lateral formal arguments has derivative `b^{<J}(z) / z`, the truncated
formal slope coefficient series divided by `z`.
Proof sketch: write `B = P.formal 1 _ _`, `B_j = B.polynomial 0 1 j` (log degree `≤ 1`), `X(z) = lateralFormalArguments … (x.1, z, x.2.2)`,
`ℓ(z) = log_L z - log_L x.1`. The word degree is `0` (`slowWordDegree`), so the truncation is `∑_{j<J} e^{-j log_L z} B_j(X(z)).eval ℓ(z)`.
`log_L` has derivative `z⁻¹` (`L.geometry.derivative`), so `d/dz X_i = r_i X_i / z` (`lateralSlowProfiles`) and `dℓ/dz = 1/z`; the
chain rule (`B.analytic`, `formal_profile`: `X(z)` in the room of `B`) gives `z⁻¹ e^{-j log_L z} (-j B_{j,l} + slowProfileEuler B_{j,l} +
(l+1) B_{j,l+1})` coefficientwise in `ℓ`, and `FormalSlowPrimitives.equation` (`e = 0`, `k = 1`) turns this into the forcing
`slowWordForcing` with the empty tail (`empty_word`): `A.formal.coefficient .slope j (X)` at `l = 0`, `0` otherwise
(`A.formal.series`). Source: `06-additive.tex:851–857`. -/
theorem slopeTruncation_hasDerivAt {S : AdditiveASpec} {L : AdditiveALateralLinearization S}
    {A : AdditiveASlowCoefficientLibrary L} (P : AdditiveACommonPrimitives A) (upper : Bool)
    {q₀ R₀ : ℝ} (hq₀ : L.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) (x : AdditiveLateralPoint S)
    (hx : x.2.1 ∈ L.geometry.domain upper q₀ R₀)
    (hX : lateralFormalArguments L.geometry S upper q₀ R₀ x ∈
      formalSlowRoom S (P.profileRadius / 2) (P.parameterRadius / 2)) (J : ℕ) :
    HasDerivAt (fun z => (P.formal 1 (fun _ => .slope) (fun _ => 0)).truncation 0 1 J
        (lateralFormalArguments L.geometry S upper q₀ R₀ (x.1, z, x.2.2))
        (L.geometry.logarithm upper q₀ R₀ z) (L.geometry.logarithm upper q₀ R₀ x.1))
      (additiveASlowPartial L A.formal.coefficient .slope J upper q₀ R₀ x / x.2.1) x.2.1 := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = P.formal 1 (fun _ => .slope) (fun _ => 0) := ⟨_, rfl⟩
  rw [← hBdef]
  have hBprof : 8 * P.profileRadius ≤ B.profileRadius := by
    rw [hBdef]
    exact P.formal_profile 1 _ _
  have hBpar : 8 * P.parameterRadius ≤ B.parameterRadius := by
    rw [hBdef]
    exact P.formal_parameter 1 _ _
  have hPprof := P.profileRadius_positive
  have hPpar := P.parameterRadius_positive
  obtain ⟨U, hUdef⟩ : ∃ U : Set (ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)),
      U = {y | ‖fun a : Fin (S.slow.count + 1) => y (Fin.castAdd S.ordinaryDimension a)‖ <
          B.profileRadius ∧
        ‖(fun a : Fin S.ordinaryDimension => y (Fin.natAdd (S.slow.count + 1) a)) -
          complexify S.parameterCenter‖ < B.parameterRadius} := ⟨_, rfl⟩
  have hUo : IsOpen U := by
    rw [hUdef]
    exact isOpen_formalSlowBall _ _ _
  have hdeg : ∀ j, ∀ y ∈ U, (B.polynomial 0 1 j y).natDegree ≤ 1 := by
    intro j y hy
    rw [hUdef] at hy
    obtain ⟨h1, h2⟩ := hy
    simpa using B.log_degree 0 1 j y (by norm_num) (by norm_num) h1 h2
  have han : ∀ j l, AnalyticOnNhd ℂ (fun y => (B.polynomial 0 1 j y).coeff l) U := by
    intro j l
    rw [hUdef]
    exact B.analytic 0 1 j l (by norm_num) (by norm_num)
  obtain ⟨x0, hx0def⟩ : ∃ y, y = lateralFormalArguments L.geometry S upper q₀ R₀ x := ⟨_, rfl⟩
  have hx0U : x0 ∈ U := by
    have hX' := hX
    simp only [formalSlowRoom, Set.mem_ofPred_eq] at hX'
    obtain ⟨h1, h2⟩ := hX'
    rw [hUdef, hx0def, Set.mem_ofPred_eq]
    exact ⟨lt_of_lt_of_le h1 (by linarith), lt_of_lt_of_le h2 (by linarith)⟩
  obtain ⟨V, hVdef⟩ : ∃ V : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension),
      V = Fin.append (fun i : Fin (S.slow.count + 1) => (additiveSlowWeight S.slow i : ℂ) *
          lateralSlowProfiles L.geometry S.slow upper q₀ R₀ x i * x.2.1⁻¹)
        (fun _ : Fin S.ordinaryDimension => (0 : ℂ)) := ⟨_, rfl⟩
  have hprof : ∀ i : Fin (S.slow.count + 1),
      HasDerivAt (fun z => lateralSlowProfiles L.geometry S.slow upper q₀ R₀ (x.1, z, x.2.2) i)
        ((additiveSlowWeight S.slow i : ℂ) *
          lateralSlowProfiles L.geometry S.slow upper q₀ R₀ x i * x.2.1⁻¹) x.2.1 := by
    intro i
    have hℓ := L.geometry.derivative upper q₀ R₀ x.2.1 hq₀ hR₀ hx
    by_cases hr0 : (0 : ℚ) < additiveSlowWeight S.slow i
    · have hd := ((hℓ.const_mul ((additiveSlowWeight S.slow i : ℚ) : ℂ)).cexp).const_mul
        (x.2.2 (Fin.castAdd _ i))
      simp only [lateralSlowProfiles, hr0, ↓reduceIte]
      exact hd.congr_deriv (by ring)
    · have hd := (((hℓ.sub_const (L.geometry.logarithm upper q₀ R₀ x.1)).const_mul
        ((additiveSlowWeight S.slow i : ℚ) : ℂ)).cexp).const_mul (x.2.2 (Fin.castAdd _ i))
      simp only [lateralSlowProfiles, hr0, ↓reduceIte]
      exact hd.congr_deriv (by ring)
  have hXd : HasDerivAt (fun z => lateralFormalArguments L.geometry S upper q₀ R₀ (x.1, z, x.2.2))
      V x.2.1 := by
    rw [hasDerivAt_pi]
    intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [lateralFormalArguments, Fin.append_left, hVdef]
      exact hprof i
    | right i =>
      simp only [lateralFormalArguments, Fin.append_right, hVdef]
      exact hasDerivAt_const _ _
  have hVeuler : ∀ f : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension) → ℂ,
      fderiv ℂ f x0 V = x.2.1⁻¹ * slowProfileEuler (additiveSlowWeight S.slow) f x0 := by
    intro f
    refine fderiv_eq_euler (additiveSlowWeight S.slow) f x0 V x.2.1 (fun i => ?_) (fun i => ?_)
    · simp [hVdef, hx0def, lateralFormalArguments, Fin.append_left]
    · simp [hVdef, Fin.append_right]
  have hXz0 : (fun z => lateralFormalArguments L.geometry S upper q₀ R₀ (x.1, z, x.2.2)) x.2.1
      = x0 := by
    rw [hx0def]
  have hterm : ∀ j : ℕ, HasDerivAt
      (fun z => Complex.exp (-(L.geometry.logarithm upper q₀ R₀ z)) ^ j *
        (B.polynomial 0 1 j (lateralFormalArguments L.geometry S upper q₀ R₀ (x.1, z, x.2.2))).eval
          (L.geometry.logarithm upper q₀ R₀ z - L.geometry.logarithm upper q₀ R₀ x.1))
      (Complex.exp (-(L.geometry.logarithm upper q₀ R₀ x.2.1)) ^ j *
        A.formal.coefficient AdditiveASlowEntry.slope j x0 / x.2.1) x.2.1 := by
    intro j
    have hx0U' := hx0U
    rw [hUdef] at hx0U'
    obtain ⟨hp, hq⟩ := hx0U'
    have hE0 := B.equation (0 : Fin 1) 1 j 0 x0 (by simp) le_rfl hp hq
    have hE1 := B.equation (0 : Fin 1) 1 j 1 x0 (by simp) le_rfl hp hq
    rw [slowWordForcing_single (A.formal.series (fun _ : Fin 1 => AdditiveASlowEntry.slope)
      (fun _ : Fin 1 => (0 : ℚ))) B.polynomial 0 1 j x0 (fun m => B.empty_word 1 m x0 le_rfl)]
      at hE0 hE1
    have hwd : slowWordDegree (A.formal.series (fun _ : Fin 1 => AdditiveASlowEntry.slope)
        (fun _ : Fin 1 => (0 : ℚ))).degree (0 : Fin 1).val 1 = 0 := by
      simp [slowWordDegree, AdditiveAFormalCoefficients.series]
    rw [hwd] at hE0 hE1
    have hc2 : (B.polynomial 0 1 j x0).coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hdeg j x0 hx0U; omega)
    have h0 : -(j : ℂ) * (B.polynomial 0 1 j x0).coeff 0 +
        slowProfileEuler (additiveSlowWeight S.slow) (fun y => (B.polynomial 0 1 j y).coeff 0) x0 +
        (B.polynomial 0 1 j x0).coeff 1 = A.formal.coefficient AdditiveASlowEntry.slope j x0 := by
      simp [Polynomial.coeff_C, AdditiveAFormalCoefficients.series] at hE0
      linear_combination hE0
    have h1 : -(j : ℂ) * (B.polynomial 0 1 j x0).coeff 1 +
        slowProfileEuler (additiveSlowWeight S.slow) (fun y => (B.polynomial 0 1 j y).coeff 1) x0
        = 0 := by
      simp [AdditiveAFormalCoefficients.series] at hE1
      rw [hc2] at hE1
      linear_combination hE1
    exact slopeTerm_hasDerivAt (additiveSlowWeight S.slow) (fun y => B.polynomial 0 1 j y) U hUo
      (hdeg j) (han j) (fun z => lateralFormalArguments L.geometry S upper q₀ R₀ (x.1, z, x.2.2))
      V x0 (L.geometry.logarithm upper q₀ R₀) (L.geometry.logarithm upper q₀ R₀ x.1) x.2.1
      (A.formal.coefficient AdditiveASlowEntry.slope j x0) j hXd hXz0 hx0U
      (L.geometry.derivative upper q₀ R₀ x.2.1 hq₀ hR₀ hx) hVeuler h0 h1
  have hsum := HasDerivAt.fun_sum (u := Finset.range J) (fun j _ => hterm j)
  convert hsum using 1
  · funext z
    simp [FormalSlowPrimitives.truncation, slowWordDegree, AdditiveAFormalCoefficients.series]
  · rw [hx0def]
    simp only [additiveASlowPartial, Finset.sum_div]

end Hilbert16.AdditiveA
