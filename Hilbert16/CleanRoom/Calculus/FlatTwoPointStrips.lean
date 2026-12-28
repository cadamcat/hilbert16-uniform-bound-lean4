import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.CorrectedStrips
import Hilbert16.CleanRoom.Calculus.TwoPointStrips
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Strip tests through a second point, flat at the column

The correction through a second point of a vertical line is multiplied by a power `N` of `z - u`. It still vanishes at the
first point and its mirror image, takes any given value at a second point of the same line off the real axis, and decays
like a Gaussian; its real jets at the column `u` vanish below the order `N`, so the corrected tests keep the real jets of
the tests there. The price is a factor of the second height to the power `N` in the coefficients, paid by a defect of
higher order. The corrections are real-linear in the defects, so the corrected tests keep every real affine equation
which the tests and the targets satisfy.
Source: `03-separation.tex:78–91`; `04-calculus.tex:46–57,695–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

/-- The correction about the vertical line through `u` with a zero of order `N` at `u`, zero at `u ± i h`. -/
def flatCorrection (N : ℕ) (u h α β : ℝ) (z : ℂ) : ℂ := (z - u) ^ N * secondCorrection u h α β z

theorem differentiable_flatCorrection (N : ℕ) (u h α β : ℝ) : Differentiable ℂ (flatCorrection N u h α β) := by
  have := differentiable_secondCorrection u h α β
  unfold flatCorrection
  fun_prop

theorem flatCorrection_star (N : ℕ) (u h α β : ℝ) (z : ℂ) :
    flatCorrection N u h α β (star z) = star (flatCorrection N u h α β z) := by
  simp only [flatCorrection, secondCorrection, Complex.star_def, map_mul, map_add, map_sub, map_pow, map_neg,
    Complex.conj_ofReal, ← Complex.exp_conj]

/-- The flat correction vanishes at the first point. -/
theorem flatCorrection_first (N : ℕ) (u h α β : ℝ) : flatCorrection N u h α β (u + Complex.I * h) = 0 := by
  unfold flatCorrection
  rw [secondCorrection_first, mul_zero]

/-- The flat correction at a second point of the vertical line. -/
theorem flatCorrection_second (N : ℕ) (u h h' α β : ℝ) :
    flatCorrection N u h α β (u + Complex.I * h') = (Complex.I * h') ^ N * secondCorrection u h α β (u + Complex.I * h') := by
  unfold flatCorrection
  rw [show (u : ℂ) + Complex.I * h' - u = Complex.I * h' by ring]

/-- The first coefficient which gives a value at the second point. -/
def flatAlpha (N : ℕ) (h h' : ℝ) (D : ℂ) : ℝ := secondAlpha h h' (D / (Complex.I * h') ^ N)

/-- The second coefficient which gives a value at the second point. -/
def flatBeta (N : ℕ) (h h' : ℝ) (D : ℂ) : ℝ := secondBeta h h' (D / (Complex.I * h') ^ N)

/-- The coefficients give the value at the second point. -/
theorem flatCorrection_solve (N : ℕ) (u : ℝ) {h h' : ℝ} (heights : h ^ 2 ≠ h' ^ 2) (h'0 : h' ≠ 0) (D : ℂ) :
    flatCorrection N u h (flatAlpha N h h' D) (flatBeta N h h' D) (u + Complex.I * h') = D := by
  rw [flatCorrection_second]
  unfold flatAlpha flatBeta
  rw [secondCorrection_solve u heights h'0]
  have q : (Complex.I * (h' : ℂ)) ^ N ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h'0))
  exact mul_div_cancel₀ D q

/-- With equal heights the coefficients vanish. -/
theorem flatAlpha_same (N : ℕ) (h : ℝ) (D : ℂ) : flatAlpha N h h D = 0 := by
  simp [flatAlpha, secondAlpha, secondFactor]

theorem flatBeta_same (N : ℕ) (h : ℝ) (D : ℂ) : flatBeta N h h D = 0 := by
  simp [flatBeta, secondBeta, secondFactor]

/-- A defect of order the second height to the power `p + N + 3` gives coefficients of order its power `p`. -/
theorem flatCoefficients_le_pow {N p : ℕ} {h h' sep K : ℝ} (sep0 : 0 < sep) (h'1 : |h'| ≤ 1) (h'0 : h' ≠ 0)
    (apart : sep * h' ^ 2 ≤ |h ^ 2 - h' ^ 2|) {D : ℂ} (defect : ‖D‖ ≤ K * |h'| ^ (p + N + 3)) :
    |flatAlpha N h h' D| + |flatBeta N h h' D| ≤ 2 * K / sep * |h'| ^ p := by
  have a0 : 0 < |h'| := abs_pos.mpr h'0
  refine secondCoefficients_le_pow sep0 h'1 h'0 apart ?_
  rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (pow_pos a0 N)]
  calc ‖D‖ ≤ K * |h'| ^ (p + N + 3) := defect
    _ = K * |h'| ^ (p + 3) * |h'| ^ N := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega

/-- A defect of order the second height to the power `p + N + s + 1`, with the heights apart relative to the power `s`,
gives coefficients of order its power `p`. -/
theorem flatCoefficients_le_powOf {N s p : ℕ} {h h' sep K : ℝ} (sep0 : 0 < sep) (h'1 : |h'| ≤ 1) (h'0 : h' ≠ 0)
    (apart : sep * |h'| ^ s ≤ |h ^ 2 - h' ^ 2|) {D : ℂ} (defect : ‖D‖ ≤ K * |h'| ^ (p + N + s + 1)) :
    |flatAlpha N h h' D| + |flatBeta N h h' D| ≤ 2 * K / sep * |h'| ^ p := by
  have a0 : 0 < |h'| := abs_pos.mpr h'0
  refine secondCoefficients_le_powOf sep0 h'1 h'0 apart ?_
  rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    div_le_iff₀ (pow_pos a0 N)]
  calc ‖D‖ ≤ K * |h'| ^ (p + N + s + 1) := defect
    _ = K * |h'| ^ (p + s + 1) * |h'| ^ N := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega

/-! ### Decay -/

/-- The constant of the Gaussian decay of the flat corrections. -/
def flatConstant (N : ℕ) : ℝ := 2 * (N + 3).factorial * Real.exp (13 / 2)

theorem flatConstant_nonneg (N : ℕ) : 0 ≤ flatConstant N := by
  unfold flatConstant
  positivity

/-- Gaussian decay of the flat correction on the strip of width two, for heights at most one. -/
theorem norm_flatCorrection_le (N : ℕ) (u : ℝ) {h : ℝ} (h1 : |h| ≤ 1) (α β : ℝ) {z : ℂ} (hz : |z.im| ≤ 2) :
    ‖flatCorrection N u h α β z‖ ≤ flatConstant N * (|α| + |β|) * Real.exp (-(z.re - u) ^ 2 / 2) := by
  set x := z.re - u with hx
  set s := |x| + 2 with hs
  have s2 : 2 ≤ s := by have := abs_nonneg x; linarith
  have zu_re : (z - u).re = x := by simp [hx]
  have zu_im : (z - u).im = z.im := by simp
  have normzu : ‖z - (u : ℂ)‖ ≤ s := by
    calc ‖z - (u : ℂ)‖ ≤ |(z - u).re| + |(z - u).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ s := by rw [zu_re, zu_im]; linarith
  have hsq : h ^ 2 ≤ 1 := by
    have := sq_abs h
    nlinarith [abs_nonneg h]
  have first : ‖(z - u) ^ 2 + (h : ℂ) ^ 2‖ ≤ 2 * s ^ 2 := by
    calc ‖(z - u) ^ 2 + (h : ℂ) ^ 2‖ ≤ ‖(z - (u : ℂ)) ^ 2‖ + ‖(h : ℂ) ^ 2‖ := norm_add_le _ _
      _ = ‖z - (u : ℂ)‖ ^ 2 + h ^ 2 := by
          rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ 2 * s ^ 2 := by nlinarith [norm_nonneg (z - (u : ℂ))]
  have second : ‖(α : ℂ) + (β : ℂ) * (z - u)‖ ≤ (|α| + |β|) * s := by
    calc ‖(α : ℂ) + (β : ℂ) * (z - u)‖ ≤ ‖(α : ℂ)‖ + ‖(β : ℂ)‖ * ‖z - (u : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ = |α| + |β| * ‖z - (u : ℂ)‖ := by
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |α| * s + |β| * s := by
          have : |α| ≤ |α| * s := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
          nlinarith [abs_nonneg β, norm_nonneg (z - (u : ℂ))]
      _ = (|α| + |β|) * s := by ring
  have third : ‖Complex.exp (-(z - u) ^ 2)‖ ≤ Real.exp 4 * Real.exp (-x ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : (-(z - (u : ℂ)) ^ 2).re = z.im ^ 2 - x ^ 2 := by
      rw [Complex.neg_re, sq, Complex.mul_re, zu_re, zu_im]
      ring
    rw [this]
    have : z.im ^ 2 ≤ 4 := by
      have := sq_abs z.im
      nlinarith [abs_nonneg z.im]
    linarith
  have power : ‖(z - (u : ℂ)) ^ N‖ ≤ s ^ N := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) normzu N
  have grow : s ^ (N + 3) ≤ (N + 3).factorial * Real.exp (x ^ 2 / 2 + 5 / 2) := by
    have e := Real.pow_div_factorial_le_exp s (by linarith) (N + 3)
    have f0 : (0 : ℝ) < (N + 3).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [div_le_iff₀ f0] at e
    have : Real.exp s ≤ Real.exp (x ^ 2 / 2 + 5 / 2) := Real.exp_le_exp.mpr (by
      have := sq_abs x
      nlinarith [abs_nonneg x, sq_nonneg (|x| - 1)])
    nlinarith [Real.exp_pos s]
  have ab0 : 0 ≤ |α| + |β| := by positivity
  have exps : Real.exp 4 * Real.exp (x ^ 2 / 2 + 5 / 2) * Real.exp (-x ^ 2) =
      Real.exp (13 / 2) * Real.exp (-x ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc ‖flatCorrection N u h α β z‖
      = ‖(z - (u : ℂ)) ^ N‖ * (‖(z - u) ^ 2 + (h : ℂ) ^ 2‖ * ‖(α : ℂ) + (β : ℂ) * (z - u)‖ *
          ‖Complex.exp (-(z - u) ^ 2)‖) := by
        unfold flatCorrection secondCorrection
        simp only [norm_mul]
    _ ≤ s ^ N * (2 * s ^ 2 * ((|α| + |β|) * s) * (Real.exp 4 * Real.exp (-x ^ 2))) := by gcongr
    _ = 2 * (|α| + |β|) * Real.exp 4 * s ^ (N + 3) * Real.exp (-x ^ 2) := by ring
    _ ≤ 2 * (|α| + |β|) * Real.exp 4 * ((N + 3).factorial * Real.exp (x ^ 2 / 2 + 5 / 2)) *
        Real.exp (-x ^ 2) := by gcongr
    _ = 2 * (|α| + |β|) * (N + 3).factorial *
        (Real.exp 4 * Real.exp (x ^ 2 / 2 + 5 / 2) * Real.exp (-x ^ 2)) := by ring
    _ = flatConstant N * (|α| + |β|) * Real.exp (-x ^ 2 / 2) := by
        rw [exps]
        unfold flatConstant
        ring

/-! ### Flatness at the column -/

/-- The derivative along the real line of a power of `t - u` times an entire function. -/
theorem deriv_pow_mul_real {g : ℂ → ℂ} (hg : Differentiable ℂ g) (u : ℝ) (k : ℕ) :
    deriv (fun t : ℝ => ((t : ℂ) - u) ^ (k + 1) * g t) =
      fun t : ℝ => ((t : ℂ) - u) ^ k * (((k : ℂ) + 1) * g t + ((t : ℂ) - u) * deriv g t) := by
  funext t
  have h1 := ((hasDerivAt_id' (t : ℂ)).sub_const (u : ℂ)).pow (k + 1)
  have h3 := (h1.mul (hg (t : ℂ)).hasDerivAt).comp_ofReal
  refine h3.deriv.trans ?_
  rw [Nat.add_sub_cancel]
  simp only [Pi.pow_apply]
  push_cast
  ring

/-- The real jets at `u` of a power of `t - u` times an entire function vanish below the power. -/
theorem realJet_pow_mul_eq_zero (u : ℝ) : ∀ (e k : ℕ) (g : ℂ → ℂ), Differentiable ℂ g → e < k →
    realJet e (fun t : ℝ => ((t : ℂ) - u) ^ k * g t) u = 0 := by
  intro e
  induction e with
  | zero =>
    intro k g _ ek
    simp only [realJet, Function.iterate_zero, id, sub_self]
    rw [zero_pow (by omega), zero_mul]
  | succ e ih =>
    intro k g hg ek
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have step : realJet (e + 1) (fun t : ℝ => ((t : ℂ) - u) ^ (k + 1) * g t) =
        realJet e (deriv fun t : ℝ => ((t : ℂ) - u) ^ (k + 1) * g t) := by
      unfold realJet
      rw [Function.iterate_succ_apply]
    have hd : Differentiable ℂ (deriv g) := fun z => ((hg.analyticAt z).deriv).differentiableAt
    rw [step, deriv_pow_mul_real hg u k]
    exact ih k (fun z => ((k : ℂ) + 1) * g z + (z - u) * deriv g z) (by fun_prop) (by omega)

/-- The real jets of a flat correction at its column vanish below its order. -/
theorem realJet_flatCorrection (N : ℕ) (u h α β : ℝ) {e : ℕ} (he : e < N) :
    realJet e (fun t : ℝ => flatCorrection N u h α β t) u = 0 :=
  realJet_pow_mul_eq_zero u e N _ (differentiable_secondCorrection u h α β) he

/-! ### Corrected strips -/

/-- The flat corrections with given real coefficients about given vertical lines, zero at the first points, with
heights at most one and coefficients bounded by `B`. -/
def flatCorrections {r : ℕ} {κ : Type} (N : ℕ) (u h : κ → ℝ) (heights : ∀ a, |h a| ≤ 1) (α β : κ → Fin r → ℝ)
    (B : ℝ) (bounded : ∀ a j, |α a j| + |β a j| ≤ B) : StripCorrections r κ where
  value a z j := flatCorrection N (u a) (h a) (α a j) (β a j) z
  entire _ _ := differentiable_flatCorrection _ _ _ _ _
  real _ z _ := flatCorrection_star _ _ _ _ _ z
  centre := u
  size a := flatConstant N * ∑ j, (|α a j| + |β a j|)
  size_nonneg _ := mul_nonneg (flatConstant_nonneg N) (by positivity)
  bound := flatConstant N * (r * B)
  size_le a := by
    have sum : ∑ j, (|α a j| + |β a j|) ≤ r * B := by
      refine (Finset.sum_le_sum fun j _ => bounded a j).trans ?_
      simp
    exact mul_le_mul_of_nonneg_left sum (flatConstant_nonneg N)
  decay a j z hz := by
    refine (norm_flatCorrection_le N (u a) (heights a) (α a j) (β a j) hz).trans ?_
    have single : |α a j| + |β a j| ≤ ∑ l, (|α a l| + |β a l|) :=
      Finset.single_le_sum (f := fun l => |α a l| + |β a l|) (fun _ _ => by positivity) (Finset.mem_univ j)
    have := flatConstant_nonneg N
    gcongr

variable {r : ℕ} {c : Space r} {κ : Type}

/-- Strip tests of width at most one through a second point on the vertical line of each first point, flat at the
columns: the corrected tests keep their values at the first points, take the targets at the second points and keep
their real jets at the columns below the order `N`. At points whose second height equals the first the target is the
value there and the correction vanishes. Source: `03-separation.tex:78–91`; `04-calculus.tex:695–786`. -/
theorem flatPointStrips (O : StripTests r c κ) (narrow : O.width ≤ 1) (N : ℕ) (u h h' : κ → ℝ)
    (target : κ → ComplexSpace r) (heights : ∀ a, |h a| ≤ 1) {B : ℝ}
    (bounded : ∀ a j, |flatAlpha N (h a) (h' a) (secondDefect O u h' target a j)| +
      |flatBeta N (h a) (h' a) (secondDefect O u h' target a j)| ≤ B)
    (cases : ∀ a, (h a ^ 2 ≠ h' a ^ 2 ∧ h' a ≠ 0) ∨
      (h' a = h a ∧ target a = O.value a (u a + Complex.I * h a))) :
    let ψ := flatCorrections N u h heights (fun a j => flatAlpha N (h a) (h' a) (secondDefect O u h' target a j))
      (fun a j => flatBeta N (h a) (h' a) (secondDefect O u h' target a j)) B bounded
    (∀ a, (correctedStrips O ψ narrow).value a (u a + Complex.I * h a) = O.value a (u a + Complex.I * h a)) ∧
      (∀ a, (correctedStrips O ψ narrow).value a (u a + Complex.I * h' a) = target a) ∧
      ∀ a j e, e < N → realJet e (fun v => ((correctedStrips O ψ narrow).reference a v j : ℂ)) (u a) =
        realJet e (fun v => (O.reference a v j : ℂ)) (u a) := by
  intro ψ
  refine ⟨fun a => ?_, fun a => ?_, fun a j e he => ?_⟩
  · rw [correctedStrips_value]
    funext j
    simp only [Pi.add_apply]
    change _ + flatCorrection N (u a) (h a) _ _ (u a + Complex.I * h a) = _
    rw [flatCorrection_first, add_zero]
  · rcases cases a with ⟨differ, off⟩ | ⟨same, hit⟩
    · rw [correctedStrips_value]
      funext j
      simp only [Pi.add_apply]
      change _ + flatCorrection N (u a) (h a) _ _ (u a + Complex.I * h' a) = _
      rw [flatCorrection_solve N (u a) differ off]
      unfold secondDefect
      simp
    · rw [same, hit, correctedStrips_value]
      funext j
      simp only [Pi.add_apply]
      change _ + flatCorrection N (u a) (h a) _ _ (u a + Complex.I * h a) = _
      rw [flatCorrection_first, add_zero]
  · rw [correctedStrips_realJet]
    have : realJet e (fun v : ℝ => ψ.value a v j) (u a) = 0 :=
      realJet_flatCorrection N (u a) (h a) _ _ he
    rw [this, add_zero]

/-- The flat corrections keep every real affine equation which the tests and the targets satisfy. -/
theorem flatPointStrips_constraint (O : StripTests r c κ) (narrow : O.width ≤ 1) (N : ℕ) (u h h' : κ → ℝ)
    (target : κ → ComplexSpace r) (heights : ∀ a, |h a| ≤ 1) {B : ℝ}
    (bounded : ∀ a j, |flatAlpha N (h a) (h' a) (secondDefect O u h' target a j)| +
      |flatBeta N (h a) (h' a) (secondDefect O u h' target a j)| ≤ B)
    {c' : Space r} {d : ℕ} (M : Fin d → Fin r → ℝ) (a : κ)
    (held : ∀ z, OrdinaryConstraint c' M (O.value a z)) (hit : OrdinaryConstraint c' M (target a)) :
    let ψ := flatCorrections N u h heights (fun a j => flatAlpha N (h a) (h' a) (secondDefect O u h' target a j))
      (fun a j => flatBeta N (h a) (h' a) (secondDefect O u h' target a j)) B bounded
    ∀ z, OrdinaryConstraint c' M ((correctedStrips O ψ narrow).value a z) := by
  intro ψ z e
  set D : Fin r → ℂ := fun i => secondDefect O u h' target a i with hDdef
  set Q : ℂ := (Complex.I * (h' a : ℂ)) ^ N * (secondFactor (h a) (h' a) : ℂ) with hQ
  have hD : ∑ i, (M e i : ℂ) * D i = 0 := by
    have h1 := hit e
    have h2 := held (u a + Complex.I * h' a) e
    calc ∑ i, (M e i : ℂ) * D i =
        ∑ i, (M e i : ℂ) * (target a i - (c' i : ℂ)) -
          ∑ i, (M e i : ℂ) * (O.value a (u a + Complex.I * h' a) i - (c' i : ℂ)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hDdef, secondDefect, Pi.sub_apply]
          ring
      _ = 0 := by rw [h1, h2, sub_zero]
  have hX : ∑ i, (M e i : ℂ) * (D i / (Complex.I * (h' a : ℂ)) ^ N / (secondFactor (h a) (h' a) : ℂ)) = 0 := by
    have : ∀ i, (M e i : ℂ) * (D i / (Complex.I * (h' a : ℂ)) ^ N / (secondFactor (h a) (h' a) : ℂ)) =
        (M e i : ℂ) * D i / (Complex.I * (h' a : ℂ)) ^ N / (secondFactor (h a) (h' a) : ℂ) := fun i => by ring
    simp_rw [this, ← Finset.sum_div, hD, zero_div]
  have hα : ∑ i, M e i * flatAlpha N (h a) (h' a) (D i) = 0 := by
    have := congrArg Complex.re hX
    rw [Complex.re_sum] at this
    simpa [Complex.re_ofReal_mul, flatAlpha, secondAlpha] using this
  have hβ : ∑ i, M e i * flatBeta N (h a) (h' a) (D i) = 0 := by
    have := congrArg Complex.im hX
    rw [Complex.im_sum] at this
    have : ∑ i, M e i * (D i / (Complex.I * (h' a : ℂ)) ^ N / (secondFactor (h a) (h' a) : ℂ)).im = 0 := by
      simpa [Complex.im_ofReal_mul] using this
    unfold flatBeta secondBeta
    simp_rw [mul_div_assoc', ← Finset.sum_div, this, zero_div]
  set P : ℂ := (z - u a) ^ N * ((z - u a) ^ 2 + (h a : ℂ) ^ 2) * Complex.exp (-(z - u a) ^ 2) with hP
  have expand : ∀ i, (M e i : ℂ) * ψ.value a z i =
      P * ((M e i * flatAlpha N (h a) (h' a) (D i) : ℝ) : ℂ) +
        P * (z - u a) * ((M e i * flatBeta N (h a) (h' a) (D i) : ℝ) : ℂ) := by
    intro i
    change (M e i : ℂ) * flatCorrection N (u a) (h a) (flatAlpha N (h a) (h' a) (D i))
      (flatBeta N (h a) (h' a) (D i)) z = _
    simp only [hP, flatCorrection, secondCorrection]
    push_cast
    ring
  have sumψ : ∑ i, (M e i : ℂ) * ψ.value a z i = 0 := by
    rw [Finset.sum_congr rfl fun i _ => expand i, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Complex.ofReal_sum, ← Complex.ofReal_sum, hα, hβ]
    simp
  rw [correctedStrips_value]
  calc ∑ i, (M e i : ℂ) * ((O.value a z + ψ.value a z) i - (c' i : ℂ)) =
      ∑ i, (M e i : ℂ) * (O.value a z i - (c' i : ℂ)) + ∑ i, (M e i : ℂ) * ψ.value a z i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply]
        ring
    _ = 0 := by rw [held z e, sumψ, add_zero]

/-- Strip tests with second points apart from the first heights relative to their powers `s` or equal to them, with
defects of order the second height to the power `p + N + s + 1`: the flat corrections are bounded by the power `p` of the
second height, and the corrected tests keep their values at the first points, take the targets at the second points,
keep their real jets at the columns below the order `N` and their real affine equations, and stay slow about any anchors
about which the tests are slow, when the second heights are bounded by a vanishing modulus on the windows. Source: `03-separation.tex:78–91`; `04-calculus.tex:46–57,695–786`. -/
theorem flatPointStrips_slow (O : StripTests r c κ) (narrow : O.width ≤ 1) (N : ℕ) {s p : ℕ} (p0 : 0 < p)
    (u h h' : κ → ℝ) (target : κ → ComplexSpace r) (heights : ∀ a, |h a| ≤ 1) (heights' : ∀ a, |h' a| ≤ 1) {sep K : ℝ} (sep0 : 0 < sep) (K0 : 0 ≤ K)
    (cases : ∀ a, (sep * |h' a| ^ s ≤ |h a ^ 2 - h' a ^ 2| ∧ h' a ≠ 0 ∧
        ∀ j, ‖secondDefect O u h' target a j‖ ≤ K * |h' a| ^ (p + N + s + 1)) ∨
      (h' a = h a ∧ target a = O.value a (u a + Complex.I * h a))) :
    ∃ ψ : StripCorrections r κ, ψ.centre = u ∧
      (∀ a, ψ.size a ≤ flatConstant N * (r * (2 * K / sep * |h' a| ^ p))) ∧
      (∀ a, (correctedStrips O ψ narrow).value a (u a + Complex.I * h a) = O.value a (u a + Complex.I * h a)) ∧
      (∀ a, (correctedStrips O ψ narrow).value a (u a + Complex.I * h' a) = target a) ∧
      (∀ a j e, e < N → realJet e (fun v => ((correctedStrips O ψ narrow).reference a v j : ℂ)) (u a) =
        realJet e (fun v => (O.reference a v j : ℂ)) (u a)) ∧
      (∀ (d : ℕ) (M : Fin d → Fin r → ℝ) {c' : Space r} (a : κ), (∀ z, OrdinaryConstraint c' M (O.value a z)) →
        OrdinaryConstraint c' M (target a) → ∀ z, OrdinaryConstraint c' M ((correctedStrips O ψ narrow).value a z)) ∧
      ∀ anchor : κ → ℝ, O.SlowAbout anchor O.start →
        (∀ L : ℝ, ∃ ω : VanishingModulus, ∀ a, |u a - anchor a| ≤ L → |h' a| ≤ ω.value (u a)) →
        (correctedStrips O ψ narrow).SlowAbout anchor (correctedStrips O ψ narrow).start := by
  have coefficient (a : κ) (j : Fin r) :
      |flatAlpha N (h a) (h' a) (secondDefect O u h' target a j)| +
        |flatBeta N (h a) (h' a) (secondDefect O u h' target a j)| ≤ 2 * K / sep * |h' a| ^ p := by
    rcases cases a with ⟨apart, off, defect⟩ | ⟨same, -⟩
    · exact flatCoefficients_le_powOf sep0 (heights' a) off apart (defect j)
    · rw [same, flatAlpha_same, flatBeta_same]
      simp only [abs_zero, add_zero]
      positivity
  have bounded (a : κ) (j : Fin r) :
      |flatAlpha N (h a) (h' a) (secondDefect O u h' target a j)| +
        |flatBeta N (h a) (h' a) (secondDefect O u h' target a j)| ≤ 2 * K / sep := by
    refine (coefficient a j).trans ?_
    have : |h' a| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg _) (heights' a)
    have : 0 ≤ 2 * K / sep := by positivity
    nlinarith
  have split (a : κ) : (h a ^ 2 ≠ h' a ^ 2 ∧ h' a ≠ 0) ∨
      (h' a = h a ∧ target a = O.value a (u a + Complex.I * h a)) := by
    rcases cases a with ⟨apart, off, -⟩ | same
    · refine Or.inl ⟨fun e => ?_, off⟩
      have pos : 0 < sep * |h' a| ^ s := mul_pos sep0 (pow_pos (abs_pos.mpr off) s)
      rw [e, sub_self, abs_zero] at apart
      linarith
    · exact Or.inr same
  obtain ⟨first, second, jets⟩ := flatPointStrips O narrow N u h h' target heights bounded split
  have constraint := fun (d : ℕ) (M : Fin d → Fin r → ℝ) (c' : Space r) =>
    flatPointStrips_constraint O narrow N u h h' target heights bounded (c' := c') M
  set ψ := flatCorrections N u h heights (fun a j => flatAlpha N (h a) (h' a) (secondDefect O u h' target a j))
      (fun a j => flatBeta N (h a) (h' a) (secondDefect O u h' target a j)) (2 * K / sep) bounded with hψ
  have sizeLe (a : κ) : ψ.size a ≤ flatConstant N * (r * (2 * K / sep * |h' a| ^ p)) := by
    change flatConstant N * ∑ j, (|flatAlpha N (h a) (h' a) (secondDefect O u h' target a j)| +
      |flatBeta N (h a) (h' a) (secondDefect O u h' target a j)|) ≤ _
    refine mul_le_mul_of_nonneg_left ?_ (flatConstant_nonneg N)
    refine (Finset.sum_le_sum fun j _ => coefficient a j).trans ?_
    simp
  refine ⟨ψ, rfl, sizeLe, first, second, jets, fun d M {c'} a held hit => constraint d M c' a held hit,
    fun anchor slow small => slowAbout_correctedStrips narrow slow fun L => ?_⟩
  obtain ⟨ω, under⟩ := small L
  have C0 := flatConstant_nonneg N
  have Kc : 0 ≤ 2 * K / sep := by positivity
  refine ⟨⟨fun t => flatConstant N * (r * (2 * K / sep * ω.value t ^ p)), fun t => by
      have := ω.nonnegative t
      positivity, ?_⟩, fun a near => ?_⟩
  · have : Tendsto (fun t => ω.value t ^ p) atTop (𝓝 0) := by
      simpa [zero_pow p0.ne'] using ω.tends_zero.pow p
    simpa using ((this.const_mul (2 * K / sep)).const_mul (r : ℝ)).const_mul (flatConstant N)
  · refine (sizeLe a).trans ?_
    change _ ≤ flatConstant N * (r * (2 * K / sep * ω.value (u a) ^ p))
    have : |h' a| ^ p ≤ ω.value (u a) ^ p := pow_le_pow_left₀ (abs_nonneg _) (under a near) p
    gcongr

#print axioms flatCorrection_solve
#print axioms norm_flatCorrection_le
#print axioms realJet_flatCorrection
#print axioms flatPointStrips
#print axioms flatPointStrips_constraint
#print axioms flatPointStrips_slow

end Hilbert16.CleanRoom
