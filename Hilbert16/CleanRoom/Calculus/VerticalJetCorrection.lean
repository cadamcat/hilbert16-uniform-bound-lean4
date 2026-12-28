import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-! # Entire corrections with a prescribed vertical jet

An entire function which is real on the real line, vanishes to a high order at a real point `u`, decays along the
real line, and has prescribed value, first and second derivative along the vertical line through `u` at a height
`v ≠ 0`. It is a Gaussian times a power of `z - u` times a polynomial with real coefficients in `(z - u) / v`; the
coefficients are found by a triangular solve at the point `y = i`, where `1 + y²` vanishes. They are of the size of
the prescribed jet divided by the value of the Gaussian factor there.
Source: `04-calculus.tex:695–786` (interpolation with corrections of high degree at a complex point). -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Complex Hilbert16.Blueprint

/-- Iterated real derivatives of an entire function along the real line are its complex derivatives. -/
theorem iteratedDeriv_ofReal_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F) (a : ℕ) :
    iteratedDeriv a (fun t : ℝ => F t) = fun t : ℝ => iteratedDeriv a F (t : ℂ) := by
  induction a with
  | zero => funext t; simp
  | succ a ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hd : Differentiable ℂ (iteratedDeriv a F) := ContDiff.differentiable_iteratedDeriv' a hF.contDiff
    rw [iteratedDeriv_succ]
    exact ((hd t).hasDerivAt.comp_ofReal).deriv

/-- Scaled real coefficients of a jet correction. -/
structure JetCorrector where
  a0 : ℝ
  a1 : ℝ
  a2 : ℝ
  b0 : ℝ
  b1 : ℝ
  b2 : ℝ

namespace JetCorrector

/-- The polynomial factor in the scaled variable. -/
def poly (c : JetCorrector) (y : ℂ) : ℂ :=
  ((c.a0 : ℂ) + c.b0 * y) + (1 + y ^ 2) * ((c.a1 : ℂ) + c.b1 * y) + (1 + y ^ 2) ^ 2 * ((c.a2 : ℂ) + c.b2 * y)

/-- Its derivative. -/
def poly' (c : JetCorrector) (y : ℂ) : ℂ :=
  c.b0 + (2 * y * ((c.a1 : ℂ) + c.b1 * y) + (1 + y ^ 2) * c.b1) +
    (2 * (1 + y ^ 2) * (2 * y) * ((c.a2 : ℂ) + c.b2 * y) + (1 + y ^ 2) ^ 2 * c.b2)

/-- Its second derivative. -/
def poly'' (c : JetCorrector) (y : ℂ) : ℂ :=
  (2 * ((c.a1 : ℂ) + c.b1 * y) + 2 * y * c.b1 + 2 * y * c.b1) +
    ((2 * (2 * y) * (2 * y) + 2 * (1 + y ^ 2) * 2) * ((c.a2 : ℂ) + c.b2 * y) +
      2 * (1 + y ^ 2) * (2 * y) * c.b2 + (2 * (1 + y ^ 2) * (2 * y) * c.b2))

theorem hasDerivAt_poly (c : JetCorrector) (y : ℂ) : HasDerivAt c.poly (c.poly' y) y := by
  have s : HasDerivAt (fun y : ℂ => 1 + y ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_id y).pow 2).const_add 1
  have l (a b : ℝ) : HasDerivAt (fun y : ℂ => (a : ℂ) + b * y) (b : ℂ) y := by
    simpa using ((hasDerivAt_id y).const_mul (b : ℂ)).const_add (a : ℂ)
  have h := ((l c.a0 c.b0).add (s.mul (l c.a1 c.b1))).add ((s.pow 2).mul (l c.a2 c.b2))
  convert h using 1
  · funext y
    simp only [poly, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  · simp only [poly', Pi.pow_apply]
    push_cast
    ring

theorem hasDerivAt_poly' (c : JetCorrector) (y : ℂ) : HasDerivAt c.poly' (c.poly'' y) y := by
  have s : HasDerivAt (fun y : ℂ => 1 + y ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_id y).pow 2).const_add 1
  have l (a b : ℝ) : HasDerivAt (fun y : ℂ => (a : ℂ) + b * y) (b : ℂ) y := by
    simpa using ((hasDerivAt_id y).const_mul (b : ℂ)).const_add (a : ℂ)
  have two : HasDerivAt (fun y : ℂ => 2 * y) 2 y := by simpa using (hasDerivAt_id y).const_mul (2 : ℂ)
  have h := ((hasDerivAt_const y (c.b0 : ℂ)).add
    (((two.mul (l c.a1 c.b1))).add (s.mul (hasDerivAt_const y (c.b1 : ℂ))))).add
    ((((s.const_mul 2).mul two).mul (l c.a2 c.b2)).add ((s.pow 2).mul (hasDerivAt_const y (c.b2 : ℂ))))
  convert h using 1
  · funext y
    simp only [poly', Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  · simp only [poly'', Pi.mul_apply]
    ring

/-- The values at `y = i`, where `1 + y²` vanishes. -/
theorem poly_I (c : JetCorrector) : c.poly I = c.a0 + c.b0 * I := by
  apply Complex.ext <;> simp [poly, pow_two] <;> ring

theorem poly'_I (c : JetCorrector) : c.poly' I = (c.b0 - 2 * c.b1 : ℝ) + (2 * c.a1 : ℝ) * I := by
  apply Complex.ext <;> simp [poly', pow_two] <;> ring

theorem poly''_I (c : JetCorrector) :
    c.poly'' I = (2 * c.a1 - 8 * c.a2 : ℝ) + (6 * c.b1 - 8 * c.b2 : ℝ) * I := by
  apply Complex.ext <;> simp [poly'', pow_two] <;> ring

/-- The coefficients with prescribed values of the polynomial and its first two derivatives at `y = i`. -/
def solve (q0 q1 q2 : ℂ) : JetCorrector where
  a0 := q0.re
  b0 := q0.im
  a1 := q1.im / 2
  b1 := (q0.im - q1.re) / 2
  a2 := (q1.im - q2.re) / 8
  b2 := (3 * (q0.im - q1.re) - q2.im) / 8

theorem solve_poly (q0 q1 q2 : ℂ) : (solve q0 q1 q2).poly I = q0 := by
  rw [poly_I]
  simp only [solve]
  exact re_add_im q0

theorem solve_poly' (q0 q1 q2 : ℂ) : (solve q0 q1 q2).poly' I = q1 := by
  rw [poly'_I]
  simp only [solve]
  apply Complex.ext <;> simp <;> ring

theorem solve_poly'' (q0 q1 q2 : ℂ) : (solve q0 q1 q2).poly'' I = q2 := by
  rw [poly''_I]
  simp only [solve]
  apply Complex.ext <;> simp <;> ring

end JetCorrector

/-- The power of a complex line. -/
theorem hasDerivAt_linear_pow (L n : ℕ) (hn : n = L + 1) (x : ℂ) :
    HasDerivAt (fun x : ℂ => (I * x) ^ n) ((n : ℂ) * (I * x) ^ L * I) x := by
  have h := (hasDerivAt_pow n (I * x)).comp x ((hasDerivAt_id x).const_mul I)
  have e : n - 1 = L := by omega
  rw [e] at h
  simpa only [Function.comp_def, id, mul_one] using h

/-- The Gaussian factor along the vertical line, as a function of the complex height. -/
def gaussFactor (L : ℕ) (x : ℂ) : ℂ := Complex.exp (x ^ 2) * (I * x) ^ (L + 2)

/-- Its derivative. -/
def gaussFactor' (L : ℕ) (x : ℂ) : ℂ :=
  Complex.exp (x ^ 2) * (2 * x) * (I * x) ^ (L + 2) + Complex.exp (x ^ 2) * (((L + 2 : ℕ) : ℂ) * (I * x) ^ (L + 1) * I)

/-- Its second derivative. -/
def gaussFactor'' (L : ℕ) (x : ℂ) : ℂ :=
  (Complex.exp (x ^ 2) * (2 * x) * (2 * x) + Complex.exp (x ^ 2) * 2) * (I * x) ^ (L + 2) +
    Complex.exp (x ^ 2) * (2 * x) * (((L + 2 : ℕ) : ℂ) * (I * x) ^ (L + 1) * I) +
    (Complex.exp (x ^ 2) * (2 * x) * (((L + 2 : ℕ) : ℂ) * (I * x) ^ (L + 1) * I) +
      Complex.exp (x ^ 2) * (((L + 2 : ℕ) : ℂ) * ((((L + 1 : ℕ) : ℂ) * (I * x) ^ L * I) * I)))

theorem hasDerivAt_gaussFactor (L : ℕ) (x : ℂ) : HasDerivAt (gaussFactor L) (gaussFactor' L x) x := by
  have e : HasDerivAt (fun x : ℂ => Complex.exp (x ^ 2)) (Complex.exp (x ^ 2) * (2 * x)) x := by
    simpa using ((hasDerivAt_id x).pow 2).cexp
  have p : HasDerivAt (fun x : ℂ => (I * x) ^ (L + 2)) (((L + 2 : ℕ) : ℂ) * (I * x) ^ (L + 1) * I) x :=
    hasDerivAt_linear_pow (L + 1) (L + 2) rfl x
  exact (e.mul p).congr_deriv (by unfold gaussFactor'; ring)

theorem hasDerivAt_gaussFactor' (L : ℕ) (x : ℂ) : HasDerivAt (gaussFactor' L) (gaussFactor'' L x) x := by
  have e : HasDerivAt (fun x : ℂ => Complex.exp (x ^ 2)) (Complex.exp (x ^ 2) * (2 * x)) x := by
    simpa using ((hasDerivAt_id x).pow 2).cexp
  have two : HasDerivAt (fun x : ℂ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℂ)
  have p : HasDerivAt (fun x : ℂ => (I * x) ^ (L + 2)) (((L + 2 : ℕ) : ℂ) * (I * x) ^ (L + 1) * I) x :=
    hasDerivAt_linear_pow (L + 1) (L + 2) rfl x
  have p' : HasDerivAt (fun x : ℂ => ((L + 2 : ℕ) : ℂ) * (I * x) ^ (L + 1) * I)
      (((L + 2 : ℕ) : ℂ) * ((((L + 1 : ℕ) : ℂ) * (I * x) ^ L * I)) * I) x := by
    have q : HasDerivAt (fun x : ℂ => (I * x) ^ (L + 1)) (((L + 1 : ℕ) : ℂ) * (I * x) ^ L * I) x :=
      hasDerivAt_linear_pow L (L + 1) rfl x
    exact (q.const_mul _).mul_const I
  have h := ((e.mul two).mul p).add (e.mul p')
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  unfold gaussFactor''
  ring

theorem gaussFactor_ne_zero (L : ℕ) {v : ℝ} (hv : v ≠ 0) : gaussFactor L v ≠ 0 := by
  unfold gaussFactor
  refine mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (mul_ne_zero I_ne_zero ?_))
  exact_mod_cast hv

/-- The jet correction at the real point `u`, with the scale `v`. -/
def jetCorrection (L : ℕ) (u v : ℝ) (c : JetCorrector) (z : ℂ) : ℂ :=
  Complex.exp (-(z - u) ^ 2) * (z - u) ^ (L + 2) * c.poly ((z - u) / v)

theorem jetCorrection_vertical (L : ℕ) (u v : ℝ) (c : JetCorrector) (x : ℂ) :
    jetCorrection L u v c (u + I * x) = gaussFactor L x * c.poly (I * x / v) := by
  unfold jetCorrection gaussFactor
  rw [show (u : ℂ) + I * x - u = I * x by ring, show -(I * x) ^ 2 = x ^ 2 by rw [mul_pow, I_sq]; ring]

/-- The coefficients of the correction with the vertical jet `δ0, δ1, δ2` at the height `v`. -/
def jetCorrectorFor (L : ℕ) (v : ℝ) (δ0 δ1 δ2 : ℂ) : JetCorrector :=
  let q0 := δ0 / gaussFactor L v
  let p1 := (δ1 - gaussFactor' L v * q0) / gaussFactor L v
  let p2 := (δ2 - gaussFactor'' L v * q0 - 2 * gaussFactor' L v * p1) / gaussFactor L v
  JetCorrector.solve q0 (-(I * v * p1)) (-((v : ℂ) ^ 2 * p2))

/-- The correction has the prescribed value, first and second derivative along the vertical line through `u`, at
the height `v`. Source: `04-calculus.tex:729–745`. -/
theorem jetCorrection_jets (L : ℕ) (u : ℝ) {v : ℝ} (hv : v ≠ 0) (δ0 δ1 δ2 : ℂ) :
    realJet 0 (fun t : ℝ => jetCorrection L u v (jetCorrectorFor L v δ0 δ1 δ2) (u + I * t)) v = δ0 ∧
    realJet 1 (fun t : ℝ => jetCorrection L u v (jetCorrectorFor L v δ0 δ1 δ2) (u + I * t)) v = δ1 ∧
    realJet 2 (fun t : ℝ => jetCorrection L u v (jetCorrectorFor L v δ0 δ1 δ2) (u + I * t)) v = δ2 := by
  set c := jetCorrectorFor L v δ0 δ1 δ2 with hc
  have v0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have G0 := gaussFactor_ne_zero L hv
  -- the line `x ↦ i x / v` and the factors
  have lin (x : ℂ) : HasDerivAt (fun x : ℂ => I * x / v) (I / v) x := by
    simpa using ((hasDerivAt_id x).const_mul I).div_const (v : ℂ)
  let P (x : ℂ) : ℂ := c.poly (I * x / v)
  let P1 (x : ℂ) : ℂ := c.poly' (I * x / v) * (I / v)
  let P2 (x : ℂ) : ℂ := c.poly'' (I * x / v) * (I / v) * (I / v)
  have hP (x : ℂ) : HasDerivAt P (P1 x) x := (c.hasDerivAt_poly _).comp x (lin x)
  have hP1 (x : ℂ) : HasDerivAt P1 (P2 x) x := ((c.hasDerivAt_poly' _).comp x (lin x)).mul_const _
  let F (x : ℂ) : ℂ := jetCorrection L u v c (u + I * x)
  let F1 (x : ℂ) : ℂ := gaussFactor' L x * P x + gaussFactor L x * P1 x
  let F2 (x : ℂ) : ℂ := gaussFactor'' L x * P x + gaussFactor' L x * P1 x +
    (gaussFactor' L x * P1 x + gaussFactor L x * P2 x)
  have eqF : F = fun x => gaussFactor L x * P x := funext fun x => jetCorrection_vertical L u v c x
  have hF (x : ℂ) : HasDerivAt F (F1 x) x := by
    rw [eqF]
    exact (hasDerivAt_gaussFactor L x).mul (hP x)
  have hF1 (x : ℂ) : HasDerivAt F1 (F2 x) x :=
    ((hasDerivAt_gaussFactor' L x).mul (hP x)).add ((hasDerivAt_gaussFactor L x).mul (hP1 x))
  have d1 : deriv (fun t : ℝ => F t) = fun t : ℝ => F1 t := funext fun t => ((hF t).comp_ofReal).deriv
  have d2 : deriv (fun t : ℝ => F1 t) = fun t : ℝ => F2 t := funext fun t => ((hF1 t).comp_ofReal).deriv
  have at_I : I * (v : ℂ) / v = I := by field_simp
  -- the polynomial at `y = i`
  have q0 : c.poly I = δ0 / gaussFactor L v := JetCorrector.solve_poly _ _ _
  have q1 : c.poly' I = -(I * v * ((δ1 - gaussFactor' L v * (δ0 / gaussFactor L v)) / gaussFactor L v)) :=
    JetCorrector.solve_poly' _ _ _
  have q2 : c.poly'' I = -((v : ℂ) ^ 2 * ((δ2 - gaussFactor'' L v * (δ0 / gaussFactor L v) -
      2 * gaussFactor' L v * ((δ1 - gaussFactor' L v * (δ0 / gaussFactor L v)) / gaussFactor L v)) /
        gaussFactor L v)) := JetCorrector.solve_poly'' _ _ _
  refine ⟨?_, ?_, ?_⟩
  · change F v = δ0
    rw [eqF]
    simp only [P, at_I, q0]
    field_simp
  · change deriv (fun t : ℝ => F t) v = δ1
    rw [d1]
    simp only [F1, P, P1, at_I, q0, q1]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  · change deriv (deriv (fun t : ℝ => F t)) v = δ2
    rw [d1, d2]
    simp only [F2, P, P1, P2, at_I, q0, q1, q2]
    field_simp
    ring_nf
    simp only [I_sq, I_pow_four, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
    ring



namespace JetCorrector

theorem differentiable_poly (c : JetCorrector) : Differentiable ℂ c.poly := fun y =>
  (c.hasDerivAt_poly y).differentiableAt

theorem poly_star (c : JetCorrector) (y : ℂ) : c.poly (star y) = star (c.poly y) := by
  simp [poly, Complex.conj_ofReal]

end JetCorrector

theorem differentiable_jetCorrection (L : ℕ) (u v : ℝ) (c : JetCorrector) :
    Differentiable ℂ (jetCorrection L u v c) := by
  intro z
  have w : DifferentiableAt ℂ (fun z : ℂ => z - u) z := differentiableAt_id.sub_const _
  exact ((w.pow 2).neg.cexp.mul (w.pow (L + 2))).mul
    ((c.differentiable_poly _).comp z (w.div_const (v : ℂ)))

/-- The correction is real on the real line: it commutes with conjugation. -/
theorem jetCorrection_star (L : ℕ) (u v : ℝ) (c : JetCorrector) (z : ℂ) :
    jetCorrection L u v c (star z) = star (jetCorrection L u v c z) := by
  unfold jetCorrection
  have e : star z - (u : ℂ) = star (z - u) := by simp
  have d : star (z - u) / (v : ℂ) = star ((z - u) / v) := by simp
  have ex : Complex.exp (-(star (z - (u : ℂ))) ^ 2) = star (Complex.exp (-(z - u) ^ 2)) := by
    rw [show -(star (z - (u : ℂ))) ^ 2 = star (-(z - u) ^ 2) by simp only [star_neg, star_pow]]
    simpa only [starRingEnd_apply] using Complex.exp_conj (-(z - u) ^ 2)
  rw [e, d, c.poly_star, ex, star_mul', star_mul', star_pow]

/-- A function with a zero of order `p` at `u` has vanishing derivatives of order below `p` there. -/
theorem iteratedDeriv_pow_mul_eq_zero (u : ℂ) : ∀ (e p : ℕ) (H : ℂ → ℂ), Differentiable ℂ H → e < p →
    iteratedDeriv e (fun z => (z - u) ^ p * H z) u = 0 := by
  intro e
  induction e with
  | zero =>
    intro p H _ lt
    simp [zero_pow (Nat.pos_iff_ne_zero.mp lt)]
  | succ e ih =>
    intro p H hH lt
    obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have d : deriv (fun z => (z - u) ^ (p + 1) * H z) =
        fun z => (z - u) ^ p * (((p + 1 : ℕ) : ℂ) * H z + (z - u) * deriv H z) := by
      funext z
      have w : HasDerivAt (fun z : ℂ => (z - u) ^ (p + 1)) (((p + 1 : ℕ) : ℂ) * (z - u) ^ p) z := by
        have h := (hasDerivAt_pow (p + 1) (z - u)).comp z ((hasDerivAt_id z).sub_const u)
        simpa only [Function.comp_def, id, mul_one, Nat.add_sub_cancel] using h
      have m : HasDerivAt (fun z => (z - u) ^ (p + 1) * H z)
          (((p + 1 : ℕ) : ℂ) * (z - u) ^ p * H z + (z - u) ^ (p + 1) * deriv H z) z :=
        w.mul (hH z).hasDerivAt
      rw [m.deriv]
      ring
    rw [iteratedDeriv_succ', d]
    exact ih p _ (((differentiable_const _).mul hH).add
      ((differentiable_id.sub_const u).mul hH.deriv)) (by omega)

/-- The real jets of the correction at `u` vanish below the order `L + 2`. -/
theorem jetCorrection_realJet_eq_zero (L : ℕ) (u v : ℝ) (c : JetCorrector) {e : ℕ} (low : e ≤ L + 1) :
    realJet e (fun s : ℝ => jetCorrection L u v c s) u = 0 := by
  have bridge := iteratedDeriv_ofReal_of_differentiable (differentiable_jetCorrection L u v c) e
  unfold realJet
  rw [← iteratedDeriv_eq_iterate, bridge]
  have form : jetCorrection L u v c = fun z => (z - u) ^ (L + 2) * (Complex.exp (-(z - u) ^ 2) *
      c.poly ((z - u) / v)) := by
    funext z
    unfold jetCorrection
    ring
  rw [form]
  have hH : Differentiable ℂ (fun z : ℂ => Complex.exp (-(z - u) ^ 2) * c.poly ((z - u) / v)) := by
    intro z
    have w : DifferentiableAt ℂ (fun z : ℂ => z - u) z := differentiableAt_id.sub_const _
    exact (w.pow 2).neg.cexp.mul ((c.differentiable_poly _).comp z (w.div_const (v : ℂ)))
  exact iteratedDeriv_pow_mul_eq_zero (u : ℂ) e (L + 2) _ hH (by omega)


namespace JetCorrector

/-- The size of the coefficients. -/
def size (c : JetCorrector) : ℝ := |c.a0| + |c.a1| + |c.a2| + |c.b0| + |c.b1| + |c.b2|

theorem size_nonneg (c : JetCorrector) : 0 ≤ c.size := by unfold size; positivity

theorem norm_poly_le (c : JetCorrector) (y : ℂ) : ‖c.poly y‖ ≤ c.size * (1 + ‖y‖) ^ 5 := by
  set r := 1 + ‖y‖ with hr
  have r1 : 1 ≤ r := by rw [hr]; linarith [norm_nonneg y]
  have yr : ‖y‖ ≤ r := by rw [hr]; linarith
  have sq : ‖1 + y ^ 2‖ ≤ r ^ 2 := by
    calc ‖1 + y ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖y ^ 2‖ := norm_add_le _ _
      _ = 1 + ‖y‖ ^ 2 := by rw [norm_one, norm_pow]
      _ ≤ r ^ 2 := by nlinarith [norm_nonneg y]
  have lin (a b : ℝ) : ‖(a : ℂ) + b * y‖ ≤ (|a| + |b|) * r := by
    calc ‖(a : ℂ) + b * y‖ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ) * y‖ := norm_add_le _ _
      _ = |a| + |b| * ‖y‖ := by rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
      _ ≤ (|a| + |b|) * r := by nlinarith [abs_nonneg a, abs_nonneg b]
  have p1 : r ≤ r ^ 5 := by
    calc r = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ 5 := pow_le_pow_right₀ r1 (by norm_num)
  have p3 : r ^ 3 ≤ r ^ 5 := pow_le_pow_right₀ r1 (by norm_num)
  have t0 : ‖(c.a0 : ℂ) + c.b0 * y‖ ≤ (|c.a0| + |c.b0|) * r ^ 5 :=
    (lin _ _).trans (mul_le_mul_of_nonneg_left p1 (by positivity))
  have t1 : ‖(1 + y ^ 2) * ((c.a1 : ℂ) + c.b1 * y)‖ ≤ (|c.a1| + |c.b1|) * r ^ 5 := by
    rw [norm_mul]
    calc ‖1 + y ^ 2‖ * ‖(c.a1 : ℂ) + c.b1 * y‖ ≤ r ^ 2 * ((|c.a1| + |c.b1|) * r) :=
          mul_le_mul sq (lin _ _) (norm_nonneg _) (by positivity)
      _ = (|c.a1| + |c.b1|) * r ^ 3 := by ring
      _ ≤ (|c.a1| + |c.b1|) * r ^ 5 := mul_le_mul_of_nonneg_left p3 (by positivity)
  have t2 : ‖(1 + y ^ 2) ^ 2 * ((c.a2 : ℂ) + c.b2 * y)‖ ≤ (|c.a2| + |c.b2|) * r ^ 5 := by
    rw [norm_mul, norm_pow]
    calc ‖1 + y ^ 2‖ ^ 2 * ‖(c.a2 : ℂ) + c.b2 * y‖ ≤ (r ^ 2) ^ 2 * ((|c.a2| + |c.b2|) * r) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) sq 2) (lin _ _) (norm_nonneg _) (by positivity)
      _ = (|c.a2| + |c.b2|) * r ^ 5 := by ring
  calc ‖c.poly y‖ ≤ ‖(c.a0 : ℂ) + c.b0 * y‖ + ‖(1 + y ^ 2) * ((c.a1 : ℂ) + c.b1 * y)‖ +
        ‖(1 + y ^ 2) ^ 2 * ((c.a2 : ℂ) + c.b2 * y)‖ := by
        unfold poly
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (|c.a0| + |c.b0|) * r ^ 5 + (|c.a1| + |c.b1|) * r ^ 5 + (|c.a2| + |c.b2|) * r ^ 5 := by gcongr
    _ = c.size * r ^ 5 := by unfold size; ring

/-- The size of the solved coefficients. -/
theorem size_solve_le (q0 q1 q2 : ℂ) : (solve q0 q1 q2).size ≤ 3 * (‖q0‖ + ‖q1‖ + ‖q2‖) := by
  have r0 := Complex.abs_re_le_norm q0
  have i0 := Complex.abs_im_le_norm q0
  have r1 := Complex.abs_re_le_norm q1
  have i1 := Complex.abs_im_le_norm q1
  have r2 := Complex.abs_re_le_norm q2
  have i2 := Complex.abs_im_le_norm q2
  unfold size solve
  simp only
  have e1 : |q1.im / 2| ≤ ‖q1‖ / 2 := by rw [abs_div, abs_two]; linarith
  have e2 : |(q0.im - q1.re) / 2| ≤ (‖q0‖ + ‖q1‖) / 2 := by
    rw [abs_div, abs_two]; linarith [abs_sub q0.im q1.re]
  have e3 : |(q1.im - q2.re) / 8| ≤ (‖q1‖ + ‖q2‖) / 8 := by
    rw [abs_div, show |(8 : ℝ)| = 8 by norm_num]; linarith [abs_sub q1.im q2.re]
  have e4 : |(3 * (q0.im - q1.re) - q2.im) / 8| ≤ (3 * ‖q0‖ + 3 * ‖q1‖ + ‖q2‖) / 8 := by
    rw [abs_div, show |(8 : ℝ)| = 8 by norm_num]
    have := abs_sub (3 * (q0.im - q1.re)) q2.im
    have := abs_sub q0.im q1.re
    rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num] at *
    linarith
  linarith [norm_nonneg q0, norm_nonneg q1, norm_nonneg q2]

end JetCorrector

/-- The correction is bounded on the unit strip, with Gaussian decay along it. -/
theorem norm_jetCorrection_le (L : ℕ) (u : ℝ) {v : ℝ} (v0 : 0 < |v|) (v1 : |v| ≤ 1) (c : JetCorrector) {z : ℂ}
    (strip : |z.im| ≤ 1) :
    ‖jetCorrection L u v c z‖ ≤
      c.size / |v| ^ 5 * (2 + |z.re - u|) ^ (L + 7) * Real.exp (1 - (z.re - u) ^ 2) := by
  set w : ℂ := z - u with hw
  have wre : w.re = z.re - u := by simp [hw]
  have wim : w.im = z.im := by simp [hw]
  set x := z.re - u
  have nw : ‖w‖ ≤ 1 + |x| := by
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ 1 + |x| := by rw [wre, wim]; linarith
  have gauss : ‖Complex.exp (-w ^ 2)‖ ≤ Real.exp (1 - x ^ 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (-w ^ 2).re = w.im ^ 2 - w.re ^ 2 := by simp [pow_two] <;> ring
    rw [this, wre, wim]
    have : z.im ^ 2 ≤ 1 := by nlinarith [abs_nonneg z.im, sq_abs z.im]
    linarith
  have scaled : 1 + ‖w / v‖ ≤ (2 + |x|) / |v| := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ v0, add_mul, div_mul_cancel₀ _ v0.ne']
    nlinarith
  have big : (1 : ℝ) ≤ 2 + |x| := by linarith [abs_nonneg x]
  have poly := c.norm_poly_le (w / v)
  calc ‖jetCorrection L u v c z‖ = ‖Complex.exp (-w ^ 2)‖ * ‖w‖ ^ (L + 2) * ‖c.poly (w / v)‖ := by
        unfold jetCorrection
        rw [norm_mul, norm_mul, norm_pow]
    _ ≤ Real.exp (1 - x ^ 2) * (2 + |x|) ^ (L + 2) * (c.size * ((2 + |x|) / |v|) ^ 5) := by
        gcongr
        · linarith
        · exact poly.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) scaled 5) c.size_nonneg)
    _ = c.size / |v| ^ 5 * (2 + |x|) ^ (L + 7) * Real.exp (1 - x ^ 2) := by
        rw [div_pow]
        field_simp
        ring


private theorem exp_sq_le {v : ℝ} (v1 : |v| ≤ 1) : Real.exp (v ^ 2) ≤ 3 := by
  have : v ^ 2 ≤ 1 := by nlinarith [abs_nonneg v, sq_abs v]
  calc Real.exp (v ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr this
    _ ≤ 3 := Real.exp_one_lt_three.le

private theorem norm_exp_sq (v : ℝ) : ‖Complex.exp ((v : ℂ) ^ 2)‖ = Real.exp (v ^ 2) := by
  rw [Complex.norm_exp, ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem norm_I_mul (v : ℝ) (n : ℕ) : ‖(I * (v : ℂ)) ^ n‖ = |v| ^ n := by
  rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem norm_gaussFactor (L : ℕ) (v : ℝ) : ‖gaussFactor L v‖ = Real.exp (v ^ 2) * |v| ^ (L + 2) := by
  unfold gaussFactor
  rw [norm_mul, norm_exp_sq, norm_I_mul]

theorem pow_le_norm_gaussFactor (L : ℕ) (v : ℝ) : |v| ^ (L + 2) ≤ ‖gaussFactor L v‖ := by
  rw [norm_gaussFactor]
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (sq_nonneg v))

theorem norm_gaussFactor'_le (L : ℕ) {v : ℝ} (v1 : |v| ≤ 1) :
    ‖gaussFactor' L v‖ ≤ 3 * (L + 4) * |v| ^ (L + 1) := by
  have E := exp_sq_le v1
  have E0 := Real.exp_pos (v ^ 2)
  have h0 := abs_nonneg v
  have vv : |v| * |v| ≤ 1 := by nlinarith
  have p1 : |v| * |v| ^ (L + 2) ≤ |v| ^ (L + 1) := by
    calc |v| * |v| ^ (L + 2) = |v| ^ (L + 1) * (|v| * |v|) := by ring
      _ ≤ |v| ^ (L + 1) * 1 := mul_le_mul_of_nonneg_left vv (pow_nonneg h0 _)
      _ = |v| ^ (L + 1) := mul_one _
  have t1 : ‖Complex.exp ((v : ℂ) ^ 2) * (2 * v) * (I * v) ^ (L + 2)‖ ≤ 3 * (2 * |v| ^ (L + 1)) := by
    simp only [norm_mul, norm_exp_sq, norm_I_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    calc Real.exp (v ^ 2) * (2 * |v|) * |v| ^ (L + 2) = Real.exp (v ^ 2) * (2 * (|v| * |v| ^ (L + 2))) := by ring
      _ ≤ 3 * (2 * |v| ^ (L + 1)) := by gcongr
  have t2 : ‖Complex.exp ((v : ℂ) ^ 2) * (((L + 2 : ℕ) : ℂ) * (I * v) ^ (L + 1) * I)‖ ≤
      3 * ((L + 2) * |v| ^ (L + 1)) := by
    simp only [norm_mul, norm_exp_sq, norm_I_mul, Complex.norm_I, Complex.norm_natCast, mul_one]
    push_cast
    gcongr
  unfold gaussFactor'
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 3 * (2 * |v| ^ (L + 1)) + 3 * ((L + 2) * |v| ^ (L + 1)) := add_le_add t1 t2
    _ = 3 * (L + 4) * |v| ^ (L + 1) := by ring

theorem norm_gaussFactor''_le (L : ℕ) {v : ℝ} (v1 : |v| ≤ 1) :
    ‖gaussFactor'' L v‖ ≤ 3 * (6 + 4 * (L + 2) + (L + 2) * (L + 1)) * |v| ^ L := by
  have E := exp_sq_le v1
  have E0 := Real.exp_pos (v ^ 2)
  have h0 := abs_nonneg v
  have vv : |v| * |v| ≤ 1 := by nlinarith
  have q2 : |v| ^ (L + 2) ≤ |v| ^ L := by
    calc |v| ^ (L + 2) = |v| ^ L * (|v| * |v|) := by ring
      _ ≤ |v| ^ L * 1 := mul_le_mul_of_nonneg_left vv (pow_nonneg h0 _)
      _ = |v| ^ L := mul_one _
  have q1 : |v| * |v| ^ (L + 1) ≤ |v| ^ L := by
    calc |v| * |v| ^ (L + 1) = |v| ^ (L + 2) := by ring
      _ ≤ |v| ^ L := q2
  have inner : ‖Complex.exp ((v : ℂ) ^ 2) * (2 * v) * (2 * v) + Complex.exp ((v : ℂ) ^ 2) * 2‖ ≤ 18 := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_exp_sq, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    nlinarith
  have t1 : ‖(Complex.exp ((v : ℂ) ^ 2) * (2 * v) * (2 * v) + Complex.exp ((v : ℂ) ^ 2) * 2) * (I * v) ^ (L + 2)‖ ≤
      18 * |v| ^ L := by
    rw [norm_mul, norm_I_mul]
    exact mul_le_mul inner q2 (pow_nonneg h0 _) (by norm_num)
  have t2 : ‖Complex.exp ((v : ℂ) ^ 2) * (2 * v) * (((L + 2 : ℕ) : ℂ) * (I * v) ^ (L + 1) * I)‖ ≤
      3 * (2 * (L + 2)) * |v| ^ L := by
    simp only [norm_mul, norm_exp_sq, norm_I_mul, Complex.norm_I, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_ofNat, mul_one]
    push_cast
    calc Real.exp (v ^ 2) * (2 * |v|) * ((L + 2) * |v| ^ (L + 1)) =
          Real.exp (v ^ 2) * (2 * (L + 2)) * (|v| * |v| ^ (L + 1)) := by ring
      _ ≤ 3 * (2 * (L + 2)) * |v| ^ L := by gcongr
  have t4 : ‖Complex.exp ((v : ℂ) ^ 2) * (((L + 2 : ℕ) : ℂ) * ((((L + 1 : ℕ) : ℂ) * (I * v) ^ L * I) * I))‖ ≤
      3 * ((L + 2) * (L + 1)) * |v| ^ L := by
    simp only [norm_mul, norm_exp_sq, norm_I_mul, Complex.norm_I, Complex.norm_natCast, mul_one]
    push_cast
    calc Real.exp (v ^ 2) * ((L + 2) * ((L + 1) * |v| ^ L)) = Real.exp (v ^ 2) * ((L + 2) * (L + 1)) * |v| ^ L := by
          ring
      _ ≤ 3 * ((L + 2) * (L + 1)) * |v| ^ L := by gcongr
  unfold gaussFactor''
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (‖(Complex.exp ((v : ℂ) ^ 2) * (2 * v) * (2 * v) + Complex.exp ((v : ℂ) ^ 2) * 2) * (I * v) ^ (L + 2)‖ +
          ‖Complex.exp ((v : ℂ) ^ 2) * (2 * v) * (((L + 2 : ℕ) : ℂ) * (I * v) ^ (L + 1) * I)‖) +
        (‖Complex.exp ((v : ℂ) ^ 2) * (2 * v) * (((L + 2 : ℕ) : ℂ) * (I * v) ^ (L + 1) * I)‖ +
          ‖Complex.exp ((v : ℂ) ^ 2) * (((L + 2 : ℕ) : ℂ) * ((((L + 1 : ℕ) : ℂ) * (I * v) ^ L * I) * I))‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ (18 * |v| ^ L + 3 * (2 * (L + 2)) * |v| ^ L) + (3 * (2 * (L + 2)) * |v| ^ L +
          3 * ((L + 2) * (L + 1)) * |v| ^ L) := by gcongr
    _ = 3 * (6 + 4 * (L + 2) + (L + 2) * (L + 1)) * |v| ^ L := by ring

/-- The constant of the coefficient bound. -/
def jetConstant (L : ℕ) : ℝ :=
  let K1 : ℝ := 3 * (L + 4)
  let K2 : ℝ := 3 * (6 + 4 * (L + 2) + (L + 2) * (L + 1))
  3 * (3 + K1 + K2 + 2 * K1 * (1 + K1))

/-- The coefficients of the correction are of the size of the prescribed jet divided by the Gaussian factor.
Source: `04-calculus.tex:765–786`. -/
theorem size_jetCorrectorFor_le (L : ℕ) {v : ℝ} (v0 : 0 < |v|) (v1 : |v| ≤ 1) (δ0 δ1 δ2 : ℂ) :
    (jetCorrectorFor L v δ0 δ1 δ2).size ≤ jetConstant L * ((‖δ0‖ + ‖δ1‖ + ‖δ2‖) / |v| ^ (L + 2)) := by
  set K1 : ℝ := 3 * (L + 4) with hK1
  set K2 : ℝ := 3 * (6 + 4 * (L + 2) + (L + 2) * (L + 1)) with hK2
  set D := ‖δ0‖ + ‖δ1‖ + ‖δ2‖
  set h := |v|
  set H := h ^ (L + 2) with hH
  have H0 : 0 < H := by positivity
  set G0 := gaussFactor L v
  set G1 := gaussFactor' L v
  set G2 := gaussFactor'' L v
  have g0 : H ≤ ‖G0‖ := pow_le_norm_gaussFactor L v
  have g0pos : 0 < ‖G0‖ := H0.trans_le g0
  have g1 : ‖G1‖ ≤ K1 * h ^ (L + 1) := norm_gaussFactor'_le L v1
  have g2 : ‖G2‖ ≤ K2 * h ^ L := norm_gaussFactor''_le L v1
  have K10 : 0 ≤ K1 := by positivity
  have K20 : 0 ≤ K2 := by positivity
  have hh : h * h ^ (L + 1) = H := by rw [hH, ← pow_succ']
  have hh2 : h ^ 2 * h ^ L = H := by rw [hH, ← pow_add, add_comm]
  have D0 : 0 ≤ D := by positivity
  have h1 : h ≤ 1 := v1
  have h0 : 0 ≤ h := v0.le
  -- the three targets of the solve
  set q0 := δ0 / G0
  set p1 := (δ1 - G1 * q0) / G0
  set p2 := (δ2 - G2 * q0 - 2 * G1 * p1) / G0
  have unfold_q (N : ℂ) : ‖N / G0‖ * ‖G0‖ = ‖N‖ := by rw [norm_div, div_mul_cancel₀ _ g0pos.ne']
  have nq0 : H * ‖q0‖ ≤ D := by
    calc H * ‖q0‖ ≤ ‖G0‖ * ‖q0‖ := mul_le_mul_of_nonneg_right g0 (norm_nonneg _)
      _ = ‖δ0‖ := by rw [mul_comm]; exact unfold_q δ0
      _ ≤ D := by simp only [D]; linarith [norm_nonneg δ1, norm_nonneg δ2]
  have Q1 : ‖-(I * (v : ℂ) * p1)‖ = h * ‖p1‖ := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have Q2 : ‖-((v : ℂ) ^ 2 * p2)‖ = h ^ 2 * ‖p2‖ := by
    rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have np1 : H * (h * ‖p1‖) ≤ (1 + K1) * D := by
    have base : ‖G0‖ * ‖p1‖ ≤ ‖δ1‖ + ‖G1‖ * ‖q0‖ := by
      rw [mul_comm, unfold_q]
      exact (norm_sub_le _ _).trans (by rw [norm_mul])
    have step : h * (‖G1‖ * ‖q0‖) ≤ K1 * (H * ‖q0‖) := by
      calc h * (‖G1‖ * ‖q0‖) ≤ h * (K1 * h ^ (L + 1) * ‖q0‖) := by gcongr
        _ = K1 * ((h * h ^ (L + 1)) * ‖q0‖) := by ring
        _ = K1 * (H * ‖q0‖) := by rw [hh]
    calc H * (h * ‖p1‖) ≤ h * (‖G0‖ * ‖p1‖) := by
          rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g0 (norm_nonneg _)) h0
      _ ≤ h * (‖δ1‖ + ‖G1‖ * ‖q0‖) := mul_le_mul_of_nonneg_left base h0
      _ = h * ‖δ1‖ + h * (‖G1‖ * ‖q0‖) := by ring
      _ ≤ D + K1 * D := by
          have : h * ‖δ1‖ ≤ D := by
            calc h * ‖δ1‖ ≤ 1 * ‖δ1‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
              _ ≤ D := by simp only [D]; linarith [norm_nonneg δ0, norm_nonneg δ2]
          nlinarith
      _ = (1 + K1) * D := by ring
  have np2 : H * (h ^ 2 * ‖p2‖) ≤ (1 + K2 + 2 * K1 * (1 + K1)) * D := by
    have base : ‖G0‖ * ‖p2‖ ≤ ‖δ2‖ + ‖G2‖ * ‖q0‖ + 2 * ‖G1‖ * ‖p1‖ := by
      rw [mul_comm, unfold_q]
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_sub_le _ _).trans (by rw [norm_mul])) ?_
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
    have s1 : h ^ 2 * ‖δ2‖ ≤ D := by
      have : h ^ 2 ≤ 1 := by nlinarith
      calc h ^ 2 * ‖δ2‖ ≤ 1 * ‖δ2‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ ≤ D := by simp only [D]; linarith [norm_nonneg δ0, norm_nonneg δ1]
    have s2 : h ^ 2 * (‖G2‖ * ‖q0‖) ≤ K2 * D := by
      calc h ^ 2 * (‖G2‖ * ‖q0‖) ≤ h ^ 2 * (K2 * h ^ L * ‖q0‖) := by gcongr
        _ = K2 * ((h ^ 2 * h ^ L) * ‖q0‖) := by ring
        _ = K2 * (H * ‖q0‖) := by rw [hh2]
        _ ≤ K2 * D := mul_le_mul_of_nonneg_left nq0 K20
    have s3 : h ^ 2 * (2 * ‖G1‖ * ‖p1‖) ≤ 2 * K1 * ((1 + K1) * D) := by
      calc h ^ 2 * (2 * ‖G1‖ * ‖p1‖) ≤ h ^ 2 * (2 * (K1 * h ^ (L + 1)) * ‖p1‖) := by gcongr
        _ = 2 * K1 * ((h * h ^ (L + 1)) * (h * ‖p1‖)) := by ring
        _ = 2 * K1 * (H * (h * ‖p1‖)) := by rw [hh]
        _ ≤ 2 * K1 * ((1 + K1) * D) := mul_le_mul_of_nonneg_left np1 (by positivity)
    calc H * (h ^ 2 * ‖p2‖) ≤ h ^ 2 * (‖G0‖ * ‖p2‖) := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g0 (norm_nonneg _)) (sq_nonneg h)
      _ ≤ h ^ 2 * (‖δ2‖ + ‖G2‖ * ‖q0‖ + 2 * ‖G1‖ * ‖p1‖) := mul_le_mul_of_nonneg_left base (sq_nonneg h)
      _ = h ^ 2 * ‖δ2‖ + h ^ 2 * (‖G2‖ * ‖q0‖) + h ^ 2 * (2 * ‖G1‖ * ‖p1‖) := by ring
      _ ≤ D + K2 * D + 2 * K1 * ((1 + K1) * D) := by linarith
      _ = (1 + K2 + 2 * K1 * (1 + K1)) * D := by ring
  have total := JetCorrector.size_solve_le q0 (-(I * v * p1)) (-((v : ℂ) ^ 2 * p2))
  rw [Q1, Q2] at total
  have sum : ‖q0‖ + h * ‖p1‖ + h ^ 2 * ‖p2‖ ≤ (3 + K1 + K2 + 2 * K1 * (1 + K1)) * (D / H) := by
    rw [mul_div_assoc', le_div_iff₀ H0]
    have e : (‖q0‖ + h * ‖p1‖ + h ^ 2 * ‖p2‖) * H = H * ‖q0‖ + H * (h * ‖p1‖) + H * (h ^ 2 * ‖p2‖) := by ring
    rw [e]
    nlinarith
  calc (jetCorrectorFor L v δ0 δ1 δ2).size ≤ 3 * (‖q0‖ + h * ‖p1‖ + h ^ 2 * ‖p2‖) := total
    _ ≤ 3 * ((3 + K1 + K2 + 2 * K1 * (1 + K1)) * (D / H)) := by linarith
    _ = jetConstant L * (D / H) := by simp only [jetConstant, hK1, hK2]; ring

#print axioms iteratedDeriv_ofReal_of_differentiable
#print axioms JetCorrector.hasDerivAt_poly'
#print axioms JetCorrector.solve_poly''
#print axioms jetCorrection_jets
#print axioms jetCorrection_star
#print axioms jetCorrection_realJet_eq_zero
#print axioms JetCorrector.size_solve_le
#print axioms norm_jetCorrection_le
#print axioms size_jetCorrectorFor_le

end Hilbert16.CleanRoom
