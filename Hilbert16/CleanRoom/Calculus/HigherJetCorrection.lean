import Mathlib.Analysis.Complex.Liouville
import Hilbert16.Blueprint.Controls
import Hilbert16.CleanRoom.Calculus.VerticalJetCorrection
import Hilbert16.OneRateLayers.PathSupply.Pending.LineJet
/-! # Entire corrections with a prescribed vertical jet of any order

At a complex point `z₀ = u + i v` with `v ≠ 0` an entire function which commutes with conjugation, vanishes to a given
order at the real point `u` and decays like a Gaussian along the real line can have any prescribed vertical jet up to
a given order `K`. It is a Gaussian times a power of `z - u` times the sum of a polynomial centred at `z₀`, multiplied
by a power of `z - z̄₀`, and of its conjugate; the conjugate summand vanishes to the order `K + 1` at `z₀`. The
coefficients of the polynomial solve a triangular system whose diagonal is the value of the factor in front at `z₀`.
Source: `04-calculus.tex:695–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Complex Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

/-- A polynomial of degree at most `K` centred at a point. -/
def centredPoly (K : ℕ) (ρ : ℕ → ℂ) (c z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (K + 1), ρ m * (z - c) ^ m

theorem differentiable_centredPoly (K : ℕ) (ρ : ℕ → ℂ) (c : ℂ) : Differentiable ℂ (centredPoly K ρ c) := by
  unfold centredPoly
  fun_prop

/-- The derivatives of a centred polynomial at its centre are its coefficients times factorials. -/
theorem iteratedDeriv_centredPoly (K : ℕ) (ρ : ℕ → ℂ) (c : ℂ) {i : ℕ} (hi : i ≤ K) :
    iteratedDeriv i (centredPoly K ρ c) c = i.factorial * ρ i := by
  have e : iteratedDeriv i (fun z => (fun w : ℂ => ∑ m ∈ Finset.range (K + 1), ρ m * w ^ m) (z - c)) =
      fun t => iteratedDeriv i (fun w : ℂ => ∑ m ∈ Finset.range (K + 1), ρ m * w ^ m) (t - c) :=
    iteratedDeriv_comp_sub_const i (fun w : ℂ => ∑ m ∈ Finset.range (K + 1), ρ m * w ^ m) c
  show iteratedDeriv i (fun z => (fun w : ℂ => ∑ m ∈ Finset.range (K + 1), ρ m * w ^ m) (z - c)) c = _
  rw [e]
  simp only [sub_self]
  rw [iteratedDeriv_fun_sum (fun m _ => by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  simp [Finset.sum_ite_eq', Finset.mem_range.mpr (Nat.lt_succ_of_le hi), mul_comm]

/-- The coefficients of the triangular solve: the derivatives `E` of the factor in front at the point, and the
prescribed derivatives `δ` of the product. -/
def jetCoeff (E δ : ℕ → ℂ) (k : ℕ) : ℂ :=
  (δ k - ∑ i : Fin k, (k.choose i : ℂ) * (((i : ℕ).factorial : ℂ) * jetCoeff E δ i) * E (k - i)) /
    ((k.factorial : ℂ) * E 0)
termination_by k
decreasing_by exact i.isLt

/-- The Leibniz sums of the coefficients are the prescribed derivatives. -/
theorem jetCoeff_spec (E δ : ℕ → ℂ) (h : E 0 ≠ 0) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * ((i.factorial : ℂ) * jetCoeff E δ i) * E (k - i) = δ k := by
  have hk : jetCoeff E δ k = (δ k - ∑ i : Fin k, (k.choose i : ℂ) * (((i : ℕ).factorial : ℂ) * jetCoeff E δ i) *
      E (k - i)) / ((k.factorial : ℂ) * E 0) := by
    rw [jetCoeff]
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range
    (fun i => (k.choose i : ℂ) * ((i.factorial : ℂ) * jetCoeff E δ i) * E (k - i)) k, hk]
  have f0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
  field_simp
  ring

/-- The higher jet correction at `u` with the height `v`. -/
def higherCorrection (L K : ℕ) (u v : ℝ) (ρ : ℕ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-(z - u) ^ 2) * (z - u) ^ (L + 2) *
    ((z - star ((u : ℂ) + I * v)) ^ (K + 1) * centredPoly K ρ ((u : ℂ) + I * v) z +
      (z - ((u : ℂ) + I * v)) ^ (K + 1) * centredPoly K (fun m => star (ρ m)) (star ((u : ℂ) + I * v)) z)

/-- The factor in front of the polynomial. -/
def higherFactor (L K : ℕ) (u v : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(z - u) ^ 2) * (z - u) ^ (L + 2) * (z - star ((u : ℂ) + I * v)) ^ (K + 1)

theorem differentiable_higherFactor (L K : ℕ) (u v : ℝ) : Differentiable ℂ (higherFactor L K u v) := by
  unfold higherFactor
  fun_prop

theorem differentiable_higherCorrection (L K : ℕ) (u v : ℝ) (ρ : ℕ → ℂ) :
    Differentiable ℂ (higherCorrection L K u v ρ) := by
  have h1 := differentiable_centredPoly K ρ ((u : ℂ) + I * v)
  have h2 := differentiable_centredPoly K (fun m => star (ρ m)) (star ((u : ℂ) + I * v))
  unfold higherCorrection
  fun_prop

theorem higherFactor_ne_zero (L K : ℕ) (u : ℝ) {v : ℝ} (hv : v ≠ 0) :
    higherFactor L K u v ((u : ℂ) + I * v) ≠ 0 := by
  unfold higherFactor
  have a : ((u : ℂ) + I * v) - u = I * v := by ring
  have b : ((u : ℂ) + I * v) - star ((u : ℂ) + I * v) = 2 * I * v := by
    apply Complex.ext <;> simp <;> ring
  have v0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  rw [a, b]
  refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ ?_)) (pow_ne_zero _ ?_)
  · exact mul_ne_zero I_ne_zero v0
  · exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) v0

/-- The complex derivatives of the correction at `z₀` up to the order `K` are those of the polynomial times the
factor in front. -/
theorem iteratedDeriv_higherCorrection (L K : ℕ) (u v : ℝ) (ρ : ℕ → ℂ) {k : ℕ} (hk : k ≤ K) :
    iteratedDeriv k (higherCorrection L K u v ρ) ((u : ℂ) + I * v) =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * ((i.factorial : ℂ) * ρ i) *
        iteratedDeriv (k - i) (higherFactor L K u v) ((u : ℂ) + I * v) := by
  set z₀ : ℂ := (u : ℂ) + I * v
  have hR := differentiable_centredPoly K ρ z₀
  have hE := differentiable_higherFactor L K u v
  let H : ℂ → ℂ := fun z => Complex.exp (-(z - u) ^ 2) * (z - u) ^ (L + 2) *
    centredPoly K (fun m => star (ρ m)) (star z₀) z
  have hH : Differentiable ℂ H := by
    have h2 := differentiable_centredPoly K (fun m => star (ρ m)) (star z₀)
    fun_prop
  have split : higherCorrection L K u v ρ =
      fun z => centredPoly K ρ z₀ z * higherFactor L K u v z + (z - z₀) ^ (K + 1) * H z := by
    funext z
    simp only [higherCorrection, higherFactor, H, z₀]
    ring
  have d₁ : Differentiable ℂ fun z => centredPoly K ρ z₀ z * higherFactor L K u v z := hR.mul hE
  have d₂ : Differentiable ℂ fun z => (z - z₀) ^ (K + 1) * H z := by fun_prop
  have c₁ : ContDiffAt ℂ k (fun z => centredPoly K ρ z₀ z * higherFactor L K u v z) z₀ := d₁.contDiff.contDiffAt
  have c₂ : ContDiffAt ℂ k (fun z => (z - z₀) ^ (K + 1) * H z) z₀ := d₂.contDiff.contDiffAt
  have cR : ContDiffAt ℂ k (centredPoly K ρ z₀) z₀ := hR.contDiff.contDiffAt
  have cE : ContDiffAt ℂ k (higherFactor L K u v) z₀ := hE.contDiff.contDiffAt
  rw [split, iteratedDeriv_fun_add c₁ c₂, iteratedDeriv_pow_mul_eq_zero z₀ k (K + 1) H hH (by omega), add_zero,
    iteratedDeriv_fun_mul cR cE]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [iteratedDeriv_centredPoly K ρ z₀ ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk)]

/-- The coefficients for the prescribed vertical jet `δ` at the height `v`. -/
def higherCoeff (L K : ℕ) (u v : ℝ) (δ : ℕ → ℂ) : ℕ → ℂ :=
  jetCoeff (fun j => iteratedDeriv j (higherFactor L K u v) ((u : ℂ) + I * v)) (fun k => δ k / I ^ k)

/-- The correction has the prescribed vertical jet up to the order `K` at the height `v`.
Source: `04-calculus.tex:729–786`. -/
theorem higherCorrection_jets (L K : ℕ) (u : ℝ) {v : ℝ} (hv : v ≠ 0) (δ : ℕ → ℂ) {k : ℕ} (hk : k ≤ K) :
    realJet k (fun t : ℝ => higherCorrection L K u v (higherCoeff L K u v δ) ((u : ℂ) + I * t)) v = δ k := by
  have line := realJet_comp_line isOpen_univ
    (differentiable_higherCorrection L K u v (higherCoeff L K u v δ)).differentiableOn (u : ℂ) I k v (Set.mem_univ _)
  rw [line, iteratedDeriv_higherCorrection L K u v _ hk]
  have spec := jetCoeff_spec (fun j => iteratedDeriv j (higherFactor L K u v) ((u : ℂ) + I * v))
    (fun k => δ k / I ^ k) (by simpa using higherFactor_ne_zero L K u hv) k
  change ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * ((i.factorial : ℂ) * higherCoeff L K u v δ i) *
    iteratedDeriv (k - i) (higherFactor L K u v) ((u : ℂ) + I * v) = δ k / I ^ k at spec
  rw [spec]
  field_simp [pow_ne_zero k I_ne_zero]

/-- Conjugation of a centred polynomial. -/
theorem centredPoly_star (K : ℕ) (ρ : ℕ → ℂ) (c z : ℂ) :
    centredPoly K ρ c (star z) = star (centredPoly K (fun m => star (ρ m)) (star c) z) := by
  unfold centredPoly
  rw [star_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [star_mul', star_pow, star_sub, star_star, star_star]

/-- The correction commutes with conjugation. -/
theorem higherCorrection_star (L K : ℕ) (u v : ℝ) (ρ : ℕ → ℂ) (z : ℂ) :
    higherCorrection L K u v ρ (star z) = star (higherCorrection L K u v ρ z) := by
  unfold higherCorrection
  set z₀ : ℂ := (u : ℂ) + I * v
  have e : star z - (u : ℂ) = star (z - u) := by simp
  have ex : Complex.exp (-(star (z - (u : ℂ))) ^ 2) = star (Complex.exp (-(z - u) ^ 2)) := by
    rw [show -(star (z - (u : ℂ))) ^ 2 = star (-(z - u) ^ 2) by simp only [star_neg, star_pow]]
    simpa only [starRingEnd_apply] using Complex.exp_conj (-(z - u) ^ 2)
  have p₁ : centredPoly K ρ z₀ (star z) = star (centredPoly K (fun m => star (ρ m)) (star z₀) z) :=
    centredPoly_star K ρ z₀ z
  have p₂ : centredPoly K (fun m => star (ρ m)) (star z₀) (star z) = star (centredPoly K ρ z₀ z) := by
    rw [centredPoly_star]
    simp only [star_star]
  have s₁ : star z - star z₀ = star (z - z₀) := (star_sub z z₀).symm
  have s₂ : star z - z₀ = star (z - star z₀) := by rw [star_sub, star_star]
  rw [e, ex, p₁, p₂, s₁, s₂]
  simp only [star_mul', star_pow, star_add]
  ring

/-- The real jets of the correction at `u` vanish below the order `L + 2`. -/
theorem higherCorrection_realJet_eq_zero (L K : ℕ) (u v : ℝ) (ρ : ℕ → ℂ) {e : ℕ} (low : e ≤ L + 1) :
    realJet e (fun s : ℝ => higherCorrection L K u v ρ s) u = 0 := by
  have bridge := iteratedDeriv_ofReal_of_differentiable (differentiable_higherCorrection L K u v ρ) e
  unfold realJet
  rw [← iteratedDeriv_eq_iterate, bridge]
  set z₀ : ℂ := (u : ℂ) + I * v
  let H : ℂ → ℂ := fun z => Complex.exp (-(z - u) ^ 2) *
    ((z - star z₀) ^ (K + 1) * centredPoly K ρ z₀ z +
      (z - z₀) ^ (K + 1) * centredPoly K (fun m => star (ρ m)) (star z₀) z)
  have form : higherCorrection L K u v ρ = fun z => (z - u) ^ (L + 2) * H z := by
    funext z
    simp only [higherCorrection, H, z₀]
    ring
  have hH : Differentiable ℂ H := by
    have h1 := differentiable_centredPoly K ρ z₀
    have h2 := differentiable_centredPoly K (fun m => star (ρ m)) (star z₀)
    fun_prop
  rw [form]
  exact iteratedDeriv_pow_mul_eq_zero (u : ℂ) e (L + 2) H hH (by omega)

/-- Cauchy bounds of the factor in front at the point, on the unit circle about it. -/
theorem norm_iteratedDeriv_higherFactor_le (L K : ℕ) (u : ℝ) {v : ℝ} (v1 : |v| ≤ 1) (j : ℕ) :
    ‖iteratedDeriv j (higherFactor L K u v) ((u : ℂ) + I * v)‖ ≤
      j.factorial * (Real.exp 4 * 2 ^ (L + 2) * 3 ^ (K + 1)) := by
  set z₀ : ℂ := (u : ℂ) + I * v
  have nv : ‖I * (v : ℂ)‖ = |v| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have conj : z₀ - star z₀ = 2 * I * v := by
    apply Complex.ext <;> simp [z₀] <;> ring
  have sphere : ∀ z ∈ Metric.sphere z₀ 1, ‖higherFactor L K u v z‖ ≤ Real.exp 4 * 2 ^ (L + 2) * 3 ^ (K + 1) := by
    intro z hz
    have d : ‖z - z₀‖ = 1 := mem_sphere_iff_norm.mp hz
    have a : ‖z - u‖ ≤ 2 := by
      have : z - u = (z - z₀) + I * v := by simp only [z₀]; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [d, nv]
      linarith
    have b : ‖z - star z₀‖ ≤ 3 := by
      have : z - star z₀ = (z - z₀) + 2 * (I * v) := by rw [← mul_assoc, ← conj]; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [d, norm_mul, nv, Complex.norm_two]
      linarith
    have g : ‖Complex.exp (-(z - u) ^ 2)‖ ≤ Real.exp 4 := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have h := Complex.re_le_norm (-(z - u) ^ 2)
      rw [norm_neg, norm_pow] at h
      nlinarith [norm_nonneg (z - u)]
    unfold higherFactor
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    gcongr
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j one_pos
    (differentiable_higherFactor L K u v).diffContOnCl sphere
  simpa only [one_pow, div_one] using h

/-- The factor in front at the point is at least a power of the height. -/
theorem pow_le_norm_higherFactor (L K : ℕ) (u : ℝ) {v : ℝ} (v1 : |v| ≤ 1) :
    |v| ^ (L + K + 3) ≤ ‖higherFactor L K u v ((u : ℂ) + I * v)‖ := by
  unfold higherFactor
  have a : ((u : ℂ) + I * v) - u = I * v := by ring
  have b : ((u : ℂ) + I * v) - star ((u : ℂ) + I * v) = 2 * (I * v) := by
    apply Complex.ext <;> simp <;> ring
  have nv : ‖I * (v : ℂ)‖ = |v| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have ex : ‖Complex.exp (-(I * (v : ℂ)) ^ 2)‖ = Real.exp (v ^ 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp [pow_two]
  have n1 : ‖(I * (v : ℂ)) ^ (L + 2)‖ = |v| ^ (L + 2) := by rw [norm_pow, nv]
  have n2 : ‖(2 * (I * (v : ℂ))) ^ (K + 1)‖ = (2 * |v|) ^ (K + 1) := by
    rw [norm_pow, norm_mul, nv, Complex.norm_two]
  rw [a, b, norm_mul, norm_mul, ex, n1, n2]
  have e1 : 1 ≤ Real.exp (v ^ 2) := Real.one_le_exp (sq_nonneg v)
  have v0 := abs_nonneg v
  have two : |v| ^ (K + 1) ≤ (2 * |v|) ^ (K + 1) := pow_le_pow_left₀ v0 (by linarith) _
  calc |v| ^ (L + K + 3) = 1 * |v| ^ (L + 2) * |v| ^ (K + 1) := by ring
    _ ≤ Real.exp (v ^ 2) * |v| ^ (L + 2) * (2 * |v|) ^ (K + 1) := by gcongr

/-- The coefficients of the triangular solve grow at most geometrically, over powers of the diagonal. -/
theorem norm_jetCoeff_le (E δ : ℕ → ℂ) (K : ℕ) {M η D : ℝ} (η0 : 0 < η) (η1 : η ≤ 1) (diagonal : η ≤ ‖E 0‖)
    (bounded : ∀ j, ‖E j‖ ≤ j.factorial * M) (M0 : 0 ≤ M) (D0 : 0 ≤ D) (sizes : ∀ k ≤ K, ‖δ k‖ ≤ D) :
    ∀ k ≤ K, ‖jetCoeff E δ k‖ ≤ D * (1 + K.factorial * K * M) ^ k / η ^ (k + 1) := by
  set Q : ℝ := 1 + K.factorial * K * M with hQ
  have Q1 : 1 ≤ Q := by have : 0 ≤ (K.factorial : ℝ) * K * M := by positivity
                        linarith
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have hρ : jetCoeff E δ k = (δ k - ∑ i : Fin k, (k.choose i : ℂ) * (((i : ℕ).factorial : ℂ) * jetCoeff E δ i) *
      E (k - i)) / ((k.factorial : ℂ) * E 0) := by
    rw [jetCoeff]
  have f1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero
  have E0 : 0 < ‖E 0‖ := η0.trans_le diagonal
  -- each earlier term
  have term (i : Fin k) : ‖(k.choose i : ℂ) * (((i : ℕ).factorial : ℂ) * jetCoeff E δ i) * E (k - i)‖ ≤
      k.factorial * M * (D * Q ^ (k - 1) / η ^ k) := by
    have hi : (i : ℕ) < k := i.isLt
    have prev := ih i hi (by omega)
    have prev' : ‖jetCoeff E δ i‖ ≤ D * Q ^ (k - 1) / η ^ k := by
      refine prev.trans ?_
      have q : Q ^ (i : ℕ) ≤ Q ^ (k - 1) := pow_le_pow_right₀ Q1 (by omega)
      have e : η ^ k ≤ η ^ ((i : ℕ) + 1) := pow_le_pow_of_le_one η0.le η1 (by omega)
      have ηk : 0 < η ^ k := pow_pos η0 k
      calc D * Q ^ (i : ℕ) / η ^ ((i : ℕ) + 1) ≤ D * Q ^ (k - 1) / η ^ ((i : ℕ) + 1) := by gcongr
        _ ≤ D * Q ^ (k - 1) / η ^ k := by gcongr
    have fact : ((k.choose i : ℕ) : ℝ) * ((i : ℕ).factorial : ℝ) * ((k - i).factorial : ℝ) = k.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi.le
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have b := bounded (k - i)
    have r0 := norm_nonneg (jetCoeff E δ i)
    calc ((k.choose i : ℕ) : ℝ) * (((i : ℕ).factorial : ℝ) * ‖jetCoeff E δ i‖) * ‖E (k - i)‖ ≤
          ((k.choose i : ℕ) : ℝ) * (((i : ℕ).factorial : ℝ) * ‖jetCoeff E δ i‖) * ((k - i).factorial * M) := by
          gcongr
      _ = (((k.choose i : ℕ) : ℝ) * ((i : ℕ).factorial : ℝ) * ((k - i).factorial : ℝ)) * M * ‖jetCoeff E δ i‖ := by
          ring
      _ = k.factorial * M * ‖jetCoeff E δ i‖ := by rw [fact]
      _ ≤ k.factorial * M * (D * Q ^ (k - 1) / η ^ k) := by gcongr
  have sum : ‖∑ i : Fin k, (k.choose i : ℂ) * (((i : ℕ).factorial : ℂ) * jetCoeff E δ i) * E (k - i)‖ ≤
      k * (k.factorial * M * (D * Q ^ (k - 1) / η ^ k)) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => term i).trans ?_
    simp
  rw [hρ, norm_div, norm_mul, Complex.norm_natCast]
  have δk := sizes k hk
  have ηk : 0 < η ^ k := pow_pos η0 k
  have ηk1 : η ^ k ≤ 1 := pow_le_one₀ η0.le η1
  have Qk : 1 ≤ Q ^ (k - 1) := one_le_pow₀ Q1
  have num : ‖δ k - ∑ i : Fin k, (k.choose i : ℂ) * (((i : ℕ).factorial : ℂ) * jetCoeff E δ i) * E (k - i)‖ ≤
      D * Q ^ k / η ^ k := by
    refine (norm_sub_le _ _).trans ?_
    by_cases k0 : k = 0
    · subst k0
      simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero, add_zero, pow_zero, div_one, mul_one]
      exact δk
    · have growth : 1 + (k : ℝ) * k.factorial * M * Q ^ (k - 1) ≤ Q ^ k := by
        have kK : (k : ℝ) * k.factorial ≤ K.factorial * K := by
          have h1 : (k : ℝ) ≤ K := by exact_mod_cast hk
          have h2 : (k.factorial : ℝ) ≤ K.factorial := by exact_mod_cast Nat.factorial_le hk
          nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) k.factorial]
        have split : Q ^ k = Q ^ (k - 1) * Q := by
          rw [← pow_succ]
          congr 1
          omega
        rw [split, hQ]
        have : (k : ℝ) * k.factorial * M * Q ^ (k - 1) ≤ K.factorial * K * M * Q ^ (k - 1) := by gcongr
        nlinarith
      have D1 : D ≤ D / η ^ k := le_div_self D0 ηk ηk1
      calc ‖δ k‖ + ‖∑ i : Fin k, (k.choose i : ℂ) * (((i : ℕ).factorial : ℂ) * jetCoeff E δ i) * E (k - i)‖ ≤
            D / η ^ k + k * (k.factorial * M * (D * Q ^ (k - 1) / η ^ k)) := add_le_add (δk.trans D1) sum
        _ = D * (1 + (k : ℝ) * k.factorial * M * Q ^ (k - 1)) / η ^ k := by ring
        _ ≤ D * Q ^ k / η ^ k := by gcongr
  have den : η ≤ (k.factorial : ℝ) * ‖E 0‖ := diagonal.trans (le_mul_of_one_le_left E0.le f1)
  calc ‖δ k - ∑ i : Fin k, (k.choose i : ℂ) * (((i : ℕ).factorial : ℂ) * jetCoeff E δ i) * E (k - i)‖ /
        ((k.factorial : ℝ) * ‖E 0‖) ≤ (D * Q ^ k / η ^ k) / η := by
        gcongr
    _ = D * Q ^ k / η ^ (k + 1) := by rw [pow_succ]; field_simp

/-- A centred polynomial is bounded by the sum of its coefficients times a power. -/
theorem norm_centredPoly_le (K : ℕ) (ρ : ℕ → ℂ) (c z : ℂ) {R : ℝ} (R1 : 1 ≤ R) (near : ‖z - c‖ ≤ R) :
    ‖centredPoly K ρ c z‖ ≤ (∑ m ∈ Finset.range (K + 1), ‖ρ m‖) * R ^ K := by
  unfold centredPoly
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [norm_mul, norm_pow]
  have hm' : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have : ‖z - c‖ ^ m ≤ R ^ K :=
    (pow_le_pow_left₀ (norm_nonneg _) near m).trans (pow_le_pow_right₀ R1 hm')
  gcongr

/-- The power of a linear function is dominated by the exponential with a factorial. -/
theorem pow_le_factorial_mul_exp' {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : x ^ n ≤ n.factorial * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp (x := x) hx n
  have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ f0] at h
  linarith

/-- The correction on the strip of width two, with Gaussian decay of half the rate. -/
theorem norm_higherCorrection_le (L K : ℕ) (u : ℝ) {v : ℝ} (v1 : |v| ≤ 1) (ρ : ℕ → ℂ) {z : ℂ}
    (strip : |z.im| ≤ 2) :
    ‖higherCorrection L K u v ρ z‖ ≤ 2 * (L + 2 * K + 3).factorial * Real.exp 8 *
      (∑ m ∈ Finset.range (K + 1), ‖ρ m‖) * Real.exp (-(z.re - u) ^ 2 / 2) := by
  set z₀ : ℂ := (u : ℂ) + I * v
  set x := z.re - u
  set S := ∑ m ∈ Finset.range (K + 1), ‖ρ m‖
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have S' : ∑ m ∈ Finset.range (K + 1), ‖star (ρ m)‖ = S := by simp [S]
  have ax := abs_nonneg x
  have R1 : (1 : ℝ) ≤ 3 + |x| := by linarith
  have bound (c : ℂ) (hc : |c.im| ≤ 1) (hre : c.re = u) : ‖z - c‖ ≤ 3 + |x| := by
    calc ‖z - c‖ ≤ |(z - c).re| + |(z - c).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 3 + |x| := by
          rw [Complex.sub_re, Complex.sub_im, hre]
          have := abs_sub (z.im) (c.im)
          linarith
  have z0im : |z₀.im| ≤ 1 := by simpa [z₀] using v1
  have z0re : z₀.re = u := by simp [z₀]
  have szim : |(star z₀).im| ≤ 1 := by simpa [z₀] using v1
  have szre : (star z₀).re = u := by simp [z₀]
  have du : ‖z - u‖ ≤ 3 + |x| := bound (u : ℂ) (by simp) (by simp)
  have d₀ : ‖z - z₀‖ ≤ 3 + |x| := bound z₀ z0im z0re
  have d₁ : ‖z - star z₀‖ ≤ 3 + |x| := bound (star z₀) szim szre
  have p₀ := norm_centredPoly_le K ρ z₀ z R1 d₀
  have p₁ := norm_centredPoly_le K (fun m => star (ρ m)) (star z₀) z R1 d₁
  rw [S'] at p₁
  have gauss : ‖Complex.exp (-(z - u) ^ 2)‖ ≤ Real.exp (4 - x ^ 2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (-(z - (u : ℂ)) ^ 2).re = (z - u).im ^ 2 - (z - u).re ^ 2 := by simp [pow_two] <;> ring
    rw [this, show (z - (u : ℂ)).re = x by simp [x], show (z - (u : ℂ)).im = z.im by simp]
    have : z.im ^ 2 ≤ 4 := by nlinarith [abs_nonneg z.im, sq_abs z.im]
    linarith
  have bracket : ‖(z - star z₀) ^ (K + 1) * centredPoly K ρ z₀ z +
      (z - z₀) ^ (K + 1) * centredPoly K (fun m => star (ρ m)) (star z₀) z‖ ≤ 2 * S * (3 + |x|) ^ (2 * K + 1) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have e1 : ‖z - star z₀‖ ^ (K + 1) ≤ (3 + |x|) ^ (K + 1) := pow_le_pow_left₀ (norm_nonneg _) d₁ _
    have e2 : ‖z - z₀‖ ^ (K + 1) ≤ (3 + |x|) ^ (K + 1) := pow_le_pow_left₀ (norm_nonneg _) d₀ _
    have pw : (3 + |x|) ^ (K + 1) * (S * (3 + |x|) ^ K) = S * (3 + |x|) ^ (2 * K + 1) := by ring
    calc ‖z - star z₀‖ ^ (K + 1) * ‖centredPoly K ρ z₀ z‖ +
          ‖z - z₀‖ ^ (K + 1) * ‖centredPoly K (fun m => star (ρ m)) (star z₀) z‖ ≤
          (3 + |x|) ^ (K + 1) * (S * (3 + |x|) ^ K) + (3 + |x|) ^ (K + 1) * (S * (3 + |x|) ^ K) := by
          gcongr
      _ = 2 * S * (3 + |x|) ^ (2 * K + 1) := by rw [pw]; ring
  have tail : (3 + |x|) ^ (L + 2 * K + 3) * Real.exp (4 - x ^ 2) ≤
      (L + 2 * K + 3).factorial * Real.exp 8 * Real.exp (-x ^ 2 / 2) := by
    have p := pow_le_factorial_mul_exp' (show 0 ≤ 3 + |x| by positivity) (L + 2 * K + 3)
    have e : Real.exp (3 + |x|) * Real.exp (4 - x ^ 2) ≤ Real.exp 8 * Real.exp (-x ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    calc (3 + |x|) ^ (L + 2 * K + 3) * Real.exp (4 - x ^ 2) ≤
          ((L + 2 * K + 3).factorial * Real.exp (3 + |x|)) * Real.exp (4 - x ^ 2) := by gcongr
      _ = (L + 2 * K + 3).factorial * (Real.exp (3 + |x|) * Real.exp (4 - x ^ 2)) := by ring
      _ ≤ (L + 2 * K + 3).factorial * (Real.exp 8 * Real.exp (-x ^ 2 / 2)) := by gcongr
      _ = _ := by ring
  unfold higherCorrection
  rw [norm_mul, norm_mul, norm_pow]
  have du' : ‖z - (u : ℂ)‖ ^ (L + 2) ≤ (3 + |x|) ^ (L + 2) := pow_le_pow_left₀ (norm_nonneg _) du _
  calc ‖Complex.exp (-(z - u) ^ 2)‖ * ‖z - (u : ℂ)‖ ^ (L + 2) *
        ‖(z - star z₀) ^ (K + 1) * centredPoly K ρ z₀ z +
          (z - z₀) ^ (K + 1) * centredPoly K (fun m => star (ρ m)) (star z₀) z‖ ≤
        Real.exp (4 - x ^ 2) * (3 + |x|) ^ (L + 2) * (2 * S * (3 + |x|) ^ (2 * K + 1)) := by gcongr
    _ = 2 * S * ((3 + |x|) ^ (L + 2 * K + 3) * Real.exp (4 - x ^ 2)) := by ring
    _ ≤ 2 * S * ((L + 2 * K + 3).factorial * Real.exp 8 * Real.exp (-x ^ 2 / 2)) := by gcongr
    _ = _ := by ring

/-- The Cauchy constant of the factor in front. -/
def higherFactorBound (L K : ℕ) : ℝ := Real.exp 4 * 2 ^ (L + 2) * 3 ^ (K + 1)

/-- The constant of the size of a higher jet correction. -/
def higherConstant (L K : ℕ) : ℝ :=
  2 * (L + 2 * K + 3).factorial * Real.exp 8 * ((K + 1) * (1 + K.factorial * K * higherFactorBound L K) ^ K)

theorem higherConstant_nonneg (L K : ℕ) : 0 ≤ higherConstant L K := by
  unfold higherConstant higherFactorBound
  positivity

/-- The correction with a prescribed vertical jet of size `D` at the height `v` is of the size of `D` over a power of
the height, with Gaussian decay along the strip of width two. Source: `04-calculus.tex:729–786`. -/
theorem norm_higherCorrection_coeff_le (L K : ℕ) (u : ℝ) {v : ℝ} (v0 : 0 < |v|) (v1 : |v| ≤ 1) (δ : ℕ → ℂ) {D : ℝ}
    (D0 : 0 ≤ D) (sizes : ∀ k ≤ K, ‖δ k‖ ≤ D) {z : ℂ} (strip : |z.im| ≤ 2) :
    ‖higherCorrection L K u v (higherCoeff L K u v δ) z‖ ≤
      higherConstant L K * (D / |v| ^ ((L + K + 3) * (K + 1))) * Real.exp (-(z.re - u) ^ 2 / 2) := by
  set η : ℝ := |v| ^ (L + K + 3)
  have η0 : 0 < η := pow_pos v0 _
  have η1 : η ≤ 1 := pow_le_one₀ (abs_nonneg v) v1
  set M := higherFactorBound L K
  have M0 : 0 ≤ M := by unfold M higherFactorBound; positivity
  set Q : ℝ := 1 + K.factorial * K * M
  have Q1 : 1 ≤ Q := by have : 0 ≤ (K.factorial : ℝ) * K * M := by positivity
                        linarith
  have coeff := norm_jetCoeff_le (fun j => iteratedDeriv j (higherFactor L K u v) ((u : ℂ) + I * v))
    (fun k => δ k / I ^ k) K η0 η1 (by simpa [η] using pow_le_norm_higherFactor L K u v1)
    (fun j => norm_iteratedDeriv_higherFactor_le L K u v1 j) M0 D0
    (fun k hk => by rw [norm_div, norm_pow, Complex.norm_I, one_pow, div_one]; exact sizes k hk)
  have each : ∀ m ∈ Finset.range (K + 1), ‖higherCoeff L K u v δ m‖ ≤ D * Q ^ K / η ^ (K + 1) := by
    intro m hm
    have hm' : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine (coeff m hm').trans ?_
    have q : Q ^ m ≤ Q ^ K := pow_le_pow_right₀ Q1 hm'
    have e : η ^ (K + 1) ≤ η ^ (m + 1) := pow_le_pow_of_le_one η0.le η1 (by omega)
    have ηK : 0 < η ^ (K + 1) := pow_pos η0 _
    calc D * Q ^ m / η ^ (m + 1) ≤ D * Q ^ K / η ^ (m + 1) := by gcongr
      _ ≤ D * Q ^ K / η ^ (K + 1) := by gcongr
  have sum : ∑ m ∈ Finset.range (K + 1), ‖higherCoeff L K u v δ m‖ ≤ (K + 1) * (D * Q ^ K / η ^ (K + 1)) := by
    refine (Finset.sum_le_sum each).trans ?_
    simp
  have power : η ^ (K + 1) = |v| ^ ((L + K + 3) * (K + 1)) := by rw [← pow_mul]
  have h := norm_higherCorrection_le L K u v1 (higherCoeff L K u v δ) strip
  have E0 := Real.exp_pos (-(z.re - u) ^ 2 / 2)
  have c0 : 0 ≤ 2 * ((L + 2 * K + 3).factorial : ℝ) * Real.exp 8 := by positivity
  refine h.trans ?_
  calc 2 * ((L + 2 * K + 3).factorial : ℝ) * Real.exp 8 * (∑ m ∈ Finset.range (K + 1), ‖higherCoeff L K u v δ m‖) *
        Real.exp (-(z.re - u) ^ 2 / 2) ≤ 2 * ((L + 2 * K + 3).factorial : ℝ) * Real.exp 8 *
        ((K + 1) * (D * Q ^ K / η ^ (K + 1))) * Real.exp (-(z.re - u) ^ 2 / 2) := by gcongr
    _ = higherConstant L K * (D / |v| ^ ((L + K + 3) * (K + 1))) * Real.exp (-(z.re - u) ^ 2 / 2) := by
        rw [← power]
        unfold higherConstant
        ring

#print axioms iteratedDeriv_centredPoly
#print axioms jetCoeff_spec
#print axioms iteratedDeriv_higherCorrection
#print axioms higherCorrection_jets
#print axioms higherCorrection_star
#print axioms higherCorrection_realJet_eq_zero
#print axioms norm_iteratedDeriv_higherFactor_le
#print axioms pow_le_norm_higherFactor
#print axioms norm_jetCoeff_le
#print axioms norm_higherCorrection_le
#print axioms norm_higherCorrection_coeff_le

end Hilbert16.CleanRoom
