import Hilbert16.AdditivePrimitives.Holomorphy
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
/-!
# Inverting a resonance operator by circle averages

Let `E` be the weighted Euler operator of a diagonal circle action with
integer weights. On a polynomial in an auxiliary logarithm `L` with analytic
coefficients, the operator `E - n + D ∂_L` is inverted, for a fixed integer
frequency `n`, by projecting the resonant frequency `n` and integrating it in
`L` with zero constant, and by a finite Neumann series of the kernel
inverting `E - n` away from that frequency. The inverse is explicit,
preserves analyticity on invariant open sets, has bounds depending only on
the cutoff and on `D`, and acts on jets at fixed points by explicit Fourier
multipliers.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology Real BigOperators

variable {m : ℕ} {U : Set (ComplexSpace m)} {W : Fin m → ℤ}

section Linear

theorem torusIntegral_congr (hinv : TorusInvariant W U) (κ : ℝ → ℂ)
    {f g : ComplexSpace m → ℂ} (hfg : ∀ y ∈ U, f y = g y) {x : ComplexSpace m} (hx : x ∈ U) :
    torusIntegral W κ f x = torusIntegral W κ g x := by
  unfold torusIntegral
  congr 1; funext θ; rw [hfg _ (hinv θ x hx)]

theorem torusIntegral_zero (κ : ℝ → ℂ) :
    torusIntegral W κ (fun _ => (0 : ℂ)) = fun _ => 0 := by
  funext x; simp [torusIntegral]

theorem torusIntegral_const_mul (κ : ℝ → ℂ) (c : ℂ) (f : ComplexSpace m → ℂ)
    (x : ComplexSpace m) :
    torusIntegral W κ (fun y => c * f y) x = c * torusIntegral W κ f x := by
  unfold torusIntegral; rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; ring

theorem torusIntegral_add (hinv : TorusInvariant W U) {κ : ℝ → ℂ} (hκ : Continuous κ)
    {f g : ComplexSpace m → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    {x : ComplexSpace m} (hx : x ∈ U) :
    torusIntegral W κ (fun y => f y + g y) x = torusIntegral W κ f x + torusIntegral W κ g x := by
  unfold torusIntegral
  rw [← intervalIntegral.integral_add (intervalIntegrable_orbit hinv hκ hf hx 0 1)
    (intervalIntegrable_orbit hinv hκ hg hx 0 1)]
  congr 1; funext θ; ring

theorem torusIntegral_sub (hinv : TorusInvariant W U) {κ : ℝ → ℂ} (hκ : Continuous κ)
    {f g : ComplexSpace m → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    {x : ComplexSpace m} (hx : x ∈ U) :
    torusIntegral W κ (fun y => f y - g y) x = torusIntegral W κ f x - torusIntegral W κ g x := by
  unfold torusIntegral
  rw [← intervalIntegral.integral_sub (intervalIntegrable_orbit hinv hκ hf hx 0 1)
    (intervalIntegrable_orbit hinv hκ hg hx 0 1)]
  congr 1; funext θ; ring

variable (W) in
/-- Iterated averages. -/
def torusIter (κ : ℝ → ℂ) : ℕ → (ComplexSpace m → ℂ) → (ComplexSpace m → ℂ)
  | 0, f => f
  | k + 1, f => torusIter κ k (torusIntegral W κ f)

@[simp] theorem torusIter_zero' (κ : ℝ → ℂ) (f : ComplexSpace m → ℂ) :
    torusIter W κ 0 f = f := rfl

theorem torusIter_succ (κ : ℝ → ℂ) (k : ℕ) (f : ComplexSpace m → ℂ) :
    torusIter W κ (k + 1) f = torusIter W κ k (torusIntegral W κ f) := rfl

theorem torusIter_succ' (κ : ℝ → ℂ) : ∀ (k : ℕ) (f : ComplexSpace m → ℂ),
    torusIter W κ (k + 1) f = torusIntegral W κ (torusIter W κ k f)
  | 0, _ => rfl
  | k + 1, f => by
    rw [torusIter_succ, torusIter_succ' κ k, torusIter_succ]

theorem analyticOnNhd_torusIter (hU : IsOpen U) (hinv : TorusInvariant W U) {κ : ℝ → ℂ}
    (hκ : Continuous κ) : ∀ (k : ℕ) {f : ComplexSpace m → ℂ}, AnalyticOnNhd ℂ f U →
      AnalyticOnNhd ℂ (torusIter W κ k f) U
  | 0, _, hf => hf
  | k + 1, f, hf => by
    rw [torusIter_succ]
    exact analyticOnNhd_torusIter hU hinv hκ k (analyticOnNhd_torusIntegral hU hinv hκ hf)

theorem torusIter_congr (hinv : TorusInvariant W U) (κ : ℝ → ℂ) :
    ∀ (k : ℕ) {f g : ComplexSpace m → ℂ}, (∀ y ∈ U, f y = g y) →
      ∀ x ∈ U, torusIter W κ k f x = torusIter W κ k g x
  | 0, _, _, hfg, x, hx => hfg x hx
  | k + 1, f, g, hfg, x, hx => by
    rw [torusIter_succ, torusIter_succ]
    exact torusIter_congr hinv κ k (fun y hy => torusIntegral_congr hinv κ hfg hy) x hx

theorem torusIter_zero (κ : ℝ → ℂ) :
    ∀ k : ℕ, torusIter W κ k (fun _ => (0 : ℂ)) = fun _ => 0
  | 0 => rfl
  | k + 1 => by
    rw [torusIter_succ, torusIntegral_zero]
    exact torusIter_zero κ k

theorem torusIter_const_mul (κ : ℝ → ℂ) (c : ℂ) :
    ∀ (k : ℕ) (f : ComplexSpace m → ℂ),
      torusIter W κ k (fun y => c * f y) = fun y => c * torusIter W κ k f y
  | 0, _ => rfl
  | k + 1, f => by
    rw [torusIter_succ, torusIter_succ]
    have : torusIntegral W κ (fun y => c * f y) = fun y => c * torusIntegral W κ f y := by
      funext y; exact torusIntegral_const_mul κ c f y
    rw [this]
    exact torusIter_const_mul κ c k _

theorem torusIter_sub (hU : IsOpen U) (hinv : TorusInvariant W U) {κ : ℝ → ℂ}
    (hκ : Continuous κ) : ∀ (k : ℕ) {f g : ComplexSpace m → ℂ}, AnalyticOnNhd ℂ f U →
      AnalyticOnNhd ℂ g U → ∀ x ∈ U,
        torusIter W κ k (fun y => f y - g y) x = torusIter W κ k f x - torusIter W κ k g x
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, f, g, hf, hg, x, hx => by
    rw [torusIter_succ, torusIter_succ, torusIter_succ]
    have h1 : ∀ y ∈ U, torusIntegral W κ (fun y => f y - g y) y =
        torusIntegral W κ f y - torusIntegral W κ g y :=
      fun y hy => torusIntegral_sub hinv hκ hf.continuousOn hg.continuousOn hy
    rw [torusIter_congr hinv κ k h1 x hx]
    exact torusIter_sub hU hinv hκ k (analyticOnNhd_torusIntegral hU hinv hκ hf)
      (analyticOnNhd_torusIntegral hU hinv hκ hg) x hx

theorem torusIter_add (hU : IsOpen U) (hinv : TorusInvariant W U) {κ : ℝ → ℂ}
    (hκ : Continuous κ) : ∀ (k : ℕ) {f g : ComplexSpace m → ℂ}, AnalyticOnNhd ℂ f U →
      AnalyticOnNhd ℂ g U → ∀ x ∈ U,
        torusIter W κ k (fun y => f y + g y) x = torusIter W κ k f x + torusIter W κ k g x
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, f, g, hf, hg, x, hx => by
    rw [torusIter_succ, torusIter_succ, torusIter_succ]
    have h1 : ∀ y ∈ U, torusIntegral W κ (fun y => f y + g y) y =
        torusIntegral W κ f y + torusIntegral W κ g y :=
      fun y hy => torusIntegral_add hinv hκ hf.continuousOn hg.continuousOn hy
    rw [torusIter_congr hinv κ k h1 x hx]
    exact torusIter_add hU hinv hκ k (analyticOnNhd_torusIntegral hU hinv hκ hf)
      (analyticOnNhd_torusIntegral hU hinv hκ hg) x hx

/-- Bounds for iterated averages. -/
theorem norm_torusIter_le (hinv : TorusInvariant W U) {κ : ℝ → ℂ} {Kκ : ℝ} (hK : 0 ≤ Kκ)
    (hκ : ∀ θ ∈ Icc (0 : ℝ) 1, ‖κ θ‖ ≤ Kκ) : ∀ (k : ℕ) {f : ComplexSpace m → ℂ} {M : ℝ},
      0 ≤ M → (∀ y ∈ U, ‖f y‖ ≤ M) → ∀ x ∈ U, ‖torusIter W κ k f x‖ ≤ Kκ ^ k * M
  | 0, _, _, _, hM, x, hx => by simpa using hM x hx
  | k + 1, f, M, hM0, hM, x, hx => by
    rw [torusIter_succ]
    have h := norm_torusIter_le hinv hK hκ k (f := torusIntegral W κ f) (M := Kκ * M)
      (mul_nonneg hK hM0) (fun y hy => norm_torusIntegral_le hinv hκ hM hy) x hx
    calc _ ≤ Kκ ^ k * (Kκ * M) := h
      _ = Kκ ^ (k + 1) * M := by ring

end Linear

section EulerLinear

variable (W)

theorem coordDeriv_add {f g : ComplexSpace m → ℂ} {x : ComplexSpace m}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) (i : Fin m) :
    coordDeriv i (fun y => f y + g y) x = coordDeriv i f x + coordDeriv i g x := by
  unfold coordDeriv
  rw [fderiv_fun_add hf hg]; rfl

theorem coordDeriv_const_mul {f : ComplexSpace m → ℂ} {x : ComplexSpace m}
    (hf : DifferentiableAt ℂ f x) (c : ℂ) (i : Fin m) :
    coordDeriv i (fun y => c * f y) x = c * coordDeriv i f x := by
  unfold coordDeriv
  rw [fderiv_const_mul hf]; rfl

theorem coordDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → ComplexSpace m → ℂ}
    {x : ComplexSpace m} (hf : ∀ a ∈ s, DifferentiableAt ℂ (f a) x) (i : Fin m) :
    coordDeriv i (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, coordDeriv i (f a) x := by
  unfold coordDeriv
  rw [fderiv_fun_sum hf]
  simp

theorem torusEuler_add {f g : ComplexSpace m → ℂ} {x : ComplexSpace m}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    torusEuler W (fun y => f y + g y) x = torusEuler W f x + torusEuler W g x := by
  unfold torusEuler
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDeriv_add hf hg]; ring

theorem torusEuler_const_mul {f : ComplexSpace m → ℂ} {x : ComplexSpace m}
    (hf : DifferentiableAt ℂ f x) (c : ℂ) :
    torusEuler W (fun y => c * f y) x = c * torusEuler W f x := by
  unfold torusEuler
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDeriv_const_mul hf]; ring

theorem torusEuler_sum {ι : Type*} (s : Finset ι) {f : ι → ComplexSpace m → ℂ}
    {x : ComplexSpace m} (hf : ∀ a ∈ s, DifferentiableAt ℂ (f a) x) :
    torusEuler W (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, torusEuler W (f a) x := by
  unfold torusEuler
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDeriv_sum s hf, Finset.mul_sum]

theorem torusEuler_congr {f g : ComplexSpace m → ℂ} (hU : IsOpen U)
    (hfg : ∀ y ∈ U, f y = g y) {x : ComplexSpace m} (hx : x ∈ U) :
    torusEuler W f x = torusEuler W g x := by
  have heq : f =ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy using hfg y hy
  unfold torusEuler coordDeriv
  rw [heq.fderiv_eq]

end EulerLinear

section Iterates

theorem torusEuler_torusIter (hU : IsOpen U) (hinv : TorusInvariant W U) {κ : ℝ → ℂ}
    (hκ : Continuous κ) : ∀ (k : ℕ) {h : ComplexSpace m → ℂ}, AnalyticOnNhd ℂ h U →
      ∀ x ∈ U, torusEuler W (torusIter W κ k h) x = torusIter W κ k (torusEuler W h) x
  | 0, _, _, _, _ => rfl
  | k + 1, h, hh, x, hx => by
    rw [torusIter_succ, torusIter_succ]
    rw [torusEuler_torusIter hU hinv hκ k (analyticOnNhd_torusIntegral hU hinv hκ hh) x hx]
    exact torusIter_congr hinv κ k
      (fun y hy => torusEuler_torusIntegral hU hinv hκ hh hy) x hx

/-- The resonance operator on iterated inverse kernels. -/
theorem resonance_torusIter_inv (hU : IsOpen U) (hinv : TorusInvariant W U) (D : ℕ) (n : ℤ)
    {g : ComplexSpace m → ℂ} (hg : AnalyticOnNhd ℂ g U) (k : ℕ) {x : ComplexSpace m}
    (hx : x ∈ U) :
    torusEuler W (torusIter W (invKernel D n) (k + 1) g) x -
        (n : ℂ) * torusIter W (invKernel D n) (k + 1) g x =
      (D : ℂ) * (torusIter W (invKernel D n) k g x -
        if k = 0 then torusIntegral W (projKernel n) g x else 0) := by
  have hκ := continuous_invKernel D n
  have hIg := analyticOnNhd_torusIntegral hU hinv hκ hg
  have hPg := analyticOnNhd_torusIntegral hU hinv (continuous_projKernel n) hg
  have hsucc : torusIter W (invKernel D n) (k + 1) g =
      torusIter W (invKernel D n) k (torusIntegral W (invKernel D n) g) := by
    rw [torusIter_succ]
  rw [hsucc, torusEuler_torusIter hU hinv hκ k hIg x hx]
  -- the Euler operator on one inverse kernel
  have h1 : ∀ y ∈ U, torusEuler W (torusIntegral W (invKernel D n) g) y =
      (fun y => (D : ℂ) * (g y - torusIntegral W (projKernel n) g y) +
        (n : ℂ) * torusIntegral W (invKernel D n) g y) y :=
    fun y hy => torusEuler_inv hU hinv D n hg hy
  rw [torusIter_congr hinv _ k h1 x hx]
  have ha1 : AnalyticOnNhd ℂ (fun y => (D : ℂ) * (g y - torusIntegral W (projKernel n) g y)) U :=
    analyticOnNhd_const.mul (hg.sub hPg)
  have ha2 : AnalyticOnNhd ℂ (fun y => (n : ℂ) * torusIntegral W (invKernel D n) g y) U :=
    analyticOnNhd_const.mul hIg
  rw [torusIter_add hU hinv hκ k ha1 ha2 x hx, torusIter_const_mul, torusIter_const_mul]
  simp only
  rw [torusIter_sub hU hinv hκ k hg hPg x hx]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [torusIter]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hzero : torusIter W (invKernel D n) (k' + 1) (torusIntegral W (projKernel n) g) x = 0 := by
      rw [torusIter_succ]
      have h2 : ∀ y ∈ U, torusIntegral W (invKernel D n) (torusIntegral W (projKernel n) g) y =
          (fun _ => (0 : ℂ)) y :=
        fun y hy => torusIntegral_inv_proj hinv D n hg.continuousOn hy
      rw [torusIter_congr hinv _ k' h2 x hx, torusIter_zero]
    rw [hzero]
    simp

end Iterates

section Step

/-- `(l + k)! / l!`, the coefficient of `∂_L^k` on the `l`-th coefficient. -/
def descRatio (l k : ℕ) : ℂ := ((l + k).factorial : ℂ) / (l.factorial : ℂ)

theorem descRatio_zero (l : ℕ) : descRatio l 0 = 1 := by
  simp [descRatio, Nat.factorial_ne_zero]

theorem succ_mul_descRatio (l k : ℕ) :
    ((l + 1 : ℕ) : ℂ) * descRatio (l + 1) k = descRatio l (k + 1) := by
  unfold descRatio
  rw [show l + 1 + k = l + (k + 1) by ring, Nat.factorial_succ l]
  have h1 : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  have h2 : ((l + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  push_cast
  field_simp

theorem descRatio_eq_descFactorial (l k : ℕ) :
    descRatio l k = (((l + k).descFactorial k : ℕ) : ℂ) := by
  unfold descRatio
  have h := Nat.factorial_mul_descFactorial (show k ≤ l + k by omega)
  rw [show l + k - k = l by omega] at h
  have h1 : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  rw [div_eq_iff h1, ← h]
  push_cast; ring

variable (W) in
/-- The explicit inverse of `E - n + D ∂_L` on the `l`-th logarithmic coefficient,
with cutoff `L` for the Neumann series. -/
def stepFn (D L : ℕ) (n : ℤ) (F : ℕ → ComplexSpace m → ℂ) (l : ℕ) (x : ComplexSpace m) : ℂ :=
  (if l = 0 then 0 else torusIntegral W (projKernel n) (F (l - 1)) x / (l : ℂ)) +
    ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l k *
      torusIter W (invKernel D n) (k + 1) (F (l + k)) x

theorem analyticOnNhd_stepFn (hU : IsOpen U) (hinv : TorusInvariant W U) (D L : ℕ) (n : ℤ)
    {F : ℕ → ComplexSpace m → ℂ} (hF : ∀ l, AnalyticOnNhd ℂ (F l) U) (l : ℕ) :
    AnalyticOnNhd ℂ (stepFn W D L n F l) U := by
  unfold stepFn
  refine AnalyticOnNhd.add ?_ ?_
  · split_ifs
    · exact analyticOnNhd_const
    · exact (analyticOnNhd_torusIntegral hU hinv (continuous_projKernel n) (hF _)).div_const
  · intro x hx
    refine Finset.analyticAt_fun_sum _ fun k _ => ?_
    exact analyticAt_const.mul
      (analyticOnNhd_torusIter hU hinv (continuous_invKernel D n) (k + 1) (hF _) x hx)

theorem stepFn_eq_zero (D L : ℕ) (n : ℤ) {F : ℕ → ComplexSpace m → ℂ} {d : ℕ}
    (hvan : ∀ l, d < l → F l = fun _ => 0) {l : ℕ} (hl : d + 1 < l) :
    stepFn W D L n F l = fun _ => 0 := by
  funext x
  unfold stepFn
  rw [if_neg (by omega), hvan (l - 1) (by omega), torusIntegral_zero]
  simp only [zero_div, zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hvan (l + k) (by omega), torusIter_zero]
  simp

/-- The step solves the resonance equation, in the scaled form
`E B_l - n B_l + D (l + 1) B_{l+1} = D F_l`. -/
theorem stepFn_equation (hU : IsOpen U) (hinv : TorusInvariant W U) (D L : ℕ) (n : ℤ)
    {F : ℕ → ComplexSpace m → ℂ} (hF : ∀ l, AnalyticOnNhd ℂ (F l) U)
    (hvan : ∀ l, L < l → F l = fun _ => 0) (l : ℕ) {x : ComplexSpace m} (hx : x ∈ U) :
    torusEuler W (stepFn W D L n F l) x - (n : ℂ) * stepFn W D L n F l x +
        (D : ℂ) * ((l + 1 : ℕ) : ℂ) * stepFn W D L n F (l + 1) x = (D : ℂ) * F l x := by
  have hκ := continuous_invKernel D n
  have hP : ∀ l', AnalyticOnNhd ℂ (torusIntegral W (projKernel n) (F l')) U :=
    fun l' => analyticOnNhd_torusIntegral hU hinv (continuous_projKernel n) (hF l')
  have hI : ∀ k l', AnalyticOnNhd ℂ (torusIter W (invKernel D n) k (F l')) U :=
    fun k l' => analyticOnNhd_torusIter hU hinv hκ k (hF l')
  -- the Euler operator on the step
  have hfirst : AnalyticOnNhd ℂ (fun y => if l = 0 then (0 : ℂ) else
      torusIntegral W (projKernel n) (F (l - 1)) y / (l : ℂ)) U := by
    split_ifs
    · exact analyticOnNhd_const
    · exact (hP _).div_const
  have hE1 : torusEuler W (fun y => if l = 0 then (0 : ℂ) else
      torusIntegral W (projKernel n) (F (l - 1)) y / (l : ℂ)) x =
      (n : ℂ) * (if l = 0 then (0 : ℂ) else
        torusIntegral W (projKernel n) (F (l - 1)) x / (l : ℂ)) := by
    split_ifs
    · simp [torusEuler, coordDeriv]
    · have : (fun y => torusIntegral W (projKernel n) (F (l - 1)) y / (l : ℂ)) =
          fun y => (l : ℂ)⁻¹ * torusIntegral W (projKernel n) (F (l - 1)) y := by
        funext y; ring
      rw [this, torusEuler_const_mul W ((hP _) x hx).differentiableAt,
        torusEuler_proj hU hinv n (hF _) hx]
      ring
  have hE2 : torusEuler W (fun y => ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l k *
      torusIter W (invKernel D n) (k + 1) (F (l + k)) y) x =
      ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l k *
        ((n : ℂ) * torusIter W (invKernel D n) (k + 1) (F (l + k)) x +
          (D : ℂ) * (torusIter W (invKernel D n) k (F (l + k)) x -
            if k = 0 then torusIntegral W (projKernel n) (F (l + k)) x else 0)) := by
    rw [torusEuler_sum W _ (f := fun k y => (-1 : ℂ) ^ k * descRatio l k *
      torusIter W (invKernel D n) (k + 1) (F (l + k)) y) (fun k _ =>
      (analyticAt_const.mul ((hI (k + 1) (l + k)) x hx)).differentiableAt)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [torusEuler_const_mul W ((hI (k + 1) (l + k)) x hx).differentiableAt]
    have := resonance_torusIter_inv hU hinv D n (hF (l + k)) k hx
    rw [← this]; ring
  have hstep : stepFn W D L n F l = fun y => (if l = 0 then (0 : ℂ) else
      torusIntegral W (projKernel n) (F (l - 1)) y / (l : ℂ)) +
      ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l k *
        torusIter W (invKernel D n) (k + 1) (F (l + k)) y := rfl
  rw [hstep, torusEuler_add W (hfirst x hx).differentiableAt
    ((by
      intro y hy
      exact Finset.analyticAt_fun_sum _ fun k _ =>
        analyticAt_const.mul ((hI (k + 1) (l + k)) y hy) :
      AnalyticOnNhd ℂ (fun y => ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l k *
        torusIter W (invKernel D n) (k + 1) (F (l + k)) y) U) x hx).differentiableAt,
    hE1, hE2]
  -- the next coefficient
  have hnext : (D : ℂ) * ((l + 1 : ℕ) : ℂ) * stepFn W D L n F (l + 1) x =
      (D : ℂ) * torusIntegral W (projKernel n) (F l) x +
        (D : ℂ) * ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l (k + 1) *
          torusIter W (invKernel D n) (k + 1) (F (l + (k + 1))) x := by
    unfold stepFn
    rw [if_neg (Nat.succ_ne_zero l), Nat.add_sub_cancel, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hl1 : ((l + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
    congr 1
    · field_simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← succ_mul_descRatio, show l + 1 + k = l + (k + 1) by ring]
      ring
  rw [hnext]
  -- telescoping
  set T : ℕ → ℂ := fun k => (-1 : ℂ) ^ k * descRatio l k *
    torusIter W (invKernel D n) k (F (l + k)) x with hT
  have htel : ∑ k ∈ Finset.range (L + 1), (T k - T (k + 1)) = T 0 - T (L + 1) :=
    Finset.sum_range_sub' T (L + 1)
  have hT0 : T 0 = F l x := by simp [hT, descRatio_zero, torusIter]
  have hTL : T (L + 1) = 0 := by
    simp only [hT]
    rw [hvan (l + (L + 1)) (by omega), torusIter_zero]
    simp
  have hsplit : ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l k *
        ((n : ℂ) * torusIter W (invKernel D n) (k + 1) (F (l + k)) x +
          (D : ℂ) * (torusIter W (invKernel D n) k (F (l + k)) x -
            if k = 0 then torusIntegral W (projKernel n) (F (l + k)) x else 0)) =
      (n : ℂ) * ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l k *
          torusIter W (invKernel D n) (k + 1) (F (l + k)) x +
        (D : ℂ) * ∑ k ∈ Finset.range (L + 1), T k -
        (D : ℂ) * torusIntegral W (projKernel n) (F l) x := by
    have hsingle : (D : ℂ) * torusIntegral W (projKernel n) (F l) x =
        ∑ k ∈ Finset.range (L + 1), (D : ℂ) * ((-1 : ℂ) ^ k * descRatio l k *
          (if k = 0 then torusIntegral W (projKernel n) (F (l + k)) x else 0)) := by
      rw [Finset.sum_eq_single 0]
      · simp [descRatio_zero]
      · intro k _ hk; simp [hk]
      · intro h; simp at h
    rw [hsingle, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hT]
    ring
  rw [hsplit]
  have hneg : (D : ℂ) * ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l (k + 1) *
      torusIter W (invKernel D n) (k + 1) (F (l + (k + 1))) x =
      -((D : ℂ) * ∑ k ∈ Finset.range (L + 1), T (k + 1)) := by
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hT, pow_succ]
    ring
  rw [hneg]
  have hfin : ∑ k ∈ Finset.range (L + 1), T k - ∑ k ∈ Finset.range (L + 1), T (k + 1) = F l x := by
    rw [← Finset.sum_sub_distrib, htel, hT0, hTL, sub_zero]
  have hfirstval : (if l = 0 then (0 : ℂ) else
      torusIntegral W (projKernel n) (F (l - 1)) x / (l : ℂ)) =
      stepFn W D L n F l x - ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l k *
        torusIter W (invKernel D n) (k + 1) (F (l + k)) x := by
    unfold stepFn; ring
  linear_combination (D : ℂ) * hfin

/-- Bounds for the step, depending only on the cutoff and `D`. -/
def stepConstant (D L : ℕ) : ℝ :=
  1 + (L + 1 : ℕ) * ((2 * L + 1).factorial : ℝ) * (π * D + 1) ^ (L + 1)

theorem one_le_stepConstant (D L : ℕ) : 1 ≤ stepConstant D L := by
  unfold stepConstant
  have : 0 ≤ (π * D + 1) := by positivity
  have : 0 ≤ ((L + 1 : ℕ) : ℝ) * ((2 * L + 1).factorial : ℝ) * (π * D + 1) ^ (L + 1) := by
    positivity
  linarith

theorem norm_stepFn_le (hinv : TorusInvariant W U) (D L : ℕ) (n : ℤ)
    {F : ℕ → ComplexSpace m → ℂ} {Φ : ℝ} (hΦ : 0 ≤ Φ) (hF : ∀ l, ∀ y ∈ U, ‖F l y‖ ≤ Φ)
    {l : ℕ} (hl : l ≤ L + 1) {x : ComplexSpace m} (hx : x ∈ U) :
    ‖stepFn W D L n F l x‖ ≤ stepConstant D L * Φ := by
  unfold stepFn stepConstant
  have hπD : 0 ≤ π * D := by positivity
  have h1 : ‖(if l = 0 then (0 : ℂ) else torusIntegral W (projKernel n) (F (l - 1)) x / (l : ℂ))‖
      ≤ Φ := by
    split_ifs with hl0
    · simpa using hΦ
    · rw [norm_div, Complex.norm_natCast]
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl0
      have hb : ‖torusIntegral W (projKernel n) (F (l - 1)) x‖ ≤ 1 * Φ :=
        norm_torusIntegral_le hinv (fun θ _ => norm_projKernel_le n θ) (hF _) hx
      rw [div_le_iff₀ (by linarith)]
      nlinarith
  have h2 : ∀ k ∈ Finset.range (L + 1), ‖(-1 : ℂ) ^ k * descRatio l k *
      torusIter W (invKernel D n) (k + 1) (F (l + k)) x‖ ≤
        ((2 * L + 1).factorial : ℝ) * ((π * D + 1) ^ (L + 1) * Φ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hd : ‖descRatio l k‖ ≤ ((2 * L + 1).factorial : ℝ) := by
      rw [descRatio_eq_descFactorial, Complex.norm_natCast]
      have hf := Nat.factorial_mul_descFactorial (show k ≤ l + k by omega)
      have h0 : (l + k).descFactorial k ≤ (l + k).factorial := by
        rw [← hf]; exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      have : (l + k).descFactorial k ≤ (2 * L + 1).factorial :=
        h0.trans (Nat.factorial_le (by omega))
      exact_mod_cast this
    have hi : ‖torusIter W (invKernel D n) (k + 1) (F (l + k)) x‖ ≤ (π * D) ^ (k + 1) * Φ :=
      norm_torusIter_le hinv hπD (fun θ hθ => norm_invKernel_le D n hθ) (k + 1) hΦ (hF _) x hx
    have hp : (π * D) ^ (k + 1) ≤ (π * D + 1) ^ (L + 1) := by
      calc (π * D) ^ (k + 1) ≤ (π * D + 1) ^ (k + 1) := by gcongr; linarith
        _ ≤ (π * D + 1) ^ (L + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc ‖descRatio l k‖ * ‖torusIter W (invKernel D n) (k + 1) (F (l + k)) x‖
        ≤ ((2 * L + 1).factorial : ℝ) * ((π * D) ^ (k + 1) * Φ) := by
          gcongr
      _ ≤ ((2 * L + 1).factorial : ℝ) * ((π * D + 1) ^ (L + 1) * Φ) := by
          gcongr
  calc _ ≤ ‖(if l = 0 then (0 : ℂ) else torusIntegral W (projKernel n) (F (l - 1)) x / (l : ℂ))‖ +
        ‖∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l k *
          torusIter W (invKernel D n) (k + 1) (F (l + k)) x‖ := norm_add_le _ _
    _ ≤ Φ + ∑ k ∈ Finset.range (L + 1),
          ((2 * L + 1).factorial : ℝ) * ((π * D + 1) ^ (L + 1) * Φ) :=
        add_le_add h1 ((norm_sum_le _ _).trans (Finset.sum_le_sum h2))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end Step

section Jets

theorem complexProfileJet_zero_fun : ∀ (word : List (Fin m)),
    Elimination.complexProfileJet word (fun _ : ComplexSpace m => (0 : ℂ)) = fun _ => 0
  | [] => rfl
  | i :: word => by
    rw [complexProfileJet_cons, complexProfileJet_zero_fun word]
    funext x; simp [coordDeriv]

theorem complexProfileJet_sum (hU : IsOpen U) {ι : Type*} (s : Finset ι)
    {f : ι → ComplexSpace m → ℂ} (hf : ∀ a ∈ s, AnalyticOnNhd ℂ (f a) U)
    (word : List (Fin m)) {x : ComplexSpace m} (hx : x ∈ U) :
    Elimination.complexProfileJet word (fun y => ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, Elimination.complexProfileJet word (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [complexProfileJet_zero_fun]
  | insert a s ha ih =>
    have hfa : AnalyticOnNhd ℂ (f a) U := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, AnalyticOnNhd ℂ (f b) U := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hsum : AnalyticOnNhd ℂ (fun y => ∑ b ∈ s, f b y) U := by
      intro y hy; exact Finset.analyticAt_fun_sum _ fun b hb => hfs b hb y hy
    simp_rw [Finset.sum_insert ha]
    rw [show (fun y => f a y + ∑ b ∈ s, f b y) = f a + fun y => ∑ b ∈ s, f b y from rfl,
      complexProfileJet_add hU hfa hsum word x hx, ih hfs]

theorem torusIntegral_fixed (κ : ℝ → ℂ) (g : ComplexSpace m → ℂ) {x₀ : ComplexSpace m}
    (hfix : ∀ θ, torusAct W θ x₀ = x₀) :
    torusIntegral W κ g x₀ = (∫ θ in (0 : ℝ)..1, κ θ) * g x₀ := by
  unfold torusIntegral; simp_rw [hfix]; rw [intervalIntegral.integral_mul_const]

theorem jet_torusIntegral_fixed (hU : IsOpen U) (hinv : TorusInvariant W U) {κ : ℝ → ℂ}
    (hκ : Continuous κ) {g : ComplexSpace m → ℂ} (hg : AnalyticOnNhd ℂ g U)
    (word : List (Fin m)) {x₀ : ComplexSpace m} (hx₀ : x₀ ∈ U)
    (hfix : ∀ θ, torusAct W θ x₀ = x₀) :
    Elimination.complexProfileJet word (torusIntegral W κ g) x₀ =
      (∫ θ in (0 : ℝ)..1, κ θ * circleChar (wordFrequency W word) θ) *
        Elimination.complexProfileJet word g x₀ := by
  rw [complexProfileJet_torusIntegral hU hinv hκ hg word x₀ hx₀, torusIntegral_fixed _ _ hfix]

/-- Fourier multiplier of the inverse kernel. -/
def invMultiplier (D : ℕ) (n N : ℤ) : ℂ := if N = n then 0 else (D : ℂ) / ((N - n : ℤ) : ℂ)

theorem jet_torusIter_inv_fixed (hU : IsOpen U) (hinv : TorusInvariant W U) (D : ℕ) (n : ℤ)
    {g : ComplexSpace m → ℂ} (hg : AnalyticOnNhd ℂ g U) (word : List (Fin m))
    {x₀ : ComplexSpace m} (hx₀ : x₀ ∈ U) (hfix : ∀ θ, torusAct W θ x₀ = x₀) :
    ∀ k : ℕ, Elimination.complexProfileJet word (torusIter W (invKernel D n) k g) x₀ =
      invMultiplier D n (wordFrequency W word) ^ k * Elimination.complexProfileJet word g x₀
  | 0 => by simp
  | k + 1 => by
    rw [torusIter_succ', jet_torusIntegral_fixed hU hinv (continuous_invKernel D n)
      (analyticOnNhd_torusIter hU hinv (continuous_invKernel D n) k hg) word hx₀ hfix,
      integral_invKernel_mul, jet_torusIter_inv_fixed hU hinv D n hg word hx₀ hfix k,
      invMultiplier, pow_succ]
    ring

theorem jet_stepFn_fixed (hU : IsOpen U) (hinv : TorusInvariant W U) (D L : ℕ) (n : ℤ)
    {F : ℕ → ComplexSpace m → ℂ} (hF : ∀ l, AnalyticOnNhd ℂ (F l) U) (l : ℕ)
    (word : List (Fin m)) {x₀ : ComplexSpace m} (hx₀ : x₀ ∈ U)
    (hfix : ∀ θ, torusAct W θ x₀ = x₀) :
    Elimination.complexProfileJet word (stepFn W D L n F l) x₀ =
      (if l = 0 then 0 else
        (if wordFrequency W word = n then 1 else 0) *
          Elimination.complexProfileJet word (F (l - 1)) x₀ / (l : ℂ)) +
      ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l k *
        (invMultiplier D n (wordFrequency W word) ^ (k + 1) *
          Elimination.complexProfileJet word (F (l + k)) x₀) := by
  have hκ := continuous_invKernel D n
  have hI : ∀ k l', AnalyticOnNhd ℂ (torusIter W (invKernel D n) k (F l')) U :=
    fun k l' => analyticOnNhd_torusIter hU hinv hκ k (hF l')
  have hsum : AnalyticOnNhd ℂ (fun y => ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l k *
      torusIter W (invKernel D n) (k + 1) (F (l + k)) y) U := by
    intro y hy
    exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul ((hI (k + 1) (l + k)) y hy)
  have hjsum : Elimination.complexProfileJet word (fun y => ∑ k ∈ Finset.range (L + 1),
      (-1 : ℂ) ^ k * descRatio l k * torusIter W (invKernel D n) (k + 1) (F (l + k)) y) x₀ =
      ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k * descRatio l k *
        (invMultiplier D n (wordFrequency W word) ^ (k + 1) *
          Elimination.complexProfileJet word (F (l + k)) x₀) := by
    rw [complexProfileJet_sum hU _ (f := fun k y => (-1 : ℂ) ^ k * descRatio l k *
      torusIter W (invKernel D n) (k + 1) (F (l + k)) y)
      (fun k _ => analyticOnNhd_const.mul (hI (k + 1) (l + k))) word hx₀]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [complexProfileJet_const_mul hU (hI (k + 1) (l + k)) _ word x₀ hx₀,
      jet_torusIter_inv_fixed hU hinv D n (hF (l + k)) word hx₀ hfix (k + 1)]
  by_cases hl : l = 0
  · subst hl
    have hst : stepFn W D L n F 0 = fun y => ∑ k ∈ Finset.range (L + 1), (-1 : ℂ) ^ k *
        descRatio 0 k * torusIter W (invKernel D n) (k + 1) (F (0 + k)) y := by
      funext y; simp [stepFn]
    rw [hst, hjsum, if_pos rfl, zero_add]
  · have hP : AnalyticOnNhd ℂ (fun y => (l : ℂ)⁻¹ *
        torusIntegral W (projKernel n) (F (l - 1)) y) U :=
      analyticOnNhd_const.mul
        (analyticOnNhd_torusIntegral hU hinv (continuous_projKernel n) (hF (l - 1)))
    have hst : stepFn W D L n F l = (fun y => (l : ℂ)⁻¹ *
        torusIntegral W (projKernel n) (F (l - 1)) y) + fun y => ∑ k ∈ Finset.range (L + 1),
          (-1 : ℂ) ^ k * descRatio l k * torusIter W (invKernel D n) (k + 1) (F (l + k)) y := by
      funext y; simp only [stepFn, if_neg hl, Pi.add_apply]; ring
    rw [hst, complexProfileJet_add hU hP hsum word x₀ hx₀, hjsum, if_neg hl,
      complexProfileJet_const_mul hU
        (analyticOnNhd_torusIntegral hU hinv (continuous_projKernel n) (hF (l - 1))) _ word x₀ hx₀,
      jet_torusIntegral_fixed hU hinv (continuous_projKernel n) (hF (l - 1)) word hx₀ hfix,
      integral_projKernel_mul]
    ring

end Jets

section Restriction

variable {m' : ℕ} {W' : Fin m' → ℤ} {ι : ComplexSpace m' → ComplexSpace m}

theorem torusIntegral_comp (hι : ∀ θ X, torusAct W θ (ι X) = ι (torusAct W' θ X))
    (κ : ℝ → ℂ) (f : ComplexSpace m → ℂ) :
    (fun X => torusIntegral W κ f (ι X)) = torusIntegral W' κ (fun X => f (ι X)) := by
  funext X; unfold torusIntegral; simp_rw [hι]

theorem torusIter_comp (hι : ∀ θ X, torusAct W θ (ι X) = ι (torusAct W' θ X)) (κ : ℝ → ℂ) :
    ∀ (k : ℕ) (f : ComplexSpace m → ℂ),
      (fun X => torusIter W κ k f (ι X)) = torusIter W' κ k (fun X => f (ι X))
  | 0, _ => rfl
  | k + 1, f => by
    rw [torusIter_succ, torusIter_succ, torusIter_comp hι κ k, torusIntegral_comp hι]

theorem stepFn_comp (hι : ∀ θ X, torusAct W θ (ι X) = ι (torusAct W' θ X)) (D L : ℕ) (n : ℤ)
    (F : ℕ → ComplexSpace m → ℂ) (l : ℕ) :
    (fun X => stepFn W D L n F l (ι X)) = stepFn W' D L n (fun l' X => F l' (ι X)) l := by
  funext X
  unfold stepFn
  congr 1
  · split_ifs
    · rfl
    · rw [← torusIntegral_comp hι]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← torusIter_comp hι]

end Restriction

end Hilbert16.AdditivePrimitives
