import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology
open Asymptotics

/-!
# Uniform jet bounds for Gaussian seed interpolants

Derivatives of the Gaussian bump `v ↦ exp (-(δ (v - a))²)` are written through the
Hermite-type polynomials of the three-term recursion below, and are estimated
against the decay of `exp (-s²)` in the scaled variable `s = δ (v - a)`.
-/

/-! ## A small derivative calculus for real functions -/

private theorem hd_const (c : ℝ) (x : ℝ) : HasDerivAt (fun _ : ℝ => c) 0 x :=
  hasDerivAt_const x c

private theorem hd_id (x : ℝ) : HasDerivAt (fun y : ℝ => y) 1 x :=
  hasDerivAt_id' x

private theorem hd_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y + g y) (f' + g') x := by
  have h := hf.add hg
  have heq : ContinuousLinearMap.toSpanSingleton ℝ (f' + g')
      = ContinuousLinearMap.toSpanSingleton ℝ f' + ContinuousLinearMap.toSpanSingleton ℝ g' :=
    ContinuousLinearMap.toSpanSingleton_add (R₁ := ℝ) f' g'
  show HasFDerivAt (fun y => f y + g y) (ContinuousLinearMap.toSpanSingleton ℝ (f' + g')) x
  rw [heq]
  exact h

private theorem hd_neg {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => -f y) (-f') x := by
  have h := hf.neg
  have heq : ContinuousLinearMap.toSpanSingleton ℝ (-f')
      = -ContinuousLinearMap.toSpanSingleton ℝ f' := by
    ext y
    simp [ContinuousLinearMap.toSpanSingleton]
  show HasFDerivAt (fun y => -f y) (ContinuousLinearMap.toSpanSingleton ℝ (-f')) x
  rw [heq]
  exact h

private theorem hd_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y - g y) (f' - g') x := by
  have h := hf.sub hg
  have heq : ContinuousLinearMap.toSpanSingleton ℝ (f' - g')
      = ContinuousLinearMap.toSpanSingleton ℝ f' - ContinuousLinearMap.toSpanSingleton ℝ g' := by
    ext y
    simp [ContinuousLinearMap.toSpanSingleton]
  show HasFDerivAt (fun y => f y - g y) (ContinuousLinearMap.toSpanSingleton ℝ (f' - g')) x
  rw [heq]
  exact h

/-- Product rule, in the ordering produced by the bilinear derivative. -/
private theorem hd_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y * g y) (g' * f x + g x * f') x := by
  have h := ((ContinuousLinearMap.mul ℝ ℝ).hasFDerivAt_of_bilinear hf hg).hasDerivAt
  have hval : ((((ContinuousLinearMap.mul ℝ ℝ).precompR ℝ (f x)
        (ContinuousLinearMap.toSpanSingleton ℝ g'))
      + ((ContinuousLinearMap.mul ℝ ℝ).precompL ℝ (ContinuousLinearMap.toSpanSingleton ℝ f') (g x))) 1)
      = g' * f x + g x * f' := by
    simp [ContinuousLinearMap.precompR, ContinuousLinearMap.precompL,
      ContinuousLinearMap.toSpanSingleton, mul_comm]
  rw [hval] at h
  simpa [ContinuousLinearMap.mul_apply] using h

private theorem hd_comp {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' (f x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => g (f y)) (g' * f') x := by
  have h := (HasFDerivAt.comp (f := f) (x := x) hg hf).hasDerivAt
  have hval : ((ContinuousLinearMap.toSpanSingleton ℝ g').comp
      (ContinuousLinearMap.toSpanSingleton ℝ f')) 1 = g' * f' := by
    simp [ContinuousLinearMap.toSpanSingleton, mul_comm]
  rw [hval] at h
  simpa [Function.comp_def] using h

private theorem hd_const_mul (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => c * f y) (c * f') x := by
  have h := hd_mul (hd_const c x) hf
  simpa [mul_comm] using h

private lemma sum_range_three (h : ℝ) :
    (∑ i ∈ Finset.range 3, h ^ i / ((i.factorial : ℕ) : ℝ)) = 1 + h + h ^ 2 / 2 := by
  simp [Finset.sum_range_succ]

/-- The real exponential has derivative itself. -/
private theorem hasDerivAt_exp (x : ℝ) : HasDerivAt Real.exp (Real.exp x) x := by
  have h0 := Real.exp_sub_sum_range_succ_isLittleO_pow 2
  have hfun : (fun h : ℝ => Real.exp h - ∑ i ∈ Finset.range 3, h ^ i / ((i.factorial : ℕ) : ℝ))
      = fun h : ℝ => Real.exp h - (1 + h + h ^ 2 / 2) := by
    funext h
    rw [sum_range_three]
  rw [hfun] at h0
  have hsq : (fun h : ℝ => h ^ 2) =o[𝓝 0] (fun h => h) := by
    simpa using isLittleO_pow_pow (m := 1) (n := 2) (by norm_num)
  have hpq : (fun h : ℝ => h ^ 2 / 2) =o[𝓝 0] (fun h => h) := by
    have hc := hsq.const_mul_left ((1:ℝ)/2)
    simpa [div_eq_mul_inv, mul_comm] using hc
  have hlin : (fun h : ℝ => Real.exp h - 1 - h) =o[𝓝 0] (fun h => h) := by
    have hEq : (fun h : ℝ => Real.exp h - 1 - h) =
        fun h => (Real.exp h - (1 + h + h ^ 2 / 2)) + h ^ 2 / 2 := by
      funext h; ring
    rw [hEq]
    exact (h0.trans hsq).add hpq
  have hgen : (fun h : ℝ => Real.exp (x + h) - Real.exp x - h • Real.exp x) =o[𝓝 0] (fun h => h) := by
    have hEq : (fun h : ℝ => Real.exp (x + h) - Real.exp x - h • Real.exp x)
        = fun h => Real.exp x * (Real.exp h - 1 - h) := by
      funext h
      rw [Real.exp_add, smul_eq_mul]
      ring
    rw [hEq]
    exact hlin.const_mul_left (Real.exp x)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simpa using hgen

/-! ## Hermite-type polynomials

The `r`-th derivative of `s ↦ exp (-s²)` is `(-1)^r H_r(s) exp (-s²)`, where
`H_0 = 1`, `H_1 = 2s` and `H_{r+2} = 2s H_{r+1} - 2(r+1) H_r`. -/

private def hermPair (s : ℝ) : ℕ → ℝ × ℝ :=
  Nat.rec (motive := fun _ => ℝ × ℝ) (1, 2 * s)
    (fun n ih => (ih.2, 2 * s * ih.2 - 2 * ((n : ℝ) + 1) * ih.1))

private def herm (n : ℕ) (s : ℝ) : ℝ := (hermPair s n).1

private lemma herm_zero (s : ℝ) : herm 0 s = 1 := rfl

private lemma herm_succ (n : ℕ) (s : ℝ) : herm (n + 1) s = (hermPair s n).2 := rfl

private lemma herm_one (s : ℝ) : herm 1 s = 2 * s := rfl

/-- The three-term recursion. -/
private lemma herm_recur (n : ℕ) (s : ℝ) :
    herm (n + 2) s = 2 * s * herm (n + 1) s - 2 * ((n : ℝ) + 1) * herm n s := by
  have h1 : herm (n + 2) s = (hermPair s (n + 1)).2 := rfl
  rw [h1, herm_succ n s]
  rfl

/-- The one-step recursion, valid at the bottom as well. -/
private lemma herm_recur' (k : ℕ) (s : ℝ) :
    herm (k + 1) s = 2 * s * herm k s - 2 * (k : ℝ) * herm (k - 1) s := by
  cases k with
  | zero => simp [herm_zero, herm_one]
  | succ j =>
      have h := herm_recur j s
      simpa [Nat.cast_add, Nat.cast_one] using h

private lemma hd_two_mul (s : ℝ) : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
  have h2 := hd_mul (f := fun _ : ℝ => (2:ℝ)) (g := fun x : ℝ => x)
    (f' := 0) (g' := 1) (hd_const 2 s) (hd_id s)
  simpa using h2

/-- The derivative recursion for the Hermite-type functions. -/
private theorem herm_hasDerivAt : ∀ (n : ℕ) (s : ℝ),
    HasDerivAt (fun x => herm n x) (2 * (n : ℝ) * herm (n - 1) s) s := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
      intro s
      simpa [herm_zero] using hd_const (1 : ℝ) s
  | one =>
      intro s
      simpa [herm_one, herm_zero] using hd_two_mul s
  | more n ih1 ih2 =>
      intro s
      have hfun : (fun x => herm (n + 2) x) =
          fun x => 2 * x * herm (n + 1) x - 2 * ((n : ℝ) + 1) * herm n x := by
        funext x
        rw [herm_recur]
      rw [hfun]
      have ih2' : HasDerivAt (fun x => herm (n + 1) x) (2 * ((n : ℝ) + 1) * herm n s) s := by
        simpa [Nat.cast_add, Nat.cast_one] using ih2 s
      have hA : HasDerivAt (fun x : ℝ => 2 * x * herm (n + 1) x)
          ((2 * ((n : ℝ) + 1) * herm n s) * (2 * s) + herm (n + 1) s * 2) s :=
        hd_mul (hd_two_mul s) ih2'
      have hB : HasDerivAt (fun x : ℝ => 2 * ((n : ℝ) + 1) * herm n x)
          (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) * herm (n - 1) s)) s :=
        hd_const_mul (2 * ((n : ℝ) + 1)) (ih1 s)
      have hsub := hd_sub hA hB
      convert hsub using 1
      have hidx : n + 2 - 1 = n + 1 := rfl
      rw [hidx, herm_recur' n s]
      push_cast
      ring

private lemma abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [le_abs_self a, neg_le_abs a, le_abs_self b, neg_le_abs b]

/-- Growth bound for the Hermite-type functions. -/
private theorem herm_bound : ∀ (n : ℕ) (s : ℝ),
    |herm n s| ≤ 2 ^ n * (n.factorial : ℝ) * (1 + |s|) ^ n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
      intro s
      simp [herm_zero]
  | one =>
      intro s
      rw [herm_one]
      have h2 : |2 * s| = 2 * |s| := by rw [abs_mul]; norm_num
      rw [h2]
      have hD : 2 ^ 1 * ((1).factorial : ℝ) * (1 + |s|) ^ 1 = 2 * (1 + |s|) := by norm_num
      rw [hD]
      nlinarith [abs_nonneg s]
  | more n ih1 ih2 =>
      intro s
      rw [herm_recur]
      set H := herm (n + 1) s
      set G := herm n s
      have hH := ih2 s
      have hG := ih1 s
      have hspos : (0:ℝ) ≤ 1 + |s| := by positivity
      have hstep : |2 * s * H - 2 * ((n : ℝ) + 1) * G| ≤
          2 * |s| * (2 ^ (n+1) * ((n+1).factorial : ℝ) * (1 + |s|) ^ (n+1)) +
          2 * ((n : ℝ) + 1) * (2 ^ n * (n.factorial : ℝ) * (1 + |s|) ^ n) := by
        have h1 : |2 * s * H| ≤ 2 * |s| * (2 ^ (n+1) * ((n+1).factorial : ℝ) * (1 + |s|) ^ (n+1)) := by
          rw [abs_mul, abs_mul]
          have h2 : |(2:ℝ)| = 2 := by norm_num
          rw [h2]
          exact mul_le_mul_of_nonneg_left hH (by positivity)
        have h2 : |2 * ((n : ℝ) + 1) * G| ≤
            2 * ((n : ℝ) + 1) * (2 ^ n * (n.factorial : ℝ) * (1 + |s|) ^ n) := by
          rw [abs_mul]
          have h3 : |2 * ((n : ℝ) + 1)| = 2 * ((n : ℝ) + 1) := by
            rw [abs_of_nonneg]; positivity
          rw [h3]
          exact mul_le_mul_of_nonneg_left hG (by positivity)
        calc |2 * s * H - 2 * ((n : ℝ) + 1) * G|
            ≤ |2 * s * H| + |2 * ((n : ℝ) + 1) * G| := abs_sub_le_add _ _
          _ ≤ _ := add_le_add h1 h2
      refine le_trans hstep ?_
      have hfac : ((n+1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac2 : ((n+2).factorial : ℝ) = ((n : ℝ) + 2) * (((n : ℝ) + 1) * (n.factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast
        ring
      rw [hfac, hfac2]
      have expand : 2 * |s| * (2 ^ (n+1) * (((n : ℝ) + 1) * (n.factorial : ℝ)) * (1 + |s|) ^ (n+1)) +
          2 * ((n : ℝ) + 1) * (2 ^ n * (n.factorial : ℝ) * (1 + |s|) ^ n)
          = 2 ^ (n+1) * (((n : ℝ) + 1) * (n.factorial : ℝ)) * (1 + |s|) ^ n *
            (2 * |s| * (1 + |s|) + 1) := by
        rw [pow_succ]
        ring
      rw [expand]
      have hinner : 2 * |s| * (1 + |s|) + 1 ≤ 2 * ((n : ℝ) + 2) * (1 + |s|) ^ 2 := by
        nlinarith [abs_nonneg s, sq_nonneg (1 + |s|)]
      have hnn : (0:ℝ) ≤ 2 ^ (n+1) * (((n : ℝ) + 1) * (n.factorial : ℝ)) * (1 + |s|) ^ n := by
        positivity
      calc 2 ^ (n+1) * (((n : ℝ) + 1) * (n.factorial : ℝ)) * (1 + |s|) ^ n *
            (2 * |s| * (1 + |s|) + 1)
          ≤ 2 ^ (n+1) * (((n : ℝ) + 1) * (n.factorial : ℝ)) * (1 + |s|) ^ n *
            (2 * ((n : ℝ) + 2) * (1 + |s|) ^ 2) :=
            mul_le_mul_of_nonneg_left hinner hnn
        _ = 2 ^ (n+2) * (((n : ℝ) + 2) * (((n : ℝ) + 1) * (n.factorial : ℝ))) *
            (1 + |s|) ^ (n+2) := by
            rw [pow_succ, pow_succ]
            ring

/-! ## The jet formula for the Gaussian seed -/

private lemma hd_affine (δ a : ℝ) (v : ℝ) : HasDerivAt (fun x : ℝ => δ * (x - a)) δ v := by
  have h1 : HasDerivAt (fun x : ℝ => x - a) 1 v := by
    simpa using hd_sub (hd_id v) (hd_const a v)
  have h2 := hd_const_mul δ h1
  simpa using h2

private lemma hd_sq (s : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
  have h := hd_mul (hd_id s) (hd_id s)
  simpa [pow_two, two_mul] using h

private lemma hd_gaussInner (δ a : ℝ) (v : ℝ) :
    HasDerivAt (fun x : ℝ => -(δ * (x - a)) ^ 2) (-(2 * (δ * (v - a)) * δ)) v := by
  have h1 : HasDerivAt (fun x : ℝ => (δ * (x - a)) ^ 2) (2 * (δ * (v - a)) * δ) v :=
    hd_comp (f := fun x : ℝ => δ * (x - a)) (hd_sq (δ * (v - a))) (hd_affine δ a v)
  exact hd_neg h1

/-- The `r`-th derivative of the Gaussian bump, in scaled variables. -/
private def jetFun (δ a : ℝ) (r : ℕ) : ℝ → ℝ :=
  fun v => (-1) ^ r * δ ^ r * herm r (δ * (v - a)) * Real.exp (-(δ * (v - a)) ^ 2)

private lemma jetFun_succ_hasDerivAt (δ a : ℝ) (r : ℕ) (v : ℝ) :
    HasDerivAt (jetFun δ a r) (jetFun δ a (r + 1) v) v := by
  have hH : HasDerivAt (fun x : ℝ => herm r (δ * (x - a)))
      ((2 * (r : ℝ) * herm (r - 1) (δ * (v - a))) * δ) v :=
    hd_comp (herm_hasDerivAt r (δ * (v - a))) (hd_affine δ a v)
  have hE : HasDerivAt (fun x : ℝ => Real.exp (-(δ * (x - a)) ^ 2))
      (Real.exp (-(δ * (v - a)) ^ 2) * (-(2 * (δ * (v - a)) * δ))) v :=
    hd_comp (hasDerivAt_exp (-(δ * (v - a)) ^ 2)) (hd_gaussInner δ a v)
  have hP := hd_mul hH hE
  have hC := hd_const_mul ((-1) ^ r * δ ^ r) hP
  have hfun : jetFun δ a r = fun x => (-1) ^ r * δ ^ r *
      (herm r (δ * (x - a)) * Real.exp (-(δ * (x - a)) ^ 2)) := by
    funext x; simp [jetFun, mul_assoc]
  rw [hfun]
  convert hC using 1
  · -- derivative values agree
    have hr : herm (r + 1) (δ * (v - a)) =
        2 * (δ * (v - a)) * herm r (δ * (v - a)) - 2 * (r : ℝ) * herm (r - 1) (δ * (v - a)) :=
      herm_recur' r (δ * (v - a))
    simp only [jetFun]
    rw [hr]
    ring

/-- The iterated derivative of the Gaussian bump. -/
private theorem iterDeriv_gauss (δ a : ℝ) (r : ℕ) :
    deriv^[r] (fun v : ℝ => Real.exp (-(δ * (v - a)) ^ 2)) = jetFun δ a r := by
  induction r with
  | zero =>
      funext v
      simp [jetFun, herm_zero]
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      rw [ih]
      funext v
      exact (jetFun_succ_hasDerivAt δ a r v).deriv

/-! ## Passing to complex values -/

private lemma hd_ofReal {F : ℝ → ℝ} {F' v : ℝ} (h : HasDerivAt F F' v) :
    HasDerivAt (fun x : ℝ => ((F x : ℝ) : ℂ)) (F' : ℂ) v := by
  have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp (f := F) (x := v) h).hasDerivAt
  have hval : (Complex.ofRealCLM ∘SL ContinuousLinearMap.toSpanSingleton ℝ F') 1 = (F' : ℂ) := by
    simp [ContinuousLinearMap.toSpanSingleton]
  rw [hval] at hcomp
  simpa [Function.comp_def] using hcomp

private lemma differentiableAt_of_complex {G : ℝ → ℝ} {v : ℝ}
    (h : DifferentiableAt ℝ (fun x : ℝ => ((G x : ℝ) : ℂ)) v) : DifferentiableAt ℝ G v := by
  have hc := Complex.reCLM.hasFDerivAt.comp (f := fun x : ℝ => ((G x : ℝ) : ℂ)) (x := v)
    h.hasFDerivAt
  simpa [Function.comp_def] using hc.differentiableAt

private lemma deriv_ofReal_eq (G : ℝ → ℝ) (v : ℝ) :
    deriv (fun x : ℝ => ((G x : ℝ) : ℂ)) v = ((deriv G v : ℝ) : ℂ) := by
  by_cases h : DifferentiableAt ℝ G v
  · exact (hd_ofReal h.hasDerivAt).deriv
  · have h2 : ¬ DifferentiableAt ℝ (fun x : ℝ => ((G x : ℝ) : ℂ)) v :=
      fun hc => h (differentiableAt_of_complex hc)
    rw [deriv_zero_of_not_differentiableAt h2, deriv_zero_of_not_differentiableAt h]
    simp

/-- The real jets of a real function, read in `ℂ`, are the real iterated derivatives. -/
private lemma realJet_ofReal (r : ℕ) : ∀ (F : ℝ → ℝ),
    realJet r (fun x : ℝ => ((F x : ℝ) : ℂ)) = fun v => ((deriv^[r] F v : ℝ) : ℂ) := by
  induction r with
  | zero => intro F; rfl
  | succ r ih =>
      intro F
      show realJet r (deriv (fun x : ℝ => ((F x : ℝ) : ℂ)))
        = fun v => ((deriv^[r + 1] F v : ℝ) : ℂ)
      rw [funext (fun v => deriv_ofReal_eq F v), ih (deriv F)]
      rfl

/-! ## Iterated derivatives of the seed function -/

private lemma jetFun_zero_eq (δ a : ℝ) :
    jetFun δ a 0 = fun v => Real.exp (-(δ * (v - a)) ^ 2) := by
  funext v
  simp [jetFun, herm_zero]

private lemma deriv_iterate_comm (r : ℕ) :
    ∀ (F : ℝ → ℝ), deriv (deriv^[r] F) = deriv^[r] (deriv F) := by
  induction r with
  | zero => intro F; rfl
  | succ r ih =>
      intro F
      exact ih (deriv F)

private lemma deriv_iter_const_mul (c : ℝ) (n : ℕ) :
    ∀ {G : ℝ → ℝ}, (∀ (m : ℕ) (v : ℝ), DifferentiableAt ℝ (deriv^[m] G) v) →
      deriv^[n] (fun x => c * G x) = fun x => c * deriv^[n] G x := by
  induction n with
  | zero => intro G hG; rfl
  | succ n ih =>
      intro G hG
      have hfun : deriv (fun x => c * G x) = fun x => c * deriv G x := by
        funext v
        exact (hd_const_mul c ((hG 0 v).hasDerivAt)).deriv
      show deriv^[n] (deriv (fun x => c * G x)) = fun x => c * deriv^[n] (deriv G) x
      rw [hfun]
      exact ih (fun n v => hG (n + 1) v)

private lemma deriv_iter_const_add (d : ℝ) {G : ℝ → ℝ}
    (hG : ∀ v, DifferentiableAt ℝ G v) (n : ℕ) (hn : 1 ≤ n) :
    deriv^[n] (fun x => d + G x) = deriv^[n] G := by
  have h1 : deriv (fun x => d + G x) = deriv G := by
    funext v
    have hd : HasDerivAt (fun x => d + G x) (0 + deriv G v) v :=
      hd_add (hd_const d v) ((hG v).hasDerivAt)
    simpa using hd.deriv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  show deriv^[m] (deriv (fun x => d + G x)) = deriv^[m] (deriv G)
  rw [h1]

/-- The iterated derivative of the seed, from order one on. -/
private lemma iterDeriv_seedFun (y₀ y δ a : ℝ) {r : ℕ} (hr : 1 ≤ r) (v : ℝ) :
    deriv^[r] (fun x : ℝ => y₀ + y * Real.exp (-(δ * (x - a)) ^ 2)) v
      = y * jetFun δ a r v := by
  have hG : ∀ (n : ℕ) (w : ℝ),
      DifferentiableAt ℝ (deriv^[n] (fun x : ℝ => Real.exp (-(δ * (x - a)) ^ 2))) w := by
    intro n w
    rw [iterDeriv_gauss]
    exact (jetFun_succ_hasDerivAt δ a n w).differentiableAt
  have hfun : (fun x : ℝ => y₀ + y * Real.exp (-(δ * (x - a)) ^ 2))
      = fun x => y₀ + (fun z => y * Real.exp (-(δ * (z - a)) ^ 2)) x := rfl
  have hdiff : ∀ v : ℝ,
      DifferentiableAt ℝ (fun x : ℝ => Real.exp (-(δ * (x - a)) ^ 2)) v := by
    intro v
    have h := (jetFun_succ_hasDerivAt δ a 0 v).differentiableAt
    rwa [jetFun_zero_eq] at h
  rw [hfun, deriv_iter_const_add y₀ (G := fun z => y * Real.exp (-(δ * (z - a)) ^ 2))
    (fun v => (hd_mul (hd_const y v) (hdiff v).hasDerivAt).differentiableAt) r hr,
    deriv_iter_const_mul y r hG, iterDeriv_gauss]

/-- Norm of the `r`-th complex jet of the seed, for `r ≥ 1`. -/
private lemma norm_realJet_seed (y₀ y δ a : ℝ) {r : ℕ} (hr : 1 ≤ r) (u : ℝ) (hδ : 0 < δ) :
    ‖realJet r (fun v : ℝ => ((y₀ + y * Real.exp (-(δ * (v - a)) ^ 2) : ℝ) : ℂ)) u‖
      = |y| * δ ^ r * |herm r (δ * (u - a))| * Real.exp (-(δ * (u - a)) ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [realJet_ofReal]
  simp only [iterDeriv_seedFun y₀ y δ a (by omega)]
  have hnn : ‖((y * jetFun δ a (k + 1) u : ℝ) : ℂ)‖ = |y * jetFun δ a (k + 1) u| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnn]
  have hexp : (0:ℝ) < Real.exp (-(δ * (u - a)) ^ 2) := Real.exp_pos _
  have hd : (0:ℝ) < δ ^ (k + 1) := pow_pos hδ _
  have hsgn : |(-1:ℝ) ^ (k + 1)| = 1 := by rw [abs_pow]; simp
  have hjet : |jetFun δ a (k + 1) u|
      = δ ^ (k + 1) * |herm (k + 1) (δ * (u - a))| * Real.exp (-(δ * (u - a)) ^ 2) := by
    simp only [jetFun]
    rw [abs_mul, abs_mul, abs_mul, hsgn, abs_of_pos hd, abs_of_pos hexp]
    ring
  rw [abs_mul, hjet]
  ring

/-! ## The uniform estimate -/

/-- The constant bounding `(1 + |s|)^k exp (-s²)` for `k ≤ 2 N`. -/
private def gaussConst (N : ℕ) : ℝ := 2 ^ (2 * N) * ((Nat.factorial (2 * N) : ℝ) + 1)

private lemma gaussConst_nonneg (N : ℕ) : 0 ≤ gaussConst N := by
  unfold gaussConst
  positivity

private lemma exp_neg_sq_le_one (s : ℝ) : Real.exp (-(s ^ 2)) ≤ 1 := by
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])

private lemma pow_mul_exp_neg_le (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-x) ≤ (k.factorial : ℝ) := by
  have hk : (0:ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h := Real.pow_div_factorial_le_exp (x := x) hx k
  have h2 : (x ^ k / (k.factorial : ℝ)) * Real.exp (-x) ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-x)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
  have h4 : x ^ k * Real.exp (-x) =
      (x ^ k / (k.factorial : ℝ)) * Real.exp (-x) * (k.factorial : ℝ) := by
    field_simp
  rw [h4]
  calc (x ^ k / (k.factorial : ℝ)) * Real.exp (-x) * (k.factorial : ℝ)
      ≤ 1 * (k.factorial : ℝ) := mul_le_mul_of_nonneg_right h2 hk.le
    _ = (k.factorial : ℝ) := one_mul _

private lemma gauss_poly_bound (N k : ℕ) (hk : k ≤ 2 * N) (s : ℝ) :
    (1 + |s|) ^ k * Real.exp (-(s ^ 2)) ≤ gaussConst N := by
  have hb : (1:ℝ) ≤ 1 + |s| := by linarith [abs_nonneg s]
  have h1 : (1 + |s|) ^ k ≤ (1 + |s|) ^ (2 * N) := pow_le_pow_right₀ hb hk
  have hexp : (0:ℝ) < Real.exp (-(s ^ 2)) := Real.exp_pos _
  refine le_trans (mul_le_mul_of_nonneg_right h1 hexp.le) ?_
  by_cases hs : |s| ≤ 1
  · have h4 : (1 + |s|) ^ (2 * N) ≤ 2 ^ (2 * N) := by
      have h5 : 1 + |s| ≤ 2 := by linarith
      exact pow_le_pow_left₀ (by linarith) h5 _
    have h6 : Real.exp (-(s ^ 2)) ≤ 1 := exp_neg_sq_le_one s
    have h7 : (0:ℝ) ≤ 2 ^ (2 * N) := by positivity
    have h8 : (0:ℝ) ≤ (Nat.factorial (2 * N) : ℝ) := by positivity
    calc (1 + |s|) ^ (2 * N) * Real.exp (-(s ^ 2))
        ≤ 2 ^ (2 * N) * 1 := mul_le_mul h4 h6 hexp.le h7
      _ ≤ gaussConst N := by
          unfold gaussConst
          have h8 : (0:ℝ) ≤ 2 ^ (2 * N) := by positivity
          have h9 : (0:ℝ) ≤ (Nat.factorial (2 * N) : ℝ) := by positivity
          have h10 : (1:ℝ) ≤ (Nat.factorial (2 * N) : ℝ) + 1 := by linarith
          exact mul_le_mul_of_nonneg_left h10 h8
  · push_neg at hs
    have h4 : 1 + |s| ≤ 2 * |s| := by linarith
    have h5 : (1 + |s|) ^ (2 * N) ≤ (2 * |s|) ^ (2 * N) :=
      pow_le_pow_left₀ (by linarith) h4 _
    have h6 : (2 * |s|) ^ (2 * N) = 2 ^ (2 * N) * (s ^ 2) ^ N := by
      have hp : |s| ^ (2 * N) = (s ^ 2) ^ N := by
        calc |s| ^ (2 * N) = (|s| ^ 2) ^ N := by rw [pow_mul]
          _ = (s ^ 2) ^ N := by rw [sq_abs]
      rw [mul_pow, hp]
    have h7 : (s ^ 2) ^ N * Real.exp (-(s ^ 2)) ≤ (N.factorial : ℝ) := by
      have := pow_mul_exp_neg_le (s ^ 2) (sq_nonneg s) N
      simpa using this
    have h8 : (0:ℝ) ≤ 2 ^ (2 * N) := by positivity
    have h9 : (0:ℝ) ≤ Real.exp (-(s ^ 2)) := hexp.le
    calc (1 + |s|) ^ (2 * N) * Real.exp (-(s ^ 2))
        ≤ (2 * |s|) ^ (2 * N) * Real.exp (-(s ^ 2)) :=
          mul_le_mul_of_nonneg_right h5 h9
      _ = 2 ^ (2 * N) * ((s ^ 2) ^ N * Real.exp (-(s ^ 2))) := by rw [h6]; ring
      _ ≤ 2 ^ (2 * N) * (N.factorial : ℝ) := mul_le_mul_of_nonneg_left h7 h8
      _ ≤ gaussConst N := by
          unfold gaussConst
          have h11 : (N.factorial : ℝ) ≤ (Nat.factorial (2 * N) : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega)
          have h10 : (0:ℝ) ≤ 2 ^ (2 * N) := h8
          have : (0:ℝ) ≤ (Nat.factorial (2 * N) : ℝ) - (N.factorial : ℝ) := by linarith
          nlinarith [Nat.factorial_pos (2 * N)]


private def hermEnvelope (N : ℕ) : ℝ :=
  2 ^ N * (N.factorial : ℝ) * gaussConst (N + 1)

private lemma hermEnvelope_nonneg (N : ℕ) : 0 ≤ hermEnvelope N := by
  unfold hermEnvelope
  exact mul_nonneg (by positivity) (gaussConst_nonneg _)

private lemma herm_gauss_bound (N r k : ℕ) (hr : r ≤ N) (hk : k ≤ 1) (s : ℝ) :
    |s| ^ k * |herm r s| * Real.exp (-(s ^ 2)) ≤ hermEnvelope N := by
  have hcoef : (2 : ℝ) ^ r * (r.factorial : ℝ) ≤ 2 ^ N * (N.factorial : ℝ) := by
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hr)
      (by exact_mod_cast Nat.factorial_le hr) (by positivity) (by positivity)
  have hp : |s| ^ k ≤ (1 + |s|) ^ k :=
    pow_le_pow_left₀ (abs_nonneg s) (by linarith) _
  calc
    |s| ^ k * |herm r s| * Real.exp (-(s ^ 2)) ≤
        ((1 + |s|) ^ k * (2 ^ r * (r.factorial : ℝ) * (1 + |s|) ^ r)) *
          Real.exp (-(s ^ 2)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul hp (herm_bound r s) (abs_nonneg _) (by positivity)
    _ = (2 ^ r * (r.factorial : ℝ)) *
        ((1 + |s|) ^ (r + k) * Real.exp (-(s ^ 2))) := by rw [pow_add]; ring
    _ ≤ hermEnvelope N := by
      exact mul_le_mul hcoef (gauss_poly_bound (N + 1) (r + k) (by omega) s)
        (by positivity) (by positivity)

private lemma rate_le {ρ δ a : ℝ} (hρ : 0 < ρ)
    (hδa : δ ≤ ρ / (1 + |a|)) : δ ≤ ρ := by
  calc
    δ ≤ ρ / (1 + |a|) := hδa
    _ ≤ ρ := (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + |a|)).2
      (by nlinarith [abs_nonneg a])

private lemma rate_pow_le {ρ δ a : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hδa : δ ≤ ρ / (1 + |a|)) (N r : ℕ) (hr : r ≤ N) :
    δ ^ r ≤ (max 1 ρ) ^ N := by
  calc
    δ ^ r ≤ (max 1 ρ) ^ r :=
      pow_le_pow_left₀ hδ.le ((rate_le hρ hδa).trans (le_max_right _ _)) _
    _ ≤ (max 1 ρ) ^ N := pow_le_pow_right₀ (le_max_left _ _) hr

private lemma gaussian_jet_uniform (N r : ℕ) (hr : r ≤ N) {ρ δ a : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) (hδa : δ ≤ ρ / (1 + |a|)) (u : ℝ) :
    δ ^ r * |herm r (δ * (u - a))| * Real.exp (-(δ * (u - a)) ^ 2) ≤
      (max 1 ρ) ^ N * hermEnvelope N := by
  have henv : |herm r (δ * (u - a))| * Real.exp (-(δ * (u - a)) ^ 2) ≤
      hermEnvelope N := by
    simpa using herm_gauss_bound N r 0 hr (by omega) (δ * (u - a))
  calc
    δ ^ r * |herm r (δ * (u - a))| * Real.exp (-(δ * (u - a)) ^ 2) =
        δ ^ r * (|herm r (δ * (u - a))| * Real.exp (-(δ * (u - a)) ^ 2)) := by ring
    _ ≤ _ := mul_le_mul (rate_pow_le hρ hδ hδa N r hr) henv
      (by positivity) (by positivity)

private lemma gaussian_jet_late (N r : ℕ) (hrN : r ≤ N) (hr : 0 < r)
    {ρ δ a u : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hδa : δ ≤ ρ / (1 + |a|))
    (hu : 1 ≤ u) :
    δ ^ r * |herm r (δ * (u - a))| * Real.exp (-(δ * (u - a)) ^ 2) ≤
      ((max 1 ρ) ^ N * hermEnvelope N) * (2 * ρ + 4) / (1 + u) := by
  let s := δ * (u - a)
  have hd : δ ^ (r - 1) ≤ (max 1 ρ) ^ N := rate_pow_le hρ hδ hδa N (r - 1) (by omega)
  have he : 0 ≤ hermEnvelope N := hermEnvelope_nonneg N
  have he0 : |herm r s| * Real.exp (-(s ^ 2)) ≤ hermEnvelope N := by
    simpa using herm_gauss_bound N r 0 hrN (by omega) s
  have he1 : |s| * |herm r s| * Real.exp (-(s ^ 2)) ≤ hermEnvelope N := by
    simpa using herm_gauss_bound N r 1 hrN (by omega) s
  have hden : 0 < 1 + u := by linarith
  have hsplit : δ ^ r = δ ^ (r - 1) * δ := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  have hδenv : δ * (|herm r s| * Real.exp (-(s ^ 2))) ≤
      hermEnvelope N * (2 * ρ + 4) / (1 + u) := by
    by_cases ha : u / 2 ≤ a
    · have ha0 : 0 ≤ a := by linarith
      have hda : δ * (1 + a) ≤ ρ := by
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < 1 + a)).1
        simpa [abs_of_nonneg ha0] using hδa
      have hrate : δ ≤ 2 * ρ / (1 + u) := by
        apply (le_div_iff₀ hden).2
        nlinarith
      calc
        δ * (|herm r s| * Real.exp (-(s ^ 2))) ≤
            (2 * ρ / (1 + u)) * hermEnvelope N :=
          mul_le_mul hrate he0 (by positivity) (by positivity)
        _ ≤ hermEnvelope N * (2 * ρ + 4) / (1 + u) := by
          apply (le_div_iff₀ hden).2
          field_simp
          nlinarith
    · have ht : 0 < u - a := by linarith
      have hs : |s| = δ * (u - a) := abs_of_pos (mul_pos hδ ht)
      have hrate : 1 / (u - a) ≤ 4 / (1 + u) := by
        apply (div_le_div_iff₀ ht hden).2
        nlinarith
      have hscaled : δ * (|herm r s| * Real.exp (-(s ^ 2))) =
          (|s| * |herm r s| * Real.exp (-(s ^ 2))) / (u - a) := by
        rw [hs]
        field_simp
      calc
        δ * (|herm r s| * Real.exp (-(s ^ 2))) ≤ hermEnvelope N / (u - a) := by
          rw [hscaled]
          exact div_le_div_of_nonneg_right he1 ht.le
        _ = hermEnvelope N * (1 / (u - a)) := by ring
        _ ≤ hermEnvelope N * (4 / (1 + u)) := mul_le_mul_of_nonneg_left hrate he
        _ ≤ hermEnvelope N * (2 * ρ + 4) / (1 + u) := by
          apply (le_div_iff₀ hden).2
          field_simp
          nlinarith
  calc
    δ ^ r * |herm r (δ * (u - a))| * Real.exp (-(δ * (u - a)) ^ 2) =
        δ ^ (r - 1) * (δ * (|herm r s| * Real.exp (-(s ^ 2)))) := by
      rw [hsplit]; dsimp [s]; ring
    _ ≤ (max 1 ρ) ^ N * (hermEnvelope N * (2 * ρ + 4) / (1 + u)) :=
      mul_le_mul hd hδenv (by positivity) (by positivity)
    _ = _ := by ring

/- Proof sketch. Jets: for `r ≥ 1`, `realJet r (fun v => ((y₀ + y e^{-(δ (v - a))²} : ℝ) : ℂ)) =
fun v => ((y δ^r p_r (δ (v - a)) e^{-(δ (v - a))²} : ℝ) : ℂ)` with `p_0 = 1`,
`p_{r+1} s = p_r' s - 2 s p_r s` (induction on `r`, `realJet` is iterated `deriv`). Constants: for each
`r ≤ N`, `A_r := sup_s |p_r s| e^{-s²}` and `B_r := sup_s |s|^r |p_r s| e^{-s²}` are finite (continuous,
tends to `0`); bound `|p_r s| ≤ ∑ |coeff| (1 + |s|)^r` suffices, e.g. `|p_r s| ≤ 4^r r! (1 + |s|)^r` and
`(1 + |s|)^{2r} e^{-s²} ≤ (2r)! e` (`Real.pow_div_factorial_le_exp`-type bound). Order `0`:
`≤ K + K` (`e^{..} ≤ 1`). Order `r ≥ 1`, `u ≥ 2 (c + 1)`: if `a ≥ u/2` then `δ ≤ ρ/(1 + u/2)`, so
`|jet| ≤ K max(1,ρ)^N A_r · 2ρ/(1 + u)`; if `a < u/2` then `t := u - a > u/2`, and
`δ^r |p_r(δ t)| e^{-(δt)²} = t^{-r} |δt|^r |p_r(δ t)| e^{-(δt)²} ≤ B_r (2/u)^r ≤ 4 B_r/(1 + u)`. For
`u < 2 (c + 1)`: `|jet| ≤ K max(1,ρ)^N A_r`. Take
`μ u := K' (A + B + ρ + 1) · 4 (2c + 3) / (1 + max u 0)` with `K' := max K 0 * max 1 ρ ^ N`,
`A := ∑_{r ≤ N} A_r`, `B := ∑_{r ≤ N} B_r` (nonnegative, tends to `0`), and `M := 2 max K 0 + K' A + 1`.
The hypothesis `a - c < u` is not needed. -/
/-- Exponential interpolants with rates `δ ≤ ρ / (1 + |a|)` have uniformly bounded jets
after `a - c`, and their positive-order jets are bounded by one vanishing modulus. -/
theorem seedJet_bounds (ρ c K : ℝ) (hρ : 0 < ρ) (hc : 0 ≤ c) (N : ℕ) :
    ∃ μ : VanishingModulus, ∃ M : ℝ, 0 < M ∧
      ∀ (y₀ y a δ : ℝ), 0 < δ → δ ≤ ρ / (1 + |a|) → |y₀| ≤ K → |y| ≤ K →
        ∀ (r : ℕ) (u : ℝ), r ≤ N → a - c < u →
          ‖realJet r (fun v : ℝ => ((y₀ + y * Real.exp (-(δ * (v - a)) ^ 2) : ℝ) : ℂ)) u‖ ≤ M ∧
          (0 < r → ‖realJet r (fun v : ℝ => ((y₀ + y * Real.exp (-(δ * (v - a)) ^ 2) : ℝ) : ℂ))
            u‖ ≤ μ.value u) := by
  let R : ℝ := (max 1 ρ) ^ N * hermEnvelope N
  let J : ℝ := max K 0 * R
  have hK : 0 ≤ max K 0 := le_max_right _ _
  have hR : 0 ≤ R := mul_nonneg (by positivity) (hermEnvelope_nonneg N)
  have hJ : 0 ≤ J := mul_nonneg hK hR
  have hden (u : ℝ) : 0 < 1 + max u 0 := by
    have := le_max_right u 0
    linarith
  have hdenlim : Tendsto (fun u : ℝ => 1 + max u 0) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with u hu
    have := le_max_left u 0
    linarith
  let μ : VanishingModulus := {
    value := fun u => J * (2 * ρ + 4) / (1 + max u 0)
    nonnegative := fun u => div_nonneg (mul_nonneg hJ (by positivity)) (hden u).le
    tends_zero := tendsto_const_nhds.div_atTop hdenlim }
  refine ⟨μ, 2 * max K 0 + J + 1, by linarith, ?_⟩
  intro y₀ y a δ hδ hδa hy₀ hy r u hrN hau
  have hymax : |y| ≤ max K 0 := hy.trans (le_max_left _ _)
  by_cases hr : r = 0
  · subst r
    constructor
    · change ‖((y₀ + y * Real.exp (-(δ * (u - a)) ^ 2) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc
        |y₀ + y * Real.exp (-(δ * (u - a)) ^ 2)| ≤
            |y₀| + |y * Real.exp (-(δ * (u - a)) ^ 2)| := abs_add_le _ _
        _ = |y₀| + |y| * Real.exp (-(δ * (u - a)) ^ 2) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ max K 0 + max K 0 := add_le_add (hy₀.trans (le_max_left _ _))
          ((mul_le_mul_of_nonneg_left (exp_neg_sq_le_one _) (abs_nonneg y)).trans
            (by simpa using hymax))
        _ ≤ 2 * max K 0 + J + 1 := by linarith
    · intro h
      omega
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    rw [norm_realJet_seed y₀ y δ a hrpos u hδ]
    have hglobal : |y| * δ ^ r * |herm r (δ * (u - a))| *
        Real.exp (-(δ * (u - a)) ^ 2) ≤ J := by
      calc
        |y| * δ ^ r * |herm r (δ * (u - a))| * Real.exp (-(δ * (u - a)) ^ 2) =
            |y| * (δ ^ r * |herm r (δ * (u - a))| *
              Real.exp (-(δ * (u - a)) ^ 2)) := by ring
        _ ≤ J := mul_le_mul hymax (gaussian_jet_uniform N r hrN hρ hδ hδa u)
          (by positivity) hK
    refine ⟨hglobal.trans (by linarith), fun _ => ?_⟩
    change |y| * δ ^ r * |herm r (δ * (u - a))| * Real.exp (-(δ * (u - a)) ^ 2) ≤
      J * (2 * ρ + 4) / (1 + max u 0)
    by_cases hu : 1 ≤ u
    · rw [max_eq_left (by linarith : 0 ≤ u)]
      calc
        |y| * δ ^ r * |herm r (δ * (u - a))| * Real.exp (-(δ * (u - a)) ^ 2) =
            |y| * (δ ^ r * |herm r (δ * (u - a))| *
              Real.exp (-(δ * (u - a)) ^ 2)) := by ring
        _ ≤ max K 0 * (R * (2 * ρ + 4) / (1 + u)) :=
          mul_le_mul hymax (gaussian_jet_late N r hrN hrpos hρ hδ hδa hu)
            (by positivity) hK
        _ = J * (2 * ρ + 4) / (1 + u) := by dsimp [J]; ring
    · refine hglobal.trans ((le_div_iff₀ (hden u)).2 ?_)
      have hmax : max u 0 ≤ 1 := max_le (by linarith) (by norm_num)
      nlinarith

end Hilbert16.OneRateLayers.PathSupply
