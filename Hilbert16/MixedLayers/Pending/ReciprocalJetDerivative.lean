import Hilbert16.MixedLayers.SmallResidueDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private lemma reciprocalLeibniz_sum_identity (n : ℕ) (A B : ℕ → ℂ) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
        (A (i + 1) * B (n - i) + A i * B (n - i + 1))) =
      ∑ i ∈ Finset.range (n + 2), ((n + 1).choose i : ℂ) * A i * B (n + 1 - i) := by
  classical
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,
    Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_self, Nat.sub_zero]
  have hshift₁ : ∀ i ∈ Finset.range n, n - (i + 1) + 1 = n - i := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    omega
  have hshift₂ : ∀ i ∈ Finset.range n, n + 1 - (i + 1) = n - i := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    omega
  have hleftShift :
      (∑ i ∈ Finset.range n, (n.choose (i + 1) : ℂ) *
          (A (i + 1) * B (n - (i + 1) + 1))) =
        ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℂ) * (A (i + 1) * B (n - i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hshift₁ i hi]
  have hrightShift :
      (∑ i ∈ Finset.range n, ((n + 1).choose (i + 1) : ℂ) * A (i + 1) *
          B (n + 1 - (i + 1))) =
        ∑ i ∈ Finset.range n, ((n + 1).choose (i + 1) : ℂ) * A (i + 1) * B (n - i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hshift₂ i hi]
  rw [hleftShift, hrightShift]
  have hmain :
      (∑ i ∈ Finset.range n, (n.choose i : ℂ) * (A (i + 1) * B (n - i))) +
        ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℂ) * (A (i + 1) * B (n - i)) =
      ∑ i ∈ Finset.range n, ((n + 1).choose (i + 1) : ℂ) * A (i + 1) * B (n - i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hchoose : ((n + 1).choose (i + 1) : ℂ) =
        (n.choose i : ℂ) + (n.choose (i + 1) : ℂ) := by
      exact_mod_cast Nat.choose_succ_succ' n i
    rw [hchoose]
    ring
  calc
    _ = ((∑ i ∈ Finset.range n, (n.choose i : ℂ) * (A (i + 1) * B (n - i))) +
          ∑ i ∈ Finset.range n, (n.choose (i + 1) : ℂ) * (A (i + 1) * B (n - i))) +
        (A (n + 1) * B 0 + A 0 * B (n + 1)) := by ring
    _ = (∑ i ∈ Finset.range n, ((n + 1).choose (i + 1) : ℂ) * A (i + 1) * B (n - i)) +
        (A (n + 1) * B 0 + A 0 * B (n + 1)) := by rw [hmain]
    _ = _ := by ring

private lemma analyticAt_iteratedDeriv_reciprocal_helper {f : ℂ → ℂ} {x : ℂ}
    (n : ℕ) (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (iteratedDeriv n f) x := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih =>
      rw [iteratedDeriv_succ']
      exact ih hf.deriv

private lemma iteratedDeriv_mul_analyticAt {f g : ℂ → ℂ} {x : ℂ} (n : ℕ)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    iteratedDeriv n (f * g) x =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
        iteratedDeriv i f x * iteratedDeriv (n - i) g x := by
  induction n generalizing f g x with
  | zero => simp
  | succ n ih =>
      obtain ⟨rf, hrf, hfan⟩ := hf.exists_ball_analyticOnNhd
      obtain ⟨rg, hrg, hgan⟩ := hg.exists_ball_analyticOnNhd
      have hr : 0 < min rf rg := lt_min hrf hrg
      have hEq : iteratedDeriv n (f * g) =ᶠ[nhds x]
          (fun y => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
            iteratedDeriv i f y * iteratedDeriv (n - i) g y) := by
        filter_upwards [Metric.ball_mem_nhds x hr] with y hy
        exact ih (hfan y (Metric.ball_subset_ball (min_le_left _ _) hy))
          (hgan y (Metric.ball_subset_ball (min_le_right _ _) hy))
      rw [iteratedDeriv_succ, hEq.deriv_eq]
      have hdiff : ∀ i ∈ Finset.range (n + 1),
          DifferentiableAt ℂ (fun y => (n.choose i : ℂ) *
            iteratedDeriv i f y * iteratedDeriv (n - i) g y) x := by
        intro i hi
        exact ((differentiableAt_const (n.choose i : ℂ)).mul
          (analyticAt_iteratedDeriv_reciprocal_helper i hf).differentiableAt).mul
          (analyticAt_iteratedDeriv_reciprocal_helper (n - i) hg).differentiableAt
      rw [deriv_fun_sum hdiff]
      calc
        ∑ i ∈ Finset.range (n + 1),
            deriv (fun y => (n.choose i : ℂ) * iteratedDeriv i f y *
              iteratedDeriv (n - i) g y) x =
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
            (iteratedDeriv (i + 1) f x * iteratedDeriv (n - i) g x +
              iteratedDeriv i f x * iteratedDeriv (n - i + 1) g x) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hfi : DifferentiableAt ℂ (iteratedDeriv i f) x :=
            (analyticAt_iteratedDeriv_reciprocal_helper i hf).differentiableAt
          have hgi : DifferentiableAt ℂ (iteratedDeriv (n - i) g) x :=
            (analyticAt_iteratedDeriv_reciprocal_helper (n - i) hg).differentiableAt
          let c : ℂ := n.choose i
          let F : ℂ → ℂ := fun y => c * iteratedDeriv i f y
          have hF : DifferentiableAt ℂ F x := (differentiableAt_const c).mul hfi
          change deriv (fun y : ℂ => F y * iteratedDeriv (n - i) g y) x = _
          rw [deriv_fun_mul hF hgi]
          change deriv F x * iteratedDeriv (n - i) g x +
              F x * deriv (iteratedDeriv (n - i) g) x = _
          rw [show deriv F x = c * deriv (iteratedDeriv i f) x by
            simp [F, c, deriv_const_mul_field],
            show F x = c * iteratedDeriv i f x by rfl,
            ← iteratedDeriv_succ, ← iteratedDeriv_succ]
          simp [c]
          ring
        _ = ∑ i ∈ Finset.range (n + 2), ((n + 1).choose i : ℂ) *
              iteratedDeriv i f x * iteratedDeriv (n + 1 - i) g x := by
          simpa [mul_assoc] using reciprocalLeibniz_sum_identity n
            (fun k => iteratedDeriv k f x) (fun k => iteratedDeriv k g x)

private lemma normalized_iteratedDeriv_mul_analyticAt {f g : ℂ → ℂ} {j : ℕ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    iteratedDeriv j (f * g) 0 / (j.factorial : ℂ) =
      ∑ i ∈ Finset.range (j + 1),
        (iteratedDeriv i f 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (j - i) g 0 / ((j - i).factorial : ℂ)) := by
  rw [iteratedDeriv_mul_analyticAt j hf hg]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hchoose :
      (j.choose i : ℂ) * (i.factorial : ℂ) * ((j - i).factorial : ℂ) =
        (j.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
  have hcoef : (j.choose i : ℂ) / (j.factorial : ℂ) =
      1 / ((i.factorial : ℂ) * ((j - i).factorial : ℂ)) := by
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos j).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_pos (j - i)).ne']
    exact hchoose
  calc
    (j.choose i : ℂ) * iteratedDeriv i f 0 * iteratedDeriv (j - i) g 0 *
        (j.factorial : ℂ)⁻¹ =
        ((j.choose i : ℂ) / (j.factorial : ℂ)) *
          (iteratedDeriv i f 0 * iteratedDeriv (j - i) g 0) := by ring
    _ = (1 / ((i.factorial : ℂ) * ((j - i).factorial : ℂ))) *
          (iteratedDeriv i f 0 * iteratedDeriv (j - i) g 0) := by rw [hcoef]
    _ = (iteratedDeriv i f 0 / (i.factorial : ℂ)) *
          (iteratedDeriv (j - i) g 0 / ((j - i).factorial : ℂ)) := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos i).ne',
        Nat.cast_ne_zero.mpr (Nat.factorial_pos (j - i)).ne']

private lemma deriv_comp_add_const_helper (f : ℂ → ℂ) (a x : ℂ) :
    deriv (fun z => f (z + a)) x = deriv f (x + a) := by
  simp only [deriv, fderiv_comp_add_right]

private lemma iteratedDeriv_comp_add_const_helper (n : ℕ) (f : ℂ → ℂ) (a x : ℂ) :
    iteratedDeriv n (fun z => f (z + a)) x = iteratedDeriv n f (x + a) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      calc
        iteratedDeriv (n + 1) (fun z => f (z + a)) x =
            deriv (iteratedDeriv n (fun z => f (z + a))) x := by rw [iteratedDeriv_succ]
        _ = deriv (fun z => iteratedDeriv n f (z + a)) x := by
            congr 1
            funext y
            exact ih y
        _ = deriv (iteratedDeriv n f) (x + a) :=
          deriv_comp_add_const_helper (iteratedDeriv n f) a x
        _ = iteratedDeriv (n + 1) f (x + a) := by rw [iteratedDeriv_succ]

private lemma deriv_inv_comp_at_helper {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hx : f x ≠ 0) :
    deriv (fun y => (f y)⁻¹) x = -deriv f x / (f x) ^ 2 := by
  have hi : AnalyticAt ℂ (fun y => (f y)⁻¹) x := hf.inv hx
  have hEq : (fun y => f y * (f y)⁻¹) =ᶠ[nhds x] (fun _ => (1 : ℂ)) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      (compl_singleton_mem_nhds_iff.mpr hx)] with y hy
    exact mul_inv_cancel₀ hy
  have hdEq := hEq.deriv_eq
  rw [deriv_fun_mul hf.differentiableAt hi.differentiableAt, deriv_const] at hdEq
  have hrel : deriv f x / (f x) ^ 2 + deriv (fun y => (f y)⁻¹) x = 0 := by
    calc
      _ = (deriv f x * (f x)⁻¹ + f x * deriv (fun y => (f y)⁻¹) x) * (f x)⁻¹ := by
        field_simp [hx]
      _ = 0 := by rw [hdEq]; simp
  linear_combination hrel

private lemma deriv_pow_succ_helper (n : ℕ) (x : ℂ) :
    deriv (fun z : ℂ => z ^ (n + 1)) x = (n + 1 : ℂ) * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hp : DifferentiableAt ℂ (fun z : ℂ => z ^ (n + 1)) x :=
        (analyticAt_id.pow (n + 1)).differentiableAt
      calc
        deriv (fun z : ℂ => z ^ (Nat.succ n + 1)) x =
            deriv (fun z : ℂ => z ^ (n + 1) * z) x := by congr 1
        _ = (↑n + 1) * x ^ n * x + x ^ (n + 1) := by
            rw [deriv_fun_mul hp differentiableAt_fun_id, ih, deriv_id'']
            simp
        _ = ((↑n + 1) + 1) * (x ^ n * x) := by
            rw [pow_succ]
            simpa [mul_assoc] using (add_mul ((n : ℂ) + 1) 1 (x ^ n * x)).symm
        _ = ((Nat.succ n : ℂ) + 1) * x ^ Nat.succ n := by
            simp [Nat.cast_succ, pow_succ]

private lemma deriv_inv_pow_succ_helper (n : ℕ) {x : ℂ} (hx : x ≠ 0) :
    deriv (fun z : ℂ => (z ^ (n + 1))⁻¹) x =
      -((n + 1 : ℂ) * (x ^ (n + 2))⁻¹) := by
  have hpow : AnalyticAt ℂ (fun z : ℂ => z ^ (n + 1)) x := analyticAt_id.pow (n + 1)
  rw [deriv_inv_comp_at_helper hpow (pow_ne_zero _ hx), deriv_pow_succ_helper]
  field_simp [hx]
  rw [pow_succ, pow_succ]
  ring

private lemma iteratedDeriv_inv_formula_helper (n : ℕ) {x : ℂ} (hx : x ≠ 0) :
    iteratedDeriv n (fun z : ℂ => z⁻¹) x =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * (x ^ (n + 1))⁻¹ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      have hEq : iteratedDeriv n (fun z : ℂ => z⁻¹) =ᶠ[nhds x]
          (fun y => (-1 : ℂ) ^ n * (n.factorial : ℂ) * (y ^ (n + 1))⁻¹) := by
        filter_upwards [isOpen_ne.mem_nhds hx] with y hy
        exact ih hy
      rw [iteratedDeriv_succ, hEq.deriv_eq, deriv_const_mul_field,
        deriv_inv_pow_succ_helper n hx]
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      ring

private lemma normalized_reciprocalFactor (a : ℂ) (ha : a ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun w : ℂ => (w + a)⁻¹) 0 / (n.factorial : ℂ) =
      (-1 : ℂ) ^ n * a⁻¹ * (a⁻¹) ^ n := by
  rw [iteratedDeriv_comp_add_const_helper n (fun z : ℂ => z⁻¹) a 0,
    zero_add, iteratedDeriv_inv_formula_helper n ha]
  have hpow : (a ^ (n + 1))⁻¹ = a⁻¹ * (a⁻¹) ^ n := by
    rw [← inv_pow, pow_succ]
    ring
  rw [hpow]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne']

private lemma reciprocalAntidiag_sum_insert {I : Type*} [DecidableEq I]
    (J : Finset I) (i : I) (hi : i ∉ J) (a : I → ℂ) (q : ℕ) :
    (∑ u ∈ Finset.piAntidiag (insert i J) q, ∏ j ∈ insert i J, a j ^ u j) =
      ∑ k ∈ Finset.range (q + 1), a i ^ k *
        ∑ u ∈ Finset.piAntidiag J (q - k), ∏ j ∈ J, a j ^ u j := by
  classical
  rw [← Finset.cons_eq_insert i J hi, Finset.piAntidiag_cons hi q,
    Finset.sum_disjiUnion]
  simp_rw [Finset.sum_map]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hui : u i = 0 := by
    by_contra hne
    have hmem := (Finset.mem_piAntidiag.mp hu).2 i hne
    exact hi hmem
  have hnot : ∀ j ∈ J, j ≠ i := by
    intro j hj
    exact ne_of_mem_of_not_mem hj hi
  let f : I → ℕ := u + fun t => if t = i then p else 0
  have hfi : f i = p := by simp [f, hui]
  have hfj : ∀ j ∈ J, f j = u j := by
    intro j hj
    simp [f, hnot j hj]
  change (∏ j ∈ Finset.cons i J hi, a j ^ f j) = _
  rw [Finset.cons_eq_insert i J hi, Finset.prod_insert hi, hfi]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [hfj j hj]

private lemma reciprocalProduct_normalized_derivative {I : Type*} [DecidableEq I]
    (J : Finset I) (d : I → ℂ) (hd : ∀ j ∈ J, d j ≠ 0) (q : ℕ) :
    iteratedDeriv q (fun w : ℂ => ∏ j ∈ J, (w + d j)⁻¹) 0 / (q.factorial : ℂ) =
      (-1 : ℂ) ^ q * (∏ j ∈ J, (d j)⁻¹) *
        ∑ u ∈ Finset.piAntidiag J q, ∏ j ∈ J, ((d j)⁻¹) ^ u j := by
  classical
  induction J using Finset.induction_on generalizing d q with
  | empty =>
      by_cases hq : q = 0
      · subst q
        simp
      · simp [iteratedDeriv_const, hq]
  | @insert i J hi ih =>
      have hdi : d i ≠ 0 := hd i (by simp)
      have hdJ : ∀ j ∈ J, d j ≠ 0 := fun j hj => hd j (by simp [hj])
      have hshift : AnalyticAt ℂ (fun w : ℂ => w + d i) 0 :=
        analyticAt_id.add analyticAt_const
      have hfactor : AnalyticAt ℂ (fun w : ℂ => (w + d i)⁻¹) 0 :=
        hshift.inv (by simpa using hdi)
      have hrest : AnalyticAt ℂ (fun w : ℂ => ∏ j ∈ J, (w + d j)⁻¹) 0 := by
        have hdenProd : AnalyticAt ℂ (∏ j ∈ J, (fun w : ℂ => w + d j)) 0 :=
          J.analyticAt_prod (fun j hj => by
            have hc : AnalyticAt ℂ (fun _ : ℂ => d j) 0 := analyticAt_const
            exact analyticAt_id.add hc)
        have hdenEq : (∏ j ∈ J, (fun w : ℂ => w + d j)) =
            fun w => ∏ j ∈ J, (w + d j) := by
          funext w
          simp
        have hden : AnalyticAt ℂ (fun w : ℂ => ∏ j ∈ J, (w + d j)) 0 :=
          hdenEq ▸ hdenProd
        have hden0 : (∏ j ∈ J, d j) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun j hj => hdJ j hj)
        have hinv : AnalyticAt ℂ (fun w : ℂ => (∏ j ∈ J, (w + d j))⁻¹) 0 :=
          hden.inv (by simpa using hden0)
        simpa [Finset.prod_inv_distrib] using hinv
      have hprodFun : (fun w : ℂ => ∏ j ∈ insert i J, (w + d j)⁻¹) =
          (fun w : ℂ => (w + d i)⁻¹) * (fun w : ℂ => ∏ j ∈ J, (w + d j)⁻¹) := by
        funext w
        simp [Finset.prod_insert hi]
      calc
        iteratedDeriv q (fun w : ℂ => ∏ j ∈ insert i J, (w + d j)⁻¹) 0 /
            (q.factorial : ℂ) =
          ∑ k ∈ Finset.range (q + 1),
            (iteratedDeriv k (fun w : ℂ => (w + d i)⁻¹) 0 / (k.factorial : ℂ)) *
              (iteratedDeriv (q - k) (fun w : ℂ => ∏ j ∈ J, (w + d j)⁻¹) 0 /
                ((q - k).factorial : ℂ)) := by
          rw [hprodFun]
          exact normalized_iteratedDeriv_mul_analyticAt hfactor hrest
        _ = ∑ k ∈ Finset.range (q + 1),
            ((-1 : ℂ) ^ k * (d i)⁻¹ * ((d i)⁻¹) ^ k) *
              ((-1 : ℂ) ^ (q - k) * (∏ j ∈ J, (d j)⁻¹) *
                ∑ u ∈ Finset.piAntidiag J (q - k),
                  ∏ j ∈ J, ((d j)⁻¹) ^ u j) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [normalized_reciprocalFactor (d i) hdi k, ih d hdJ (q - k)]
        _ = (-1 : ℂ) ^ q * (∏ j ∈ insert i J, (d j)⁻¹) *
              ∑ u ∈ Finset.piAntidiag (insert i J) q, ∏ j ∈ insert i J, ((d j)⁻¹) ^ u j := by
          rw [Finset.prod_insert hi,
            reciprocalAntidiag_sum_insert J i hi (fun j => (d j)⁻¹) q,
            Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsum : k + (q - k) = q := Nat.add_sub_of_le hkq
          have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (q - k) = (-1 : ℂ) ^ q := by
            rw [← pow_add, hsum]
          calc
            _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (q - k)) *
                ((d i)⁻¹ * ((d i)⁻¹) ^ k * (∏ j ∈ J, (d j)⁻¹) *
                  ∑ u ∈ Finset.piAntidiag J (q - k),
                    ∏ j ∈ J, ((d j)⁻¹) ^ u j) := by ring
            _ = _ := by rw [hsign]; ring

 /-- Normalized derivatives of finite reciprocal products. Source: `08-mixed.tex:546–561`.

Use the geometric Taylor series of each reciprocal near zero, multiply over J, and extract degree q with Finset.piAntidiag; alternatively induct over J with normalized Leibniz and piAntidiag_insert. Constants: no analytic radius fixed across J; all d j in J nonzero; empty J and q=0 included. -/
theorem reciprocalProductJet_eq_iteratedDeriv {I : Type*} [DecidableEq I]
    (J : Finset I) (d : I → ℂ) (hd : ∀ j ∈ J, d j ≠ 0) (q : ℕ) :
    reciprocalProductJet J d q =
      iteratedDeriv q (fun w : ℂ => ∏ j ∈ J, (w + d j)⁻¹) 0 / (q.factorial : ℂ) := by
  simpa [reciprocalProductJet] using
    (reciprocalProduct_normalized_derivative J d hd q).symm

end Hilbert16.MixedLayers
