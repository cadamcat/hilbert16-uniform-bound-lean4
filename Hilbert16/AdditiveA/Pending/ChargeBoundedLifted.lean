import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeLifted
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeInfiniteBound
import Hilbert16.AdditiveA.Pending.ChargeLiftedProfile
import Hilbert16.AdditiveA.Pending.ChargeLiftedReal
import Hilbert16.AdditiveA.Pending.LogCurveVanishing
import Hilbert16.AdditiveA.Pending.LogMonomialCoeff
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The bounded inner clock transition in a lifted logarithm of the outer clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}

open Filter Topology

/-! ### The two expansions as functions of `(u, v) = (e^{-Λ/d}, e^{-Λ/d} Λ)` -/

/-- The five lifted small arguments at an inner clock `q` as functions of
`z = (u, v) = (e^{-Λ/d}, e^{-Λ/d} Λ)`. -/
private def liftArgs (d : ℕ) (q : ℂ) (z : ℂ × ℂ) : Fin 5 → ℂ :=
  ![Complex.exp (Complex.log q / d) * z.1,
    Complex.exp (Complex.log q / d) * (z.2 - z.1 * Complex.log q),
    z.2, z.1 * Complex.log q, Complex.exp (-Complex.log q / d) * Complex.log q]

/-- The infinite-anchor profile term of order `L` times `u^P`, as a function of `z = (u, v)`. -/
private def liftPhi (d L P : ℕ) (pre : Finset (ℤ × ℤ × ℕ × ℕ))
    (inf : ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ)
    (q : ℂ) (w : ComplexSpace a) (z : ℂ × ℂ) : ℂ :=
  ∑ π ∈ pre, chargePower d π.1 q * Complex.log q ^ π.2.2.1 *
    (z.1 ^ ((P : ℤ) - π.2.1 - π.2.2.2).toNat * z.2 ^ π.2.2.2) *
    ∑ j ∈ Finset.range L, chargeProfileSum L (inf π j) q (liftArgs d q z) w * z.1 ^ (d * j)

/-- The bounded formal term of order `N` times `u^P`, as a function of `z = (u, v)`. -/
private def liftPsi (N P : ℕ) (bpre : Finset (ℤ × ℕ))
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ) (q : ℂ) (w : ComplexSpace a)
    (z : ℂ × ℂ) : ℂ :=
  ∑ π ∈ bpre, (z.1 ^ ((P : ℤ) - π.1 - π.2).toNat * z.2 ^ π.2) *
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), c π ![i, j] q w * z.1 ^ i * z.2 ^ j

private theorem liftArgs_lifted (d : ℕ) (q Λ : ℂ) :
    liftArgs d q (Complex.exp (-Λ / d), Complex.exp (-Λ / d) * Λ) =
      chargeLiftedArguments d q Λ := by
  have h : Complex.exp (Complex.log q / d) * Complex.exp (-Λ / d) =
      Complex.exp ((Complex.log q - Λ) / d) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  funext i
  fin_cases i
  · simp [liftArgs, chargeLiftedArguments, h]
  · simp only [liftArgs, chargeLiftedArguments]
    simp
    rw [← h]
    ring
  · simp [liftArgs, chargeLiftedArguments]
  · simp [liftArgs, chargeLiftedArguments]
  · simp [liftArgs, chargeLiftedArguments]

private theorem lift_factor (d : ℕ) (Λ : ℂ) (P : ℕ) (β : ℤ) (f : ℕ) (h : β + f ≤ P) :
    Complex.exp (-Λ / d) ^ ((P : ℤ) - β - f).toNat * (Complex.exp (-Λ / d) * Λ) ^ f =
      Complex.exp (-Λ / d) ^ P * (Complex.exp (β * Λ / d) * Λ ^ f) := by
  have hm : ((((P : ℤ) - β - f).toNat : ℕ) : ℤ) = (P : ℤ) - β - f := Int.toNat_of_nonneg (by omega)
  have hmC : ((((P : ℤ) - β - f).toNat : ℕ) : ℂ) = (P : ℂ) - β - f := by
    have h2 := congrArg (fun x : ℤ => (x : ℂ)) hm
    push_cast at h2
    exact h2
  have e1 : Complex.exp (-Λ / d) ^ ((P : ℤ) - β - f).toNat * Complex.exp (-Λ / d) ^ f =
      Complex.exp (-Λ / d) ^ P * Complex.exp (β * Λ / d) := by
    rw [← pow_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    rw [hmC]
    ring
  rw [mul_pow, ← mul_assoc, e1]
  ring

private theorem lift_power_dj (d : ℕ) (hd : d ≠ 0) (Λ : ℂ) (j : ℕ) :
    Complex.exp (-Λ / d) ^ (d * j) = Complex.exp (-Λ) ^ j := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  push_cast
  field_simp

private theorem liftPhi_lifted (d L P : ℕ) (hd : d ≠ 0) (pre : Finset (ℤ × ℤ × ℕ × ℕ))
    (inf : ℤ × ℤ × ℕ × ℕ → ℕ → (Fin 2 → ℕ) → ℂ → (Fin 3 → ℂ) → ComplexSpace a → ℂ)
    (hP : ∀ π ∈ pre, π.2.1 + π.2.2.2 ≤ P) (q Λ : ℂ) (w : ComplexSpace a) :
    liftPhi d L P pre inf q w (Complex.exp (-Λ / d), Complex.exp (-Λ / d) * Λ) =
      Complex.exp (-Λ / d) ^ P * chargeLiftedProfileTerm d L pre inf q Λ w := by
  unfold liftPhi chargeLiftedProfileTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  simp only
  rw [liftArgs_lifted, lift_factor d Λ P π.2.1 π.2.2.2 (hP π hπ)]
  simp_rw [lift_power_dj d hd Λ]
  unfold chargeLiftedPrefactor
  ring

private theorem liftPsi_lifted (d N P : ℕ) (bpre : Finset (ℤ × ℕ))
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ)
    (hP : ∀ π ∈ bpre, π.1 + π.2 ≤ P) (q Λ : ℂ) (w : ComplexSpace a) :
    liftPsi N P bpre c q w (Complex.exp (-Λ / d), Complex.exp (-Λ / d) * Λ) =
      Complex.exp (-Λ / d) ^ P * chargeLiftedBoundedTerm d N bpre c q Λ w := by
  unfold liftPsi chargeLiftedBoundedTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  simp only
  rw [lift_factor d Λ P π.1 π.2 (hP π hπ)]
  ring

/-! ### Bounded families -/

/-- A complex function bounded on a set. -/
private def BddOn {α : Type*} (S : Set α) (f : α → ℂ) : Prop := ∃ C : ℝ, ∀ x ∈ S, ‖f x‖ ≤ C

private theorem BddOn.const {α : Type*} (S : Set α) (c : ℂ) : BddOn S fun _ => c :=
  ⟨‖c‖, fun _ _ => le_rfl⟩

private theorem BddOn.congr {α : Type*} {S : Set α} {f g : α → ℂ} (hg : BddOn S g)
    (h : ∀ x ∈ S, f x = g x) : BddOn S f := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun x hx => (h x hx) ▸ hC x hx⟩

private theorem BddOn.add {α : Type*} {S : Set α} {f g : α → ℂ} (hf : BddOn S f)
    (hg : BddOn S g) : BddOn S fun x => f x + g x := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  exact ⟨C₁ + C₂, fun x hx => (norm_add_le _ _).trans (add_le_add (h₁ x hx) (h₂ x hx))⟩

private theorem BddOn.sub {α : Type*} {S : Set α} {f g : α → ℂ} (hf : BddOn S f)
    (hg : BddOn S g) : BddOn S fun x => f x - g x := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  exact ⟨C₁ + C₂, fun x hx => (norm_sub_le _ _).trans (add_le_add (h₁ x hx) (h₂ x hx))⟩

private theorem BddOn.mul {α : Type*} {S : Set α} {f g : α → ℂ} (hf : BddOn S f)
    (hg : BddOn S g) : BddOn S fun x => f x * g x := by
  obtain ⟨C₁, h₁⟩ := hf
  obtain ⟨C₂, h₂⟩ := hg
  refine ⟨max C₁ 0 * max C₂ 0, fun x hx => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((h₁ x hx).trans (le_max_left _ _)) ((h₂ x hx).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

private theorem BddOn.pow {α : Type*} {S : Set α} {f : α → ℂ} (hf : BddOn S f) (n : ℕ) :
    BddOn S fun x => f x ^ n := by
  induction n with
  | zero => simpa using BddOn.const S 1
  | succ n ih =>
    simp_rw [pow_succ]
    exact ih.mul hf

private theorem BddOn.sum {α ι : Type*} {S : Set α} (s : Finset ι) {f : ι → α → ℂ}
    (h : ∀ i ∈ s, BddOn S (f i)) : BddOn S fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BddOn.const S 0
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem BddOn.cexp {α : Type*} {S : Set α} {f : α → ℂ} (hf : BddOn S f) :
    BddOn S fun x => Complex.exp (f x) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨Real.exp C, fun x hx => ?_⟩
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hC x hx))

/-! ### Elementary estimates -/

/-- The norm of the logarithm of an inner clock of modulus between `1` and `B`. -/
private theorem log_norm_le_of_le (B : ℝ) (q : ℂ) (hq1 : 1 ≤ ‖q‖) (hqB : ‖q‖ ≤ B) :
    ‖Complex.log q‖ ≤ |Real.log B| + Real.pi := by
  have hqpos : 0 < ‖q‖ := by linarith
  have hlog0 : 0 ≤ Real.log ‖q‖ := Real.log_nonneg hq1
  have hlogB : Real.log ‖q‖ ≤ Real.log B := Real.log_le_log hqpos hqB
  have h1 : |Real.log ‖q‖| ≤ |Real.log B| := by
    rw [abs_of_nonneg hlog0]
    exact hlogB.trans (le_abs_self _)
  have h2 : |Complex.arg q| ≤ Real.pi := Complex.abs_arg_le_pi q
  calc ‖Complex.log q‖ ≤ |(Complex.log q).re| + |(Complex.log q).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖q‖| + |Complex.arg q| := by rw [Complex.log_re, Complex.log_im]
    _ ≤ |Real.log B| + Real.pi := add_le_add h1 h2

/-- An inner clock has modulus larger than one. -/
private theorem one_lt_norm_of_mem_inner (X : AdditiveChargeData K model) {upper : Bool} {q : ℂ}
    (hq : q ∈ additiveInnerRoom X.threshold X.angle upper) : 1 < ‖q‖ :=
  lt_of_lt_of_le (lt_trans X.threshold_large hq.1) ((le_abs_self _).trans (Complex.abs_re_le_norm q))

/-- Absorbing the lower power of `1 + ‖Λ‖` and the extra powers of a bounded `ε`. -/
private theorem absorb_le {x ε E : ℝ} (hx : 1 ≤ x) (hε : 0 ≤ ε) (hεE : ε ≤ E) {P₁ P N : ℕ}
    (hP : P₁ ≤ P) : x ^ P₁ * ε ^ (N + P - P₁) ≤ E ^ (P - P₁) * (x ^ P * ε ^ N) := by
  have h1 : x ^ P₁ ≤ x ^ P := pow_le_pow_right₀ hx hP
  have h2 : ε ^ (N + P - P₁) = ε ^ N * ε ^ (P - P₁) := by
    rw [← pow_add]
    congr 1
    omega
  have h3 : ε ^ (P - P₁) ≤ E ^ (P - P₁) := pow_le_pow_left₀ hε hεE _
  have hx0 : 0 ≤ x := by linarith
  rw [h2]
  calc x ^ P₁ * (ε ^ N * ε ^ (P - P₁)) ≤ x ^ P * (ε ^ N * E ^ (P - P₁)) := by
        gcongr
    _ = E ^ (P - P₁) * (x ^ P * ε ^ N) := by ring

/-- Real outer clocks beyond a threshold depending on `B` form clock pairs with every inner clock of
modulus at most `B`. -/
private theorem clockRoom_real (X : AdditiveChargeData K model) (upper : Bool) (B : ℝ) :
    ∃ Q₀ : ℝ, ∀ Q : ℝ, Q₀ < Q → ∀ q ∈ additiveInnerRoom X.threshold X.angle upper, ‖q‖ ≤ B →
      (q, (Q : ℂ)) ∈ additiveAClockRoom X.threshold X.slope X.angle upper := by
  have hslope : 0 < X.slope := lt_of_lt_of_le one_pos X.slope_large
  have hlog := Real.isLittleO_log_id_atTop.bound (c := 1 / (2 * X.slope)) (by positivity)
  have hev : ∀ᶠ Q : ℝ in atTop, (‖Real.log Q‖ ≤ 1 / (2 * X.slope) * ‖id Q‖ ∧ 4 * B < Q) ∧
      (2 * B < Q ∧ 0 < Q) :=
    (hlog.and (eventually_gt_atTop _)).and ((eventually_gt_atTop _).and (eventually_gt_atTop _))
  obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.1 hev
  refine ⟨Q₁, fun Q hQ q hq hqB => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hQ₁ Q hQ.le
  have hQn : ‖(Q : ℂ)‖ = Q := by rw [Complex.norm_real, Real.norm_of_nonneg h4.le]
  refine ⟨hq.1, ?_, ?_, hq.2, ?_⟩
  · rw [hQn]
    linarith
  · rw [hQn, Complex.sub_re, Complex.ofReal_re]
    have hre : q.re ≤ B := (Complex.re_le_norm q).trans hqB
    have h5 : Real.log Q ≤ 1 / (2 * X.slope) * Q := by
      have := (le_abs_self (Real.log Q)).trans h1
      simpa [Real.norm_of_nonneg h4.le] using this
    have h6 : X.slope * Real.log Q ≤ Q / 2 := by
      calc X.slope * Real.log Q ≤ X.slope * (1 / (2 * X.slope) * Q) :=
            mul_le_mul_of_nonneg_left h5 hslope.le
        _ = Q / 2 := by field_simp
    linarith
  · have ha := X.angle_positive
    simp only [Complex.ofReal_re, Complex.ofReal_im, neg_zero, ite_self]
    nlinarith

/-! ### The bounded formal term as a combination of monomials `u^A v^B` -/

/-- The index set `(π, i, j)`, `i + j < N`, of the bounded formal term. -/
private def psiIdx (bpre : Finset (ℤ × ℕ)) (N : ℕ) : Finset (Σ _ : ℤ × ℕ, Σ _ : ℕ, ℕ) :=
  bpre.sigma fun _ => (Finset.range N).sigma fun i => Finset.range (N - i)

/-- The exponents `(A, B)` of the monomial `u^A v^B` of an index of the bounded formal term. -/
private def psiExp (P : ℕ) (x : Σ _ : ℤ × ℕ, Σ _ : ℕ, ℕ) : ℤ × ℕ :=
  ((((P : ℤ) - x.1.1 - x.1.2).toNat + x.2.1 : ℕ), x.1.2 + x.2.2)

/-- The coefficient of the monomial `u^A v^B` in the bounded formal term. -/
private def psiCoeff (bpre : Finset (ℤ × ℕ)) (N P : ℕ)
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ) (q : ℂ) (w : ComplexSpace a)
    (AB : ℤ × ℕ) : ℂ :=
  ∑ x ∈ (psiIdx bpre N).filter (fun x => psiExp P x = AB), c x.1 ![x.2.1, x.2.2] q w

private theorem liftPsi_eq_monomials (N P : ℕ) (bpre : Finset (ℤ × ℕ))
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ) (q : ℂ) (w : ComplexSpace a)
    (z : ℂ × ℂ) :
    liftPsi N P bpre c q w z = ∑ AB ∈ (psiIdx bpre N).image (psiExp P),
      psiCoeff bpre N P c q w AB * z.1 ^ AB.1.toNat * z.2 ^ AB.2 := by
  classical
  have h1 : liftPsi N P bpre c q w z = ∑ x ∈ psiIdx bpre N,
      c x.1 ![x.2.1, x.2.2] q w * z.1 ^ (psiExp P x).1.toNat * z.2 ^ (psiExp P x).2 := by
    unfold liftPsi psiIdx
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [psiExp, Int.toNat_natCast]
    rw [pow_add, pow_add]
    ring
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := psiIdx bpre N)
    (t := (psiIdx bpre N).image (psiExp P)) (g := psiExp P)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_congr rfl fun AB _ => ?_
  unfold psiCoeff
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.1 hx).2]

/-- The bounded formal term in `(u, v)` is bounded on a polydisc by a fixed multiple of its
supremum along the real curve `(s, -d s log s)`, `s ∈ [s₁, s₂]`: its coefficients are those of
finitely many independent logarithmic monomials. -/
private theorem liftPsi_bound_of_curve (d : ℕ) (hd : d ≠ 0) (N P : ℕ) (bpre : Finset (ℤ × ℕ))
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂) (R₁ R₂ : ℝ) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ) (q : ℂ)
      (w : ComplexSpace a) (M : ℝ),
      (∀ s : ℝ, s₁ ≤ s → s ≤ s₂ →
        ‖liftPsi N P bpre c q w ((s : ℂ), -(d : ℂ) * s * (Real.log s : ℂ))‖ ≤ M) →
      ∀ z : ℂ × ℂ, ‖z.1‖ ≤ R₁ → ‖z.2‖ ≤ R₂ → ‖liftPsi N P bpre c q w z‖ ≤ C * M := by
  classical
  set S := (psiIdx bpre N).image (psiExp P) with hS
  obtain ⟨C₀, hC₀, hcoef⟩ := exists_coeff_bound_of_logMonomials S hs₁ hs
  refine ⟨C₀ * ∑ AB ∈ S, R₁ ^ AB.1.toNat * R₂ ^ AB.2, by positivity, ?_⟩
  intro c q w M hM z hz1 hz2
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s₁ le_rfl hs.le)
  have hS_nonneg : ∀ AB ∈ S, 0 ≤ AB.1 := by
    intro AB hAB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hAB
    exact Int.natCast_nonneg _
  have hK : ∀ AB ∈ S, ‖psiCoeff bpre N P c q w AB‖ ≤ C₀ * M := by
    have h1 := hcoef (fun AB => psiCoeff bpre N P c q w AB * (-(d : ℂ)) ^ AB.2) M (by
      intro s hs1 hs2
      have h3 := hM s hs1 hs2
      rw [liftPsi_eq_monomials] at h3
      convert h3 using 2
      refine Finset.sum_congr rfl fun AB hAB => ?_
      have hzp : (s : ℂ) ^ AB.1 = (s : ℂ) ^ AB.1.toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (hS_nonneg AB hAB)]
      simp only
      rw [hzp]
      ring)
    intro AB hAB
    have h2 := h1 AB hAB
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_natCast] at h2
    have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ AB.2 :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd)
    calc ‖psiCoeff bpre N P c q w AB‖ ≤ ‖psiCoeff bpre N P c q w AB‖ * (d : ℝ) ^ AB.2 :=
          le_mul_of_one_le_right (norm_nonneg _) hd1
      _ ≤ C₀ * M := h2
  rw [liftPsi_eq_monomials]
  calc ‖∑ AB ∈ S, psiCoeff bpre N P c q w AB * z.1 ^ AB.1.toNat * z.2 ^ AB.2‖
      ≤ ∑ AB ∈ S, ‖psiCoeff bpre N P c q w AB * z.1 ^ AB.1.toNat * z.2 ^ AB.2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ AB ∈ S, (C₀ * M) * R₁ ^ AB.1.toNat * R₂ ^ AB.2 := by
        refine Finset.sum_le_sum fun AB hAB => ?_
        rw [norm_mul, norm_mul, norm_pow, norm_pow]
        have hCM : 0 ≤ C₀ * M := mul_nonneg hC₀.le hM0
        gcongr
        exact hK AB hAB
    _ = C₀ * (∑ AB ∈ S, R₁ ^ AB.1.toNat * R₂ ^ AB.2) * M := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun AB _ => ?_
        ring

/-! ### The profile term in `(u, v)`: analyticity and bounds -/

private theorem liftPhi_analyticAt (X : AdditiveChargeData K model) (word : List (Fin a))
    (upper : Bool) (n L P : ℕ) {q : ℂ} (hq : q ∈ additiveInnerRoom X.threshold X.angle upper)
    {w : ComplexSpace a} (hw : w ∈ X.room) {z : ℂ × ℂ}
    (hz : chargeTail (liftArgs X.denominator q z) ∈ Metric.ball 0 X.radius) :
    AnalyticAt ℂ
      (liftPhi X.denominator L P (X.prefactors word upper n) (X.infinite word upper n) q w) z := by
  have htail : AnalyticAt ℂ (fun z : ℂ × ℂ => chargeTail (liftArgs X.denominator q z)) z := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · simp only [chargeTail, liftArgs]
      simp
      exact analyticAt_snd
    · simp only [chargeTail, liftArgs]
      simp
      exact analyticAt_fst.mul analyticAt_const
    · simp only [chargeTail, liftArgs]
      simp
      exact analyticAt_const
  have hinf : ∀ π j α, AnalyticAt ℂ (fun z : ℂ × ℂ =>
      X.infinite word upper n π j α q (chargeTail (liftArgs X.denominator q z)) w) z := by
    intro π j α
    have h1 := X.infinite_analytic word upper n π j α
      (q, chargeTail (liftArgs X.denominator q z), w) ⟨hq, hz, hw⟩
    have h2 : AnalyticAt ℂ (fun z : ℂ × ℂ => (q, chargeTail (liftArgs X.denominator q z), w)) z :=
      analyticAt_const.prod (htail.prod analyticAt_const)
    have h3 := AnalyticAt.comp (f := fun z : ℂ × ℂ => (q, chargeTail (liftArgs X.denominator q z), w))
      h1 h2
    exact h3
  have h0 : AnalyticAt ℂ (fun z : ℂ × ℂ => liftArgs X.denominator q z 0) z := by
    simp only [liftArgs]
    simp
    exact analyticAt_const.mul analyticAt_fst
  have h1 : AnalyticAt ℂ (fun z : ℂ × ℂ => liftArgs X.denominator q z 1) z := by
    simp only [liftArgs]
    simp
    exact analyticAt_const.mul (analyticAt_snd.sub (analyticAt_fst.mul analyticAt_const))
  unfold liftPhi chargeProfileSum
  refine Finset.analyticAt_fun_sum _ fun π _ => ?_
  refine AnalyticAt.mul ?_ (Finset.analyticAt_fun_sum _ fun j _ => ?_)
  · exact analyticAt_const.mul ((analyticAt_fst.pow _).mul (analyticAt_snd.pow _))
  · refine AnalyticAt.mul (Finset.analyticAt_fun_sum _ fun i _ =>
      Finset.analyticAt_fun_sum _ fun j' _ => ?_) (analyticAt_fst.pow _)
    exact ((hinf π j _).mul (h0.pow i)).mul (h1.pow j')

/-- The set of admissible `(q, w, z)` for the bound of the profile term in `(u, v)`. -/
private def phiDomain (X : AdditiveChargeData K model) (upper : Bool) (B : ℝ) :
    Set (ℂ × ComplexSpace a × (ℂ × ℂ)) :=
  {x | x.1 ∈ additiveInnerRoom X.threshold X.angle upper ∧ ‖x.1‖ ≤ B ∧ x.2.1 ∈ X.room ∧
    ‖x.2.2.1‖ ≤ 1 ∧ ‖x.2.2.2‖ ≤ X.radius ∧
    chargeTail (liftArgs X.denominator x.1 x.2.2) ∈ Metric.ball 0 (X.radius / 2)}

private theorem liftPhi_bdd (X : AdditiveChargeData K model) (word : List (Fin a))
    (upper : Bool) (n L P : ℕ) (B : ℝ) :
    BddOn (phiDomain X upper B) (fun x => liftPhi X.denominator L P (X.prefactors word upper n)
      (X.infinite word upper n) x.1 x.2.1 x.2.2) := by
  set S := phiDomain X upper B with hS
  have hlog : BddOn S fun x => Complex.log x.1 :=
    ⟨|Real.log B| + Real.pi, fun x hx =>
      log_norm_le_of_le B x.1 (one_lt_norm_of_mem_inner X hx.1).le hx.2.1⟩
  have hz1 : BddOn S fun x => x.2.2.1 := ⟨1, fun x hx => hx.2.2.2.1⟩
  have hz2 : BddOn S fun x => x.2.2.2 := ⟨X.radius, fun x hx => hx.2.2.2.2.1⟩
  have hpow : ∀ j : ℤ, BddOn S fun x => chargePower X.denominator j x.1 := by
    intro j
    refine (BddOn.cexp (hlog.mul (BddOn.const S ((j : ℂ) / X.denominator)))).congr
      fun x hx => ?_
    have hq0 : x.1 ≠ 0 := by
      intro h
      have := one_lt_norm_of_mem_inner X hx.1
      rw [h, norm_zero] at this
      linarith
    unfold chargePower
    rw [Complex.cpow_def_of_ne_zero hq0]
  have hexp : BddOn S fun x => Complex.exp (Complex.log x.1 / X.denominator) :=
    (BddOn.cexp (hlog.mul (BddOn.const S (1 / X.denominator)))).congr fun x _ => by
      rw [mul_one_div]
  have hinf : ∀ π j α, BddOn S fun x =>
      X.infinite word upper n π j α x.1 (chargeTail (liftArgs X.denominator x.1 x.2.2)) x.2.1 := by
    intro π j α
    obtain ⟨C, _, hC⟩ := X.infinite_bound word upper n π j α
    exact ⟨C, fun x hx => hC x.1 hx.1 _ hx.2.2.2.2.2 x.2.1 hx.2.2.1⟩
  have h0 : BddOn S fun x => liftArgs X.denominator x.1 x.2.2 0 :=
    (hexp.mul hz1).congr fun x _ => by simp [liftArgs]
  have h1 : BddOn S fun x => liftArgs X.denominator x.1 x.2.2 1 :=
    (hexp.mul (hz2.sub (hz1.mul hlog))).congr fun x _ => by simp [liftArgs]
  unfold liftPhi chargeProfileSum
  refine BddOn.sum _ fun π _ => ?_
  refine (((hpow π.1).mul (hlog.pow _)).mul ((hz1.pow _).mul (hz2.pow _))).mul
    (BddOn.sum _ fun j _ => ?_)
  refine (BddOn.sum _ fun i _ => BddOn.sum _ fun j' _ => ?_).mul (hz1.pow _)
  exact ((hinf π j _).mul (h0.pow i)).mul (h1.pow j')

private theorem liftPsi_analyticAt (N P : ℕ) (bpre : Finset (ℤ × ℕ))
    (c : ℤ × ℕ → (Fin 2 → ℕ) → ℂ → ComplexSpace a → ℂ) (q : ℂ) (w : ComplexSpace a)
    (z : ℂ × ℂ) : AnalyticAt ℂ (liftPsi N P bpre c q w) z := by
  unfold liftPsi
  refine Finset.analyticAt_fun_sum _ fun π _ => ?_
  refine ((analyticAt_fst.pow _).mul (analyticAt_snd.pow _)).mul
    (Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => ?_)
  exact (analyticAt_const.mul (analyticAt_fst.pow _)).mul (analyticAt_snd.pow _)

/-- The three tail arguments lie in a ball once their three sizes do. -/
private theorem tail_mem_ball (d : ℕ) (q : ℂ) (z : ℂ × ℂ) {r : ℝ} (hr : 0 < r)
    (h1 : ‖z.1 * Complex.log q‖ < r) (h2 : ‖z.2‖ < r)
    (h3 : ‖Complex.exp (-Complex.log q / d) * Complex.log q‖ < r) :
    chargeTail (liftArgs d q z) ∈ Metric.ball 0 r := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
  intro i
  fin_cases i
  · simpa [chargeTail, liftArgs] using h2
  · simpa [chargeTail, liftArgs] using h1
  · simpa [chargeTail, liftArgs] using h3

private theorem norm_cexp_neg_div (d : ℕ) (Λ : ℂ) :
    ‖Complex.exp (-Λ / d)‖ = Real.exp (-Λ.re / d) := by
  rw [Complex.norm_exp, Complex.div_natCast_re, Complex.neg_re]

/-- The real curve `(s, -d s log s)` is the point `(e^{-Λ/d}, e^{-Λ/d} Λ)` at `Λ = -d log s`. -/
private theorem curve_point (d : ℕ) (hd : d ≠ 0) {s : ℝ} (hs : 0 < s) {Λs : ℝ}
    (hΛs : Λs = -(d : ℝ) * Real.log s) :
    ((1 : ℂ) * s, -(d : ℂ) * s * (Real.log s : ℂ)) =
      (Complex.exp (-(Λs : ℂ) / d), Complex.exp (-(Λs : ℂ) / d) * (Λs : ℂ)) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have h1 : -(Λs : ℂ) / d = (Real.log s : ℂ) := by
    rw [hΛs]
    push_cast
    field_simp
  have h2 : Complex.exp (Real.log s : ℂ) = (s : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hs]
  rw [h1, h2, hΛs]
  ext
  · simp
  · push_cast
    ring

/-- The tail of arguments in a ball lies in the ball. -/
private theorem chargeTail_mem_ball {ζ : Fin 5 → ℂ} {r : ℝ} (h : ζ ∈ Metric.ball 0 r) :
    chargeTail ζ ∈ Metric.ball 0 r := by
  rw [mem_ball_zero_iff] at h ⊢
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) h
  intro i
  fin_cases i
  · exact norm_le_pi_norm _ 2
  · exact norm_le_pi_norm _ 3
  · exact norm_le_pi_norm _ 4

/-- At real logarithms beyond a threshold, the profile term of order `N + P` and the bounded formal
term of order `N` differ by `(1 + Λ)^P (e^{-Λ/d} (1 + Λ))^N`, and the lifted arguments lie in the
half-radius ball (`bounded_transition` at the real outer clock `e^Λ`, `lifted_fringe_profile` at the
real logarithm). -/
private theorem real_profile_bounded (X : AdditiveChargeData K model) (word : List (Fin a))
    (upper : Bool) (n : ℕ) {P₁ P : ℕ} (hPP : P₁ ≤ P)
    (hP₁ : ∀ (B : ℝ) (M : ℕ),
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ X.liftedProportion word upper n →
      ∃ T constant : ℝ, 0 < constant ∧
      ∀ q : ℂ, q ∈ additiveInnerRoom X.threshold X.angle upper → ‖q‖ ≤ B →
      ∀ Λ : ℂ, T < Λ.re →
      chargeLiftedArguments X.denominator q Λ ∈ Metric.ball 0 (X.radius / 2) →
      ∀ w ∈ X.room, ∀ R : ℝ, Real.exp Λ.re ≤ 4 * R → R ≤ 4 * Real.exp Λ.re →
      ∀ J : ℕ, proportion * Real.exp Λ.re ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * Real.exp Λ.re →
        ‖chargeLiftedFringeTerm X.denominator (X.prefactors word upper n) (X.fringe word upper n)
              J R q Λ w -
            chargeLiftedProfileTerm X.denominator (M + P₁) (X.prefactors word upper n)
              (X.infinite word upper n) q Λ w‖ ≤
          constant * (1 + ‖Λ‖) ^ P₁ * (Real.exp (-Λ.re / X.denominator) * (1 + ‖Λ‖)) ^ M)
    (B : ℝ) (N : ℕ) (hN : 0 < N) {proportion : ℝ} (hprop : 0 < proportion)
    (hprop' : proportion ≤ X.liftedProportion word upper n) :
    ∃ Λ₀ C₂ : ℝ, 0 ≤ Λ₀ ∧ 0 ≤ C₂ ∧ ∀ q ∈ additiveInnerRoom X.threshold X.angle upper, ‖q‖ ≤ B →
      ∀ w ∈ X.room, ∀ Λ : ℝ, Λ₀ < Λ →
        chargeLiftedArguments X.denominator q Λ ∈ Metric.ball 0 (X.radius / 2) ∧
        ‖chargeLiftedProfileTerm X.denominator (N + P) (X.prefactors word upper n)
              (X.infinite word upper n) q Λ w -
            chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word upper n)
              (X.boundedFormal word upper n) q Λ w‖ ≤
          C₂ * (1 + Λ) ^ P * (Real.exp (-Λ / X.denominator) * (1 + Λ)) ^ N := by
  have hd : 1 ≤ X.denominator := X.denominator_pos
  have hd' : (0 : ℝ) < X.denominator := by exact_mod_cast X.denominator_pos
  obtain ⟨prop₀, hprop₀, hBT⟩ := X.bounded_transition word upper n B N hN
  have hp0 : 0 < min prop₀ proportion := lt_min hprop₀ hprop
  obtain ⟨T_N, C_N, hC_N, hBT'⟩ := hBT (min prop₀ proportion) hp0 (min_le_left _ _)
  obtain ⟨T₁, C₁, hC₁, hLF⟩ := hP₁ B (N + P - P₁) (min prop₀ proportion) hp0
    ((min_le_right _ _).trans hprop')
  obtain ⟨Q₀, hQ₀⟩ := clockRoom_real X upper B
  have he := Real.tendsto_exp_atTop
  have hev : ∀ᶠ Λ : ℝ in atTop, (T₁ < Λ ∧ T_N < Real.exp Λ) ∧
      (Q₀ < Real.exp Λ ∧ 2 ≤ min prop₀ proportion * Real.exp Λ) :=
    ((eventually_gt_atTop T₁).and (he.eventually (eventually_gt_atTop T_N))).and
      ((he.eventually (eventually_gt_atTop Q₀)).and
        ((he.const_mul_atTop hp0).eventually (eventually_ge_atTop 2)))
  obtain ⟨Λ₁, hΛ₁⟩ := eventually_atTop.1 hev
  refine ⟨max Λ₁ 0, C₁ * (1 + X.radius / 2) ^ (P - P₁) + C_N, le_max_right _ _,
    add_nonneg (mul_nonneg hC₁.le (pow_nonneg (by linarith [X.radius_positive]) _)) hC_N.le, ?_⟩
  intro q hq hqB w hw Λ hΛ
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hΛ₁ Λ (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hΛ))
  have hΛ0 : 0 < Λ := lt_of_le_of_lt (le_max_right _ _) hΛ
  have hQ0 : 0 < Real.exp Λ := Real.exp_pos Λ
  have hq0 : q ≠ 0 := by
    intro h
    have := one_lt_norm_of_mem_inner X hq
    rw [h, norm_zero] at this
    linarith
  have hclock := hQ₀ (Real.exp Λ) h3 q hq hqB
  have hlogQ : Real.log (Real.exp Λ) = Λ := Real.log_exp Λ
  obtain ⟨hargs, hfr, hbd⟩ := chargeLifted_real (a := a) X.denominator hq0 hQ0
  rw [hlogQ] at hargs hfr hbd
  have hmem : chargeLiftedArguments X.denominator q Λ ∈ Metric.ball 0 (X.radius / 2) := by
    rw [hargs]
    exact X.arguments_mem upper q _ hclock
  refine ⟨hmem, ?_⟩
  set p := min prop₀ proportion with hp_def
  have hJ1 : p * Real.exp Λ ≤ 2 * ((⌊p * Real.exp Λ⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (p * Real.exp Λ)
    linarith
  have hJ2 : ((⌊p * Real.exp Λ⌋₊ : ℕ) : ℝ) ≤ p * Real.exp Λ := Nat.floor_le (by positivity)
  have hre : ((Λ : ℂ)).re = Λ := Complex.ofReal_re Λ
  have hnorm : ‖(Λ : ℂ)‖ = Λ := by rw [Complex.norm_real, Real.norm_of_nonneg hΛ0.le]
  have hA := hLF q hq hqB Λ (by rw [hre]; exact h1) hmem w hw (Real.exp Λ)
    (by rw [hre]; linarith) (by rw [hre]; linarith) ⌊p * Real.exp Λ⌋₊
    (by rw [hre]; exact hJ1) (by rw [hre]; exact hJ2)
  rw [hre, hnorm, show N + P - P₁ + P₁ = N + P by omega] at hA
  have hQn : ‖((Real.exp Λ : ℝ) : ℂ)‖ = Real.exp Λ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hQ0.le]
  have hB := hBT' q _ hclock hqB (by rw [hQn]; exact h2) w hw (Real.exp Λ)
    (by rw [hQn]; linarith) (by rw [hQn]; linarith) ⌊p * Real.exp Λ⌋₊
    (by rw [hQn]; exact hJ1) (by rw [hQn]; exact hJ2)
  rw [← hfr, ← hbd, hQn] at hB
  have hrpow : Real.exp Λ ^ (-(1 : ℝ) / X.denominator) * (1 + Real.log (Real.exp Λ)) =
      Real.exp (-Λ / X.denominator) * (1 + Λ) := by
    rw [Real.rpow_def_of_pos hQ0, hlogQ]
    have : Λ * (-(1 : ℝ) / X.denominator) = -Λ / X.denominator := by ring
    rw [this]
  rw [hrpow] at hB
  set ε := Real.exp (-Λ / X.denominator) * (1 + Λ) with hε_def
  have hε0 : 0 ≤ ε := by positivity
  have hεE : ε ≤ 1 + X.radius / 2 := by
    have h5 : Real.exp (-Λ / X.denominator) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd'.le
    have h6 : ‖chargeLiftedArguments X.denominator q Λ 2‖ < X.radius / 2 :=
      lt_of_le_of_lt (norm_le_pi_norm _ 2) (mem_ball_zero_iff.1 hmem)
    have h7 : ‖chargeLiftedArguments X.denominator q Λ 2‖ = Real.exp (-Λ / X.denominator) * Λ := by
      simp only [chargeLiftedArguments]
      simp only [Matrix.cons_val]
      rw [norm_mul, norm_cexp_neg_div, hre, hnorm]
    rw [h7] at h6
    rw [hε_def]
    nlinarith
  have hx1 : (1 : ℝ) ≤ 1 + Λ := by linarith
  have habs := absorb_le hx1 hε0 hεE (N := N) hPP
  have htri : ‖chargeLiftedProfileTerm X.denominator (N + P) (X.prefactors word upper n)
        (X.infinite word upper n) q Λ w -
      chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word upper n)
        (X.boundedFormal word upper n) q Λ w‖ ≤
      ‖chargeLiftedFringeTerm X.denominator (X.prefactors word upper n) (X.fringe word upper n)
          ⌊p * Real.exp Λ⌋₊ (Real.exp Λ) q Λ w -
        chargeLiftedProfileTerm X.denominator (N + P) (X.prefactors word upper n)
          (X.infinite word upper n) q Λ w‖ +
      ‖chargeLiftedFringeTerm X.denominator (X.prefactors word upper n) (X.fringe word upper n)
          ⌊p * Real.exp Λ⌋₊ (Real.exp Λ) q Λ w -
        chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word upper n)
          (X.boundedFormal word upper n) q Λ w‖ := by
    rw [← norm_neg (_ - chargeLiftedProfileTerm _ _ _ _ _ _ _)]
    refine (norm_add_le _ _).trans_eq' ?_
    congr 1
    ring
  calc _ ≤ _ := htri
    _ ≤ C₁ * (1 + Λ) ^ P₁ * ε ^ (N + P - P₁) + C_N * ε ^ N := add_le_add hA hB
    _ ≤ C₁ * ((1 + X.radius / 2) ^ (P - P₁) * ((1 + Λ) ^ P * ε ^ N)) +
        C_N * ((1 + Λ) ^ P * ε ^ N) := by
      have h8 : ε ^ N ≤ (1 + Λ) ^ P * ε ^ N :=
        le_mul_of_one_le_left (pow_nonneg hε0 _) (one_le_pow₀ hx1)
      have h9 : C₁ * (1 + Λ) ^ P₁ * ε ^ (N + P - P₁) =
          C₁ * ((1 + Λ) ^ P₁ * ε ^ (N + P - P₁)) := by ring
      rw [h9]
      exact add_le_add (mul_le_mul_of_nonneg_left habs hC₁.le)
        (mul_le_mul_of_nonneg_left h8 hC_N.le)
    _ = (C₁ * (1 + X.radius / 2) ^ (P - P₁) + C_N) * (1 + Λ) ^ P * ε ^ N := by ring

/-- The bounded inner clock transition of charge data in a lifted logarithm `Λ` of the outer clock:
for a bounded inner clock `q`, any `Λ` with large real part and no condition on its imaginary part whose
lifted small arguments lie in the half-radius ball, the fringe term at the optimal `Q⁻¹`-order and an
anchor of the size of `e^{Re Λ}` is approximated by the bounded formal term of every positive order `N`
up to `(1 + ‖Λ‖)^P (e^{-Re Λ/d} (1 + ‖Λ‖))^N`, with `P` depending only on the charge. (Equivalently
`e^{P Re Λ/d} δ^{P+N}` with `δ = e^{-Re Λ/d} + ‖e^{-Λ/d} Λ‖`; without the factor the bound fails where
`e^{-Λ/d} Λ` is not small.) It follows from `bounded_transition` at real outer clocks, where the two
expansions in `Q^{-1/d}` and `Q^{-1/d} log Q` are compared as functions of two variables.
Source: `06-additive.tex:1385–1410`. -/
theorem AdditiveChargeData.bounded_transition_lifted (X : AdditiveChargeData K model)
    (word : List (Fin a)) (upper : Bool) (n : ℕ) :
    ∃ P : ℕ, ∀ (B : ℝ) (N : ℕ), 0 < N →
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ X.liftedProportion word upper n →
      ∃ T constant : ℝ, 0 < constant ∧
      ∀ q : ℂ, q ∈ additiveInnerRoom X.threshold X.angle upper → ‖q‖ ≤ B →
      ∀ Λ : ℂ, T < Λ.re →
      chargeLiftedArguments X.denominator q Λ ∈ Metric.ball 0 (X.radius / 2) →
      ∀ w ∈ X.room, ∀ R : ℝ, Real.exp Λ.re ≤ 4 * R → R ≤ 4 * Real.exp Λ.re →
      ∀ J : ℕ, proportion * Real.exp Λ.re ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * Real.exp Λ.re →
        ‖chargeLiftedFringeTerm X.denominator (X.prefactors word upper n) (X.fringe word upper n)
              J R q Λ w -
            chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word upper n)
              (X.boundedFormal word upper n) q Λ w‖ ≤
          constant * (1 + ‖Λ‖) ^ P * (Real.exp (-Λ.re / X.denominator) * (1 + ‖Λ‖)) ^ N := by
  classical
  have hd1 : 1 ≤ X.denominator := X.denominator_pos
  have hd0 : X.denominator ≠ 0 := by omega
  have hd' : (0 : ℝ) < X.denominator := by exact_mod_cast X.denominator_pos
  have hdR : (1 : ℝ) ≤ X.denominator := by exact_mod_cast hd1
  have hr₀ : 0 < X.radius := X.radius_positive
  obtain ⟨P₁, hP₁⟩ := X.lifted_fringe_profile word upper n
  obtain ⟨P, hPP, hPf, hPb⟩ : ∃ P : ℕ, P₁ ≤ P ∧
      (∀ π ∈ X.prefactors word upper n, π.2.1 + π.2.2.2 ≤ P) ∧
      (∀ π ∈ X.boundedPrefactors word upper n, π.1 + π.2 ≤ P) := by
    refine ⟨max P₁ (max ((X.prefactors word upper n).sup fun π => (π.2.1 + π.2.2.2).toNat)
      ((X.boundedPrefactors word upper n).sup fun π => (π.1 + π.2).toNat)), le_max_left _ _,
      ?_, ?_⟩
    · intro π hπ
      have h1 : (π.2.1 + π.2.2.2).toNat ≤
          (X.prefactors word upper n).sup fun π => (π.2.1 + π.2.2.2).toNat :=
        Finset.le_sup (f := fun π : ℤ × ℤ × ℕ × ℕ => (π.2.1 + π.2.2.2).toNat) hπ
      have h2 := Int.self_le_toNat (π.2.1 + π.2.2.2)
      have h3 := le_max_left ((X.prefactors word upper n).sup fun π => (π.2.1 + π.2.2.2).toNat)
        ((X.boundedPrefactors word upper n).sup fun π => (π.1 + π.2).toNat)
      have h4 := le_max_right P₁ (max ((X.prefactors word upper n).sup
        fun π => (π.2.1 + π.2.2.2).toNat)
        ((X.boundedPrefactors word upper n).sup fun π => (π.1 + π.2).toNat))
      omega
    · intro π hπ
      have h1 : (π.1 + π.2).toNat ≤
          (X.boundedPrefactors word upper n).sup fun π => (π.1 + π.2).toNat :=
        Finset.le_sup (f := fun π : ℤ × ℕ => (π.1 + π.2).toNat) hπ
      have h2 := Int.self_le_toNat (π.1 + π.2)
      have h3 := le_max_right ((X.prefactors word upper n).sup fun π => (π.2.1 + π.2.2.2).toNat)
        ((X.boundedPrefactors word upper n).sup fun π => (π.1 + π.2).toNat)
      have h4 := le_max_right P₁ (max ((X.prefactors word upper n).sup
        fun π => (π.2.1 + π.2.2.2).toNat)
        ((X.boundedPrefactors word upper n).sup fun π => (π.1 + π.2).toNat))
      omega
  refine ⟨P, ?_⟩
  intro B N hN proportion hprop hprop'
  obtain ⟨Λ₀, C₂, hΛ₀, hC₂, hreal⟩ :=
    real_profile_bounded X word upper n hPP hP₁ B N hN hprop hprop'
  obtain ⟨T₁, C₁, hC₁, hLF⟩ := hP₁ B (N + P - P₁) proportion hprop hprop'
  -- the radius of the polydisc in `u`
  have hlogB : 0 < |Real.log B| + Real.pi := by positivity
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = min 1 (X.radius / (4 * (|Real.log B| + Real.pi))) :=
    ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρ_def]
    exact lt_min one_pos (by positivity)
  have hρ1 : ρ ≤ 1 := by
    rw [hρ_def]
    exact min_le_left _ _
  have hρℓ : ρ * (|Real.log B| + Real.pi) ≤ X.radius / 4 := by
    have h1 : ρ ≤ X.radius / (4 * (|Real.log B| + Real.pi)) := by
      rw [hρ_def]
      exact min_le_right _ _
    calc ρ * (|Real.log B| + Real.pi)
        ≤ X.radius / (4 * (|Real.log B| + Real.pi)) * (|Real.log B| + Real.pi) :=
          mul_le_mul_of_nonneg_right h1 hlogB.le
      _ = X.radius / 4 := by field_simp
  obtain ⟨r₁, hr₁_def⟩ : ∃ r₁ : ℝ, r₁ = min ρ (X.radius / 2) := ⟨_, rfl⟩
  have hr₁0 : 0 < r₁ := by
    rw [hr₁_def]
    exact lt_min hρ0 (by positivity)
  -- the curve parameters
  obtain ⟨s₀, hs₀_def⟩ : ∃ s₀ : ℝ, s₀ = min (1 / 2) (Real.exp (-Λ₀ / X.denominator)) :=
    ⟨_, rfl⟩
  have hs₀0 : 0 < s₀ := by
    rw [hs₀_def]
    exact lt_min (by norm_num) (Real.exp_pos _)
  have hs₀1 : s₀ ≤ 1 / 2 := by
    rw [hs₀_def]
    exact min_le_left _ _
  have hs₀Λ : s₀ ≤ Real.exp (-Λ₀ / X.denominator) := by
    rw [hs₀_def]
    exact min_le_right _ _
  obtain ⟨C₃, hC₃_def⟩ : ∃ C₃ : ℝ, C₃ = C₂ * (X.denominator : ℝ) ^ (P + N) := ⟨_, rfl⟩
  have hC₃ : 0 ≤ C₃ := by
    rw [hC₃_def]
    positivity
  -- the difference of the two expansions along the real curve
  have hcurve : ∀ q ∈ additiveInnerRoom X.threshold X.angle upper, ‖q‖ ≤ B → ∀ w ∈ X.room,
      ∀ s : ℝ, 0 < s → s < s₀ →
        ‖liftPhi X.denominator (N + P) P (X.prefactors word upper n) (X.infinite word upper n) q w
              ((1 : ℂ) * s, -(X.denominator : ℂ) * s * (Real.log s : ℂ)) -
            liftPsi N P (X.boundedPrefactors word upper n) (X.boundedFormal word upper n) q w
              ((1 : ℂ) * s, -(X.denominator : ℂ) * s * (Real.log s : ℂ))‖ ≤
          C₃ * s ^ (P + N) * (1 + |Real.log s|) ^ (P + N) ∧
        (q, w, ((1 : ℂ) * s, -(X.denominator : ℂ) * s * (Real.log s : ℂ))) ∈
          phiDomain X upper B := by
    intro q hq hqB w hw s hs hss₀
    obtain ⟨Λs, hΛs⟩ : ∃ Λs : ℝ, Λs = -(X.denominator : ℝ) * Real.log s := ⟨_, rfl⟩
    have hs1 : s < 1 := by linarith
    have hlogs : Real.log s < 0 := Real.log_neg hs hs1
    have hΛs0 : Λ₀ < Λs := by
      have h1 : s < Real.exp (-Λ₀ / X.denominator) := lt_of_lt_of_le hss₀ hs₀Λ
      have h2 : Real.log s < -Λ₀ / X.denominator := (Real.log_lt_iff_lt_exp hs).2 h1
      rw [lt_div_iff₀ hd'] at h2
      rw [hΛs]
      linarith
    obtain ⟨hmem, hest⟩ := hreal q hq hqB w hw Λs hΛs0
    have hexps : Real.exp (-Λs / X.denominator) = s := by
      rw [hΛs, show -(-(X.denominator : ℝ) * Real.log s) / X.denominator = Real.log s by
        field_simp, Real.exp_log hs]
    have hcexp : Complex.exp (-(Λs : ℂ) / X.denominator) = (s : ℂ) := by
      rw [show -(Λs : ℂ) / (X.denominator : ℂ) = ((-Λs / X.denominator : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, hexps]
    rw [curve_point X.denominator hd0 hs hΛs]
    refine ⟨?_, ?_⟩
    · rw [liftPhi_lifted _ _ _ hd0 _ _ hPf, liftPsi_lifted X.denominator _ _ _ _ hPb, ← mul_sub,
        norm_mul, norm_pow, hcexp, Complex.norm_real, Real.norm_of_nonneg hs.le]
      rw [hexps] at hest
      have h1 : 1 + Λs ≤ X.denominator * (1 + |Real.log s|) := by
        rw [abs_of_neg hlogs, hΛs]
        nlinarith
      have h2 : 0 ≤ 1 + Λs := by
        rw [hΛs]
        nlinarith
      calc s ^ P * ‖chargeLiftedProfileTerm X.denominator (N + P) (X.prefactors word upper n)
              (X.infinite word upper n) q (Λs : ℂ) w -
            chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word upper n)
              (X.boundedFormal word upper n) q (Λs : ℂ) w‖
          ≤ s ^ P * (C₂ * (1 + Λs) ^ P * (s * (1 + Λs)) ^ N) :=
            mul_le_mul_of_nonneg_left hest (by positivity)
        _ = C₂ * s ^ (P + N) * (1 + Λs) ^ (P + N) := by
            rw [mul_pow, pow_add, pow_add]
            ring
        _ ≤ C₂ * s ^ (P + N) * (X.denominator * (1 + |Real.log s|)) ^ (P + N) := by
            gcongr
        _ = C₃ * s ^ (P + N) * (1 + |Real.log s|) ^ (P + N) := by
            rw [hC₃_def, mul_pow]
            ring
    · simp only [phiDomain, Set.mem_ofPred_eq]
      have h2 : ‖chargeLiftedArguments X.denominator q (Λs : ℂ) 2‖ < X.radius / 2 :=
        lt_of_le_of_lt (norm_le_pi_norm _ 2) (mem_ball_zero_iff.1 hmem)
      refine ⟨hq, hqB, hw, ?_, ?_, ?_⟩
      · rw [hcexp, Complex.norm_real, Real.norm_of_nonneg hs.le]
        linarith
      · exact (le_of_lt h2).trans (by linarith)
      · rw [liftArgs_lifted]
        exact chargeTail_mem_ball hmem
  -- the profile term in `(u, v)` is bounded
  obtain ⟨MΦ', hMΦ'⟩ := liftPhi_bdd X word upper n (N + P) P B
  have hMΦ : ∀ x ∈ phiDomain X upper B, ‖liftPhi X.denominator (N + P) P
      (X.prefactors word upper n) (X.infinite word upper n) x.1 x.2.1 x.2.2‖ ≤ max MΦ' 0 :=
    fun x hx => (hMΦ' x hx).trans (le_max_left _ _)
  -- the bounded term in `(u, v)` is bounded
  obtain ⟨Cψ, hCψ, hψ⟩ := liftPsi_bound_of_curve (a := a) X.denominator hd0 N P
    (X.boundedPrefactors word upper n) (s₁ := s₀ / 4) (s₂ := s₀ / 2) (by positivity)
    (by linarith) 1 X.radius zero_le_one hr₀.le
  obtain ⟨Mc, hMc_def⟩ : ∃ Mc : ℝ,
      Mc = max MΦ' 0 + C₃ * (1 + |Real.log (s₀ / 4)|) ^ (P + N) := ⟨_, rfl⟩
  have hMc0 : 0 ≤ Mc := by
    rw [hMc_def]
    have := le_max_right MΦ' 0
    positivity
  have hψc : ∀ q ∈ additiveInnerRoom X.threshold X.angle upper, ‖q‖ ≤ B → ∀ w ∈ X.room,
      ∀ z : ℂ × ℂ, ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ X.radius →
        ‖liftPsi N P (X.boundedPrefactors word upper n) (X.boundedFormal word upper n) q w z‖ ≤
          Cψ * Mc := by
    intro q hq hqB w hw
    refine hψ _ q w Mc ?_
    intro s hs1 hs2
    have hs : 0 < s := by linarith
    have hss : s < s₀ := by linarith
    obtain ⟨hD, hdom⟩ := hcurve q hq hqB w hw s hs hss
    rw [one_mul] at hD hdom
    have h1 := hMΦ _ hdom
    have hsle : s ≤ 1 := by linarith
    have hlog1 : Real.log (s₀ / 4) ≤ Real.log s := Real.log_le_log (by positivity) hs1
    have hlog2 : Real.log s ≤ 0 := Real.log_nonpos hs.le hsle
    have hlog3 : |Real.log s| ≤ |Real.log (s₀ / 4)| := by
      rw [abs_of_nonpos hlog2, abs_of_nonpos (hlog1.trans hlog2)]
      linarith
    have h2 : C₃ * s ^ (P + N) * (1 + |Real.log s|) ^ (P + N) ≤
        C₃ * (1 + |Real.log (s₀ / 4)|) ^ (P + N) := by
      have h3 : s ^ (P + N) ≤ 1 := pow_le_one₀ hs.le hsle
      have h4 : (1 + |Real.log s|) ^ (P + N) ≤ (1 + |Real.log (s₀ / 4)|) ^ (P + N) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      calc C₃ * s ^ (P + N) * (1 + |Real.log s|) ^ (P + N)
          ≤ C₃ * 1 * (1 + |Real.log (s₀ / 4)|) ^ (P + N) := by gcongr
        _ = C₃ * (1 + |Real.log (s₀ / 4)|) ^ (P + N) := by ring
    have h5 := norm_sub_le
      (liftPhi X.denominator (N + P) P (X.prefactors word upper n) (X.infinite word upper n) q w
        ((s : ℂ), -(X.denominator : ℂ) * s * (Real.log s : ℂ)))
      (liftPhi X.denominator (N + P) P (X.prefactors word upper n) (X.infinite word upper n) q w
          ((s : ℂ), -(X.denominator : ℂ) * s * (Real.log s : ℂ)) -
        liftPsi N P (X.boundedPrefactors word upper n) (X.boundedFormal word upper n) q w
          ((s : ℂ), -(X.denominator : ℂ) * s * (Real.log s : ℂ)))
    rw [sub_sub_cancel] at h5
    rw [hMc_def]
    linarith
  obtain ⟨MD, hMD_def⟩ : ∃ MD : ℝ, MD = max MΦ' 0 + Cψ * Mc := ⟨_, rfl⟩
  have hMD0 : 0 ≤ MD := by
    rw [hMD_def]
    have := le_max_right MΦ' 0
    have := mul_nonneg hCψ hMc0
    linarith
  have hE0 : 0 < 1 + X.radius / 2 := by linarith
  have hconst : 0 < MD / r₁ ^ (P + N) + C₁ * (1 + X.radius / 2) ^ (P - P₁) + 1 := by
    have := div_nonneg hMD0 (pow_pos hr₁0 (P + N)).le
    have := mul_pos hC₁ (pow_pos hE0 (P - P₁))
    linarith
  refine ⟨max T₁ (max 0 (-(X.denominator : ℝ) * Real.log ρ)),
    MD / r₁ ^ (P + N) + C₁ * (1 + X.radius / 2) ^ (P - P₁) + 1, hconst, ?_⟩
  intro q hq hqB Λ hΛ hζ w hw R hR1 hR2 J hJ1 hJ2
  have hT1 : T₁ < Λ.re := lt_of_le_of_lt (le_max_left _ _) hΛ
  have hT0 : 0 < Λ.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hΛ
  have hTρ : -(X.denominator : ℝ) * Real.log ρ < Λ.re :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hΛ
  obtain ⟨σ, hσ_def⟩ : ∃ σ : ℝ, σ = Real.exp (-Λ.re / X.denominator) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by
    rw [hσ_def]
    exact Real.exp_pos _
  have hσ1 : σ ≤ 1 := by
    rw [hσ_def, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd'.le
  have hσρ : σ < ρ := by
    have h1 : -Λ.re / X.denominator < Real.log ρ := by
      rw [div_lt_iff₀ hd']
      linarith
    calc σ < Real.exp (Real.log ρ) := by
          rw [hσ_def]
          exact Real.exp_lt_exp.2 h1
      _ = ρ := Real.exp_log hρ0
  have hζ2 : ‖Complex.exp (-Λ / X.denominator) * Λ‖ < X.radius / 2 :=
    lt_of_le_of_lt (norm_le_pi_norm (chargeLiftedArguments X.denominator q Λ) 2)
      (mem_ball_zero_iff.1 hζ)
  have hζ4 : ‖Complex.exp (-Complex.log q / X.denominator) * Complex.log q‖ < X.radius / 2 :=
    lt_of_le_of_lt (norm_le_pi_norm (chargeLiftedArguments X.denominator q Λ) 4)
      (mem_ball_zero_iff.1 hζ)
  have hlq : ‖Complex.log q‖ ≤ |Real.log B| + Real.pi :=
    log_norm_le_of_le B q (one_lt_norm_of_mem_inner X hq).le hqB
  have hU : ∀ z : ℂ × ℂ, ‖z.1‖ < ρ → ‖z.2‖ < X.radius / 2 →
      chargeTail (liftArgs X.denominator q z) ∈ Metric.ball 0 (X.radius / 2) := by
    intro z h1 h2
    refine tail_mem_ball _ q z (by positivity) ?_ h2 hζ4
    rw [norm_mul]
    calc ‖z.1‖ * ‖Complex.log q‖ ≤ ρ * (|Real.log B| + Real.pi) :=
          mul_le_mul h1.le hlq (norm_nonneg _) hρ0.le
      _ ≤ X.radius / 4 := hρℓ
      _ < X.radius / 2 := by linarith
  have hDM : ∀ z : ℂ × ℂ, ‖z.1‖ < ρ → ‖z.2‖ < X.radius / 2 →
      ‖liftPhi X.denominator (N + P) P (X.prefactors word upper n) (X.infinite word upper n) q w z -
        liftPsi N P (X.boundedPrefactors word upper n) (X.boundedFormal word upper n) q w z‖ ≤
        MD := by
    intro z h1 h2
    have hdom : (q, w, z) ∈ phiDomain X upper B :=
      ⟨hq, hqB, hw, h1.le.trans hρ1, h2.le.trans (by linarith), hU z h1 h2⟩
    have hΦ : ‖liftPhi X.denominator (N + P) P (X.prefactors word upper n)
        (X.infinite word upper n) q w z‖ ≤ max MΦ' 0 := hMΦ (q, w, z) hdom
    have hΨ := hψc q hq hqB w hw z (h1.le.trans hρ1) (h2.le.trans (by linarith))
    rw [hMD_def]
    exact (norm_sub_le _ _).trans (add_le_add hΦ hΨ)
  have hDan : AnalyticOnNhd ℂ (fun z : ℂ × ℂ =>
      liftPhi X.denominator (N + P) P (X.prefactors word upper n) (X.infinite word upper n) q w z -
        liftPsi N P (X.boundedPrefactors word upper n) (X.boundedFormal word upper n) q w z)
      (Metric.ball 0 r₁) := by
    intro z hz
    have hz' : ‖z‖ < r₁ := mem_ball_zero_iff.1 hz
    have h1 : ‖z.1‖ < ρ :=
      lt_of_le_of_lt (norm_fst_le z) (lt_of_lt_of_le hz' (by rw [hr₁_def]; exact min_le_left _ _))
    have h2 : ‖z.2‖ < X.radius / 2 :=
      lt_of_le_of_lt (norm_snd_le z) (lt_of_lt_of_le hz' (by rw [hr₁_def]; exact min_le_right _ _))
    exact (liftPhi_analyticAt X word upper n (N + P) P hq hw
      (Metric.ball_subset_ball (by linarith) (hU z h1 h2))).sub (liftPsi_analyticAt N P _ _ q w z)
  have hvan := norm_le_of_logCurve_bound hDan
    (fun z hz => hDM z
      (lt_of_le_of_lt (norm_fst_le z) (lt_of_lt_of_le (mem_ball_zero_iff.1 hz)
        (by rw [hr₁_def]; exact min_le_left _ _)))
      (lt_of_le_of_lt (norm_snd_le z) (lt_of_lt_of_le (mem_ball_zero_iff.1 hz)
        (by rw [hr₁_def]; exact min_le_right _ _))))
    one_ne_zero (neg_ne_zero.2 (Nat.cast_ne_zero.2 hd0)) hs₀0
    (fun s hs hss => (hcurve q hq hqB w hw s hs hss).1)
  -- the lifted point
  have hz1 : ‖Complex.exp (-Λ / X.denominator)‖ = σ := by
    rw [norm_cexp_neg_div, hσ_def]
  have hz2 : ‖Complex.exp (-Λ / X.denominator) * Λ‖ = σ * ‖Λ‖ := by
    rw [norm_mul, hz1]
  have hzn : ‖(Complex.exp (-Λ / X.denominator), Complex.exp (-Λ / X.denominator) * Λ)‖ ≤
      σ * (1 + ‖Λ‖) := by
    have h1 : ‖Complex.exp (-Λ / X.denominator)‖ ≤ σ * (1 + ‖Λ‖) := by
      rw [hz1]
      exact le_mul_of_one_le_right hσ0.le (by linarith [norm_nonneg Λ])
    have h2 : ‖Complex.exp (-Λ / X.denominator) * Λ‖ ≤ σ * (1 + ‖Λ‖) := by
      rw [hz2]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg Λ]) hσ0.le
    rw [Prod.norm_def]
    exact max_le h1 h2
  have hDz : ‖liftPhi X.denominator (N + P) P (X.prefactors word upper n) (X.infinite word upper n)
        q w (Complex.exp (-Λ / X.denominator), Complex.exp (-Λ / X.denominator) * Λ) -
      liftPsi N P (X.boundedPrefactors word upper n) (X.boundedFormal word upper n) q w
        (Complex.exp (-Λ / X.denominator), Complex.exp (-Λ / X.denominator) * Λ)‖ ≤
      MD * (σ * (1 + ‖Λ‖) / r₁) ^ (P + N) := by
    by_cases hin : (Complex.exp (-Λ / X.denominator), Complex.exp (-Λ / X.denominator) * Λ) ∈
        Metric.ball (0 : ℂ × ℂ) r₁
    · refine (hvan _ hin).trans ?_
      gcongr
    · have hge : r₁ ≤ ‖(Complex.exp (-Λ / X.denominator),
          Complex.exp (-Λ / X.denominator) * Λ)‖ :=
        not_lt.1 fun h => hin (mem_ball_zero_iff.2 h)
      have h1 : 1 ≤ (σ * (1 + ‖Λ‖) / r₁) ^ (P + N) :=
        one_le_pow₀ ((one_le_div hr₁0).2 (hge.trans hzn))
      calc _ ≤ MD := hDM _ (by rw [hz1]; exact hσρ) (by exact hζ2)
        _ ≤ MD * (σ * (1 + ‖Λ‖) / r₁) ^ (P + N) := le_mul_of_one_le_right hMD0 h1
  rw [liftPhi_lifted _ _ _ hd0 _ _ hPf, liftPsi_lifted X.denominator _ _ _ _ hPb, ← mul_sub,
    norm_mul, norm_pow, hz1] at hDz
  have hPB : ‖chargeLiftedProfileTerm X.denominator (N + P) (X.prefactors word upper n)
        (X.infinite word upper n) q Λ w -
      chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word upper n)
        (X.boundedFormal word upper n) q Λ w‖ ≤
      MD / r₁ ^ (P + N) * ((1 + ‖Λ‖) ^ P * (σ * (1 + ‖Λ‖)) ^ N) := by
    have h1 : MD * (σ * (1 + ‖Λ‖) / r₁) ^ (P + N) =
        σ ^ P * (MD / r₁ ^ (P + N) * ((1 + ‖Λ‖) ^ P * (σ * (1 + ‖Λ‖)) ^ N)) := by
      rw [div_pow, mul_pow, mul_pow, pow_add, pow_add]
      field_simp
    rw [h1] at hDz
    exact le_of_mul_le_mul_left hDz (pow_pos hσ0 P)
  have hA := hLF q hq hqB Λ hT1 hζ w hw R hR1 hR2 J hJ1 hJ2
  rw [show N + P - P₁ + P₁ = N + P by omega, ← hσ_def] at hA
  have hεE : σ * (1 + ‖Λ‖) ≤ 1 + X.radius / 2 := by
    rw [hz2] at hζ2
    have h1 : σ * (1 + ‖Λ‖) = σ + σ * ‖Λ‖ := by ring
    rw [h1]
    linarith
  have habs := absorb_le (x := 1 + ‖Λ‖) (by linarith [norm_nonneg Λ])
    (by positivity) hεE (N := N) hPP
  have hY : 0 ≤ (1 + ‖Λ‖) ^ P * (σ * (1 + ‖Λ‖)) ^ N := by positivity
  rw [← hσ_def]
  have htri := norm_add_le
    (chargeLiftedFringeTerm X.denominator (X.prefactors word upper n) (X.fringe word upper n)
        J R q Λ w -
      chargeLiftedProfileTerm X.denominator (N + P) (X.prefactors word upper n)
        (X.infinite word upper n) q Λ w)
    (chargeLiftedProfileTerm X.denominator (N + P) (X.prefactors word upper n)
        (X.infinite word upper n) q Λ w -
      chargeLiftedBoundedTerm X.denominator N (X.boundedPrefactors word upper n)
        (X.boundedFormal word upper n) q Λ w)
  rw [sub_add_sub_cancel] at htri
  have h6 : C₁ * (1 + ‖Λ‖) ^ P₁ * (σ * (1 + ‖Λ‖)) ^ (N + P - P₁) ≤
      C₁ * ((1 + X.radius / 2) ^ (P - P₁) * ((1 + ‖Λ‖) ^ P * (σ * (1 + ‖Λ‖)) ^ N)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left habs hC₁.le
  have h7 : (MD / r₁ ^ (P + N) + C₁ * (1 + X.radius / 2) ^ (P - P₁) + 1) * (1 + ‖Λ‖) ^ P *
      (σ * (1 + ‖Λ‖)) ^ N = MD / r₁ ^ (P + N) * ((1 + ‖Λ‖) ^ P * (σ * (1 + ‖Λ‖)) ^ N) +
      C₁ * ((1 + X.radius / 2) ^ (P - P₁) * ((1 + ‖Λ‖) ^ P * (σ * (1 + ‖Λ‖)) ^ N)) +
      (1 + ‖Λ‖) ^ P * (σ * (1 + ‖Λ‖)) ^ N := by ring
  rw [h7]
  linarith

end Hilbert16.AdditiveA
