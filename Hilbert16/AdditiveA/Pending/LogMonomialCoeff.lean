import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
/-! # Coefficient bounds for combinations of logarithmic monomials on an interval -/

noncomputable section

namespace Hilbert16.AdditiveA

open scoped BigOperators

/- Proof sketch. Put `f_{A,B} s := s^A (s log s)^B` (complex values, `s` real).
(1) Linear independence on `[s₁, s₂]`. If `∑_{(A,B) ∈ S} c_{A,B} f_{A,B} = 0` on `[s₁, s₂]`, the
holomorphic function `F z := ∑ c_{A,B} z^A (z log z)^B` on the right half-plane (`Complex.log`
analytic on `Complex.slitPlane`, `analyticAt_clog`; `zpow` analytic off `0`) vanishes on a segment with
accumulation points, hence on the connected right half-plane
(`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`), so on `(0, ∞)`. Group by
`γ = A + B`: `F s = ∑_γ s^γ P_γ(log s)` with `P_γ(L) = ∑_{A + B = γ} c_{A,B} L^B`; distinct `(A, B)` give
distinct `(γ, B)`, so the `c` are the coefficients of the polynomials `P_γ`. If some `P_γ ≠ 0`, take the
least such `γ₀` and the degree `e₀` of `P_{γ₀}`; then `F s / (s^{γ₀} (log s)^{e₀})` tends to the
leading coefficient as `s → 0⁺` (every other term is `o` of it: `s^{γ - γ₀} |log s|^e → 0` for
`γ > γ₀`, `|log s|^{e - e₀} → 0` for `e < e₀`; `isLittleO_log_rpow_nhds_zero` or
`tendsto_pow_mul_log...`), a contradiction. So all `c_{A,B} = 0`.
(2) Finite dimension. The linear map `c ↦ (s ↦ ∑ c_{A,B} f_{A,B} s)` from `S → ℂ` to the continuous
functions on `Set.Icc s₁ s₂` with the sup norm (`ContinuousMap`, compact domain) is injective by (1);
an injective linear map from a finite-dimensional normed space is antilipschitz
(`LinearMap.injective_iff_antilipschitz` / `LinearMap.exists_antilipschitzWith`), which gives
`‖c‖ ≤ C ‖image‖ ≤ C M`; take `C` positive (`max 1 _`). -/
/-- For a positive real `s`, the monomial `c * s ^ A * (s * log s) ^ B` equals
`c * exp ((A + B) * log s) * (log s) ^ B`. -/
private lemma logMonomial_eq_exp_mul (c : ℂ) {s : ℝ} (hs : 0 < s) (A : ℤ) (B : ℕ) :
    c * (s : ℂ) ^ A * ((s : ℂ) * (Real.log s : ℂ)) ^ B =
      c * Complex.exp (((A + B : ℤ) : ℂ) * (Real.log s : ℂ)) * (Real.log s : ℂ) ^ B := by
  have hexp : (s : ℂ) = Complex.exp (Real.log s : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hs]
  rw [hexp, mul_pow, ← Complex.exp_int_mul, ← Complex.exp_nat_mul]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- Splitting an exponential: `exp (γ t) = exp (g t) * exp ((γ - g) t)` for integers `γ`, `g`. -/
private lemma exp_intCast_mul_split (γ g : ℤ) (t : ℂ) :
    Complex.exp ((γ : ℂ) * t) =
      Complex.exp ((g : ℂ) * t) * Complex.exp (((γ - g : ℤ) : ℂ) * t) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For an integer `k < 0` and a natural number `B`, the real function `exp (k t) * t ^ B`
tends to `0` at `+∞`. -/
private lemma tendsto_exp_mul_pow_atTop (k : ℤ) (hk : k < 0) (B : ℕ) :
    Filter.Tendsto (fun t : ℝ => Real.exp ((k : ℝ) * t) * t ^ B) Filter.atTop (nhds 0) := by
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = -(k : ℝ) := ⟨_, rfl⟩
  have hkR : (k : ℝ) < 0 := by exact_mod_cast hk
  have hb : 0 < b := by rw [hb_def]; linarith
  have hb0 : b ≠ 0 := hb.ne'
  have h1 : Filter.Tendsto (fun t : ℝ => (b * t) ^ B * Real.exp (-(b * t))) Filter.atTop
      (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero B).comp (Filter.tendsto_id.const_mul_atTop hb)
  have h2 := Filter.Tendsto.const_mul ((b ^ B)⁻¹) h1
  rw [mul_zero] at h2
  refine Filter.Tendsto.congr (fun t => ?_) h2
  have hexp : Real.exp (-(b * t)) = Real.exp ((k : ℝ) * t) := by
    congr 1
    rw [hb_def]
    ring
  show (b ^ B)⁻¹ * ((b * t) ^ B * Real.exp (-(b * t))) = Real.exp ((k : ℝ) * t) * t ^ B
  rw [hexp, mul_pow]
  field_simp

/-- For an integer `k < 0` and a natural number `B`, the complex function
`t ↦ c * exp (k t) * t ^ B` tends to `0` at `+∞`. -/
private lemma tendsto_term_zero (k : ℤ) (hk : k < 0) (B : ℕ) (c : ℂ) :
    Filter.Tendsto (fun t : ℝ => c * Complex.exp ((k : ℂ) * (t : ℂ)) * (t : ℂ) ^ B)
      Filter.atTop (nhds 0) := by
  have hform : ∀ t : ℝ, c * Complex.exp ((k : ℂ) * (t : ℂ)) * (t : ℂ) ^ B
      = c * ((Real.exp ((k : ℝ) * t) * t ^ B : ℝ) : ℂ) := by
    intro t
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow]
    push_cast
    ring
  have h := Filter.Tendsto.const_mul c
    ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_exp_mul_pow_atTop k hk B))
  rw [Complex.ofReal_zero, mul_zero] at h
  exact Filter.Tendsto.congr (fun t => (hform t).symm) h

/-- For `k ≠ 0`, the complex function `t ↦ c * t ^ e * (t ^ (e + k))⁻¹` tends to `0` at `+∞`. -/
private lemma tendsto_pow_div_atTop (c : ℂ) (e k : ℕ) (hk : k ≠ 0) :
    Filter.Tendsto (fun t : ℝ => c * (t : ℂ) ^ e * ((t : ℂ) ^ (e + k))⁻¹)
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ => (t ^ k)⁻¹) Filter.atTop (nhds 0) :=
    (Filter.tendsto_pow_atTop hk).inv_tendsto_atTop
  have h2 := Filter.Tendsto.const_mul c ((Complex.continuous_ofReal.tendsto 0).comp h1)
  rw [Complex.ofReal_zero, mul_zero] at h2
  refine Filter.Tendsto.congr' ?_ h2
  filter_upwards [Filter.eventually_gt_atTop 0] with t ht
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Function.comp_apply]
  rw [pow_add]
  push_cast
  field_simp

/-- Dominant term. If the finite sum `∑ i ∈ T, c i * t ^ e i` tends to `0` at `+∞` and the
exponents `e i` are distinct on `T`, then every coefficient `c i` with `i ∈ T` vanishes. -/
private lemma coeff_eq_zero_of_tendsto_zero {ι : Type*} (T : Finset ι) (c : ι → ℂ) (e : ι → ℕ)
    (hinj : ∀ i ∈ T, ∀ j ∈ T, e i = e j → i = j)
    (hN : Filter.Tendsto (fun t : ℝ => ∑ i ∈ T, c i * (t : ℂ) ^ e i) Filter.atTop (nhds 0)) :
    ∀ i ∈ T, c i = 0 := by
  classical
  by_contra hcon
  have hex : ∃ i ∈ T, c i ≠ 0 := by
    by_contra h
    exact hcon fun i hi => by_contra fun hci => h ⟨i, hi, hci⟩
  obtain ⟨i₀, hi₀T, hi₀⟩ := hex
  have hQne : (T.filter (fun i => c i ≠ 0)).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨hi₀T, hi₀⟩⟩
  obtain ⟨j, hjQ, hjmax⟩ := Finset.exists_max_image _ e hQne
  obtain ⟨hjT, hcj⟩ := Finset.mem_filter.mp hjQ
  -- Each term `c i t^(e i) (t^(e j))⁻¹` tends to `c j` if `i = j` and to `0` otherwise.
  have hterm : ∀ i ∈ T, Filter.Tendsto (fun t : ℝ => c i * (t : ℂ) ^ e i * ((t : ℂ) ^ e j)⁻¹)
      Filter.atTop (nhds (if i = j then c j else 0)) := by
    intro i hi
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_gt_atTop 0] with t ht
      have ht' : (t : ℂ) ^ e j ≠ 0 := pow_ne_zero _ (by exact_mod_cast ht.ne')
      exact (mul_inv_cancel_right₀ ht' _).symm
    · simp only [hij, ↓reduceIte]
      by_cases hci : c i = 0
      · simp only [hci, zero_mul]
        exact tendsto_const_nhds
      · have hle : e i ≤ e j := hjmax i (Finset.mem_filter.mpr ⟨hi, hci⟩)
        have hne : e i ≠ e j := fun h => hij (hinj i hi j hjT h)
        obtain ⟨k, hk⟩ : ∃ k, e j = e i + k := ⟨e j - e i, by omega⟩
        have hk0 : k ≠ 0 := by omega
        rw [hk]
        exact tendsto_pow_div_atTop (c i) (e i) k hk0
  have hsumlim : Filter.Tendsto (fun t : ℝ => ∑ i ∈ T, c i * (t : ℂ) ^ e i * ((t : ℂ) ^ e j)⁻¹)
      Filter.atTop (nhds (c j)) := by
    have h := tendsto_finsetSum T hterm
    have hval : ∑ i ∈ T, (if i = j then c j else 0) = c j := by simp [hjT]
    rwa [hval] at h
  -- The same sum equals `N(t) * (t ^ (e j))⁻¹` with `N(t) = ∑ c i t^(e i)`, which tends to `0`.
  have hdiv : Filter.Tendsto (fun t : ℝ => ∑ i ∈ T, c i * (t : ℂ) ^ e i * ((t : ℂ) ^ e j)⁻¹)
      Filter.atTop (nhds 0) := by
    have hfun : (fun t : ℝ => ∑ i ∈ T, c i * (t : ℂ) ^ e i * ((t : ℂ) ^ e j)⁻¹) =
        fun t : ℝ => (∑ i ∈ T, c i * (t : ℂ) ^ e i) * ((t : ℂ) ^ e j)⁻¹ := by
      funext t
      rw [Finset.sum_mul]
    rw [hfun]
    by_cases hd0 : e j = 0
    · simp only [hd0, pow_zero, inv_one, mul_one]
      exact hN
    · have hinv : Filter.Tendsto (fun t : ℝ => ((t : ℂ) ^ e j)⁻¹) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun t : ℝ => (t ^ e j)⁻¹) Filter.atTop (nhds 0) :=
          (Filter.tendsto_pow_atTop hd0).inv_tendsto_atTop
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
        rw [Complex.ofReal_zero] at h2
        refine Filter.Tendsto.congr (fun t => ?_) h2
        simp [Function.comp_apply]
      simpa using hN.mul hinv
  have hc0 : c j = 0 := tendsto_nhds_unique hsumlim hdiv
  exact hcj hc0

/-- Finitely many terms `c i * exp (γ i * t) * t ^ e i` with pairwise distinct `(γ i, e i)`
sum to a nonzero function of `t ∈ ℝ` unless all `c i` vanish. -/
private lemma coeff_eq_zero_of_exp_poly {ι : Type*} [Fintype ι] (γ : ι → ℤ) (e : ι → ℕ)
    (hinj : ∀ i j, γ i = γ j → e i = e j → i = j) (c : ι → ℂ)
    (h : ∀ t : ℝ, ∑ i, c i * Complex.exp ((γ i : ℂ) * (t : ℂ)) * (t : ℂ) ^ e i = 0) :
    ∀ i, c i = 0 := by
  classical
  by_contra hcon
  obtain ⟨i₀, hi₀⟩ := not_forall.mp hcon
  -- `j` is a nonzero coefficient with the largest `γ`.
  have hQne : (Finset.univ.filter (fun i => c i ≠ 0)).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  obtain ⟨j, hjQ, hjmax⟩ := Finset.exists_max_image _ γ hQne
  have hcj : c j ≠ 0 := (Finset.mem_filter.mp hjQ).2
  obtain ⟨g, hg⟩ : ∃ g : ℤ, g = γ j := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ι, T = Finset.univ.filter (fun i => γ i = g) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Finset ι, R = Finset.univ.filter (fun i => ¬ γ i = g) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ι → ℝ → ℂ, F = fun (i : ι) (t : ℝ) =>
      c i * Complex.exp (((γ i - g : ℤ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ e i := ⟨_, rfl⟩
  have hγT : ∀ i ∈ T, γ i = g := fun i hi => by
    rw [hT, Finset.mem_filter] at hi
    exact hi.2
  have hγR : ∀ i ∈ R, ¬ γ i = g := fun i hi => by
    rw [hR, Finset.mem_filter] at hi
    exact hi.2
  have hjT : j ∈ T := by
    rw [hT, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hg.symm⟩
  have hinjT : ∀ i ∈ T, ∀ i' ∈ T, e i = e i' → i = i' := fun i hi i' hi' he =>
    hinj i i' ((hγT i hi).trans (hγT i' hi').symm) he
  -- The identity divided by `exp (g t)`: the terms with `γ i = g` plus the terms with `γ i ≠ g`.
  have hkey : ∀ t : ℝ, ∑ i ∈ T, F i t + ∑ i ∈ R, F i t = 0 := by
    intro t
    have hsum : Complex.exp ((g : ℂ) * (t : ℂ)) * ∑ i, F i t
        = ∑ i, c i * Complex.exp ((γ i : ℂ) * (t : ℂ)) * (t : ℂ) ^ e i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hF]
      rw [exp_intCast_mul_split (γ i) g (t : ℂ)]
      ring
    rw [h t] at hsum
    have hF0 : ∑ i, F i t = 0 := (mul_eq_zero.mp hsum).resolve_left (Complex.exp_ne_zero _)
    have hsplit : ∑ i ∈ T, F i t + ∑ i ∈ R, F i t = ∑ i, F i t := by
      rw [hT, hR]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    rw [hF0] at hsplit
    exact hsplit
  have hTP : ∀ t : ℝ, ∑ i ∈ T, F i t = ∑ i ∈ T, c i * (t : ℂ) ^ e i := by
    intro t
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [hF, hγT i hi]
  -- The tail over `R` tends to `0`, because each of its exponents `γ i - g` is negative.
  have hRlim : Filter.Tendsto (fun t : ℝ => ∑ i ∈ R, F i t) Filter.atTop (nhds 0) := by
    have hterm : ∀ i ∈ R, Filter.Tendsto (fun t : ℝ => F i t) Filter.atTop (nhds 0) := by
      intro i hi
      by_cases hci : c i = 0
      · refine Filter.Tendsto.congr (fun t => ?_) tendsto_const_nhds
        simp [hF, hci]
      · have hi_mem : i ∈ Finset.univ.filter (fun i => c i ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
        have hle : γ i ≤ γ j := hjmax i hi_mem
        have hne : ¬ γ i = g := hγR i hi
        have hlt : γ i - g < 0 := by omega
        refine Filter.Tendsto.congr (fun t => ?_)
          (tendsto_term_zero (γ i - g) hlt (e i) (c i))
        simp only [hF]
    have h' := tendsto_finsetSum R hterm
    rwa [Finset.sum_const_zero] at h'
  have hN : Filter.Tendsto (fun t : ℝ => ∑ i ∈ T, c i * (t : ℂ) ^ e i) Filter.atTop (nhds 0) := by
    have hneg := hRlim.neg
    rw [neg_zero] at hneg
    refine Filter.Tendsto.congr (fun t => ?_) hneg
    have hk := hkey t
    rw [hTP t] at hk
    show -(∑ i ∈ R, F i t) = ∑ i ∈ T, c i * (t : ℂ) ^ e i
    linear_combination -hk
  exact hcj (coeff_eq_zero_of_tendsto_zero T c e hinjT hN j hjT)

/-- Finitely many logarithmic monomials `s ↦ s^A (s log s)^B` with distinct exponents are linearly
independent on every interval `[s₁, s₂]` of `(0, ∞)`, so the coefficients of a combination are bounded
by a fixed multiple of its supremum on the interval. Source: `06-additive.tex:1385–1400` (the bounded
formal coefficients of a charge are bounded by the values of the charge at real `Q`). -/
theorem exists_coeff_bound_of_logMonomials (S : Finset (ℤ × ℕ)) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs : s₁ < s₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : ℤ × ℕ → ℂ) (M : ℝ),
      (∀ s : ℝ, s₁ ≤ s → s ≤ s₂ →
        ‖∑ AB ∈ S, c AB * (s : ℂ) ^ AB.1 * ((s : ℂ) * (Real.log s : ℂ)) ^ AB.2‖ ≤ M) →
      ∀ AB ∈ S, ‖c AB‖ ≤ C * M := by
  classical
  have hpos : ∀ s ∈ Set.Icc s₁ s₂, 0 < s := fun s hs' => lt_of_lt_of_le hs₁ hs'.1
  -- The summand is continuous on the interval, for every choice of coefficients.
  have hcontOn : ∀ c : ↥S → ℂ, ContinuousOn (fun s : ℝ => ∑ i : ↥S,
      c i * (s : ℂ) ^ (i : ℤ × ℕ).1 * ((s : ℂ) * (Real.log s : ℂ)) ^ (i : ℤ × ℕ).2)
      (Set.Icc s₁ s₂) := by
    intro c
    refine continuousOn_finsetSum _ fun i _ => ?_
    have hid : ContinuousOn (fun s : ℝ => (s : ℂ)) (Set.Icc s₁ s₂) :=
      Complex.continuous_ofReal.continuousOn
    have hlog : ContinuousOn (fun s : ℝ => (Real.log s : ℂ)) (Set.Icc s₁ s₂) :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun s hs' => (hpos s hs').ne')
    have hz : ContinuousOn (fun s : ℝ => (s : ℂ) ^ (i : ℤ × ℕ).1) (Set.Icc s₁ s₂) :=
      hid.zpow₀ _ fun s hs' => Or.inl (by exact_mod_cast (hpos s hs').ne')
    exact (continuousOn_const.mul hz).mul ((hid.mul hlog).pow _)
  -- The linear map from coefficients on `S` to continuous functions on the interval.
  let L : (↥S → ℂ) →ₗ[ℂ] ContinuousMap (Set.Icc s₁ s₂) ℂ :=
    { toFun := fun c => ⟨(Set.Icc s₁ s₂).domRestrict (fun s : ℝ => ∑ i : ↥S,
          c i * (s : ℂ) ^ (i : ℤ × ℕ).1 * ((s : ℂ) * (Real.log s : ℂ)) ^ (i : ℤ × ℕ).2),
        (hcontOn c).domRestrict⟩
      map_add' := fun c d => by
        ext s
        simp [Set.domRestrict_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext s
        simp [Set.domRestrict_apply, Finset.mul_sum, mul_assoc] }
  -- Injectivity: a combination vanishing on the interval has all coefficients zero.
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hzero : ∀ s ∈ Set.Icc s₁ s₂, ∑ i : ↥S,
        c i * (s : ℂ) ^ (i : ℤ × ℕ).1 * ((s : ℂ) * (Real.log s : ℂ)) ^ (i : ℤ × ℕ).2 = 0 := by
      intro s hs'
      have h := congrArg (fun F : ContinuousMap (Set.Icc s₁ s₂) ℂ => F ⟨s, hs'⟩) hc
      exact h
    -- At `x = log s`, each summand is `c * exp (γ x) * x ^ e` with `γ = A + B` and `e = B`.
    have hconv : ∀ x : ℝ, Real.log s₁ < x → x < Real.log s₂ →
        ∑ i : ↥S, c i * Complex.exp ((((i : ℤ × ℕ).1 + ((i : ℤ × ℕ).2 : ℤ) : ℤ) : ℂ) * (x : ℂ)) *
          (x : ℂ) ^ (i : ℤ × ℕ).2 = 0 := by
      intro x hx1 hx2
      have hl : s₁ ≤ Real.exp x := by
        have := Real.exp_le_exp.mpr hx1.le
        rwa [Real.exp_log hs₁] at this
      have hu : Real.exp x ≤ s₂ := by
        have := Real.exp_le_exp.mpr hx2.le
        rwa [Real.exp_log (hs₁.trans hs)] at this
      have hsx := hzero (Real.exp x) ⟨hl, hu⟩
      have hsum_eq : ∑ i : ↥S, c i * ((Real.exp x : ℝ) : ℂ) ^ (i : ℤ × ℕ).1 *
          (((Real.exp x : ℝ) : ℂ) * (Real.log (Real.exp x) : ℂ)) ^ (i : ℤ × ℕ).2 =
          ∑ i : ↥S, c i * Complex.exp ((((i : ℤ × ℕ).1 + ((i : ℤ × ℕ).2 : ℤ) : ℤ) : ℂ) *
            (x : ℂ)) * (x : ℂ) ^ (i : ℤ × ℕ).2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have := logMonomial_eq_exp_mul (c i) (Real.exp_pos x) (i : ℤ × ℕ).1 (i : ℤ × ℕ).2
        rw [Real.log_exp] at this
        rw [Real.log_exp]
        exact this
      rw [hsum_eq] at hsx
      exact hsx
    -- The exponential-polynomial sum is entire, so the identity theorem extends the vanishing
    -- from the interval to the real line.
    obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun w => ∑ i : ↥S,
        c i * Complex.exp ((((i : ℤ × ℕ).1 + ((i : ℤ × ℕ).2 : ℤ) : ℤ) : ℂ) * w) *
          w ^ (i : ℤ × ℕ).2 := ⟨_, rfl⟩
    have hEdiff : Differentiable ℂ E := by
      rw [hE]
      fun_prop
    have hanal : AnalyticOnNhd ℂ E Set.univ := fun z _ => hEdiff.analyticAt z
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (Real.log s₁ + Real.log s₂) / 2 := ⟨_, rfl⟩
    have hlog_lt : Real.log s₁ < Real.log s₂ := Real.log_lt_log hs₁ hs
    have hm1 : Real.log s₁ < m := by
      rw [hm]
      linarith
    have hm2 : m < Real.log s₂ := by
      rw [hm]
      linarith
    have hfreq : ∃ᶠ z in nhdsWithin (m : ℂ) ({(m : ℂ)} : Set ℂ)ᶜ, E z = 0 := by
      have h1 : ∀ᶠ x : ℝ in nhds m, E (x : ℂ) = 0 := by
        filter_upwards [Ioo_mem_nhds hm1 hm2] with x hx
        rw [hE]
        exact hconv x hx.1 hx.2
      have h1' : ∀ᶠ x : ℝ in nhdsWithin m ({m} : Set ℝ)ᶜ, E (x : ℂ) = 0 :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds h1
      have h2 : ∃ᶠ x : ℝ in nhdsWithin m ({m} : Set ℝ)ᶜ, E (x : ℂ) = 0 := h1'.frequently
      have h3 : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhdsWithin m ({m} : Set ℝ)ᶜ)
          (nhdsWithin (m : ℂ) ({(m : ℂ)} : Set ℂ)ᶜ) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact (Complex.continuous_ofReal.tendsto m).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          simpa using hx
      exact h3.frequently h2
    have hzeroE := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero hanal
      isPreconnected_univ (Set.mem_univ (m : ℂ)) hfreq
    have hEzero : ∀ t : ℝ, ∑ i : ↥S, c i *
        Complex.exp ((((i : ℤ × ℕ).1 + ((i : ℤ × ℕ).2 : ℤ) : ℤ) : ℂ) * (t : ℂ)) *
          (t : ℂ) ^ (i : ℤ × ℕ).2 = 0 := by
      intro t
      have h := hzeroE (Set.mem_univ (t : ℂ))
      rw [hE] at h
      exact h
    have hinj : ∀ i j : ↥S, (i : ℤ × ℕ).1 + ((i : ℤ × ℕ).2 : ℤ) =
        (j : ℤ × ℕ).1 + ((j : ℤ × ℕ).2 : ℤ) → (i : ℤ × ℕ).2 = (j : ℤ × ℕ).2 → i = j := by
      intro i j h1 h2
      exact Subtype.ext (Prod.ext (by omega) h2)
    have hc0 := coeff_eq_zero_of_exp_poly
      (fun i : ↥S => (i : ℤ × ℕ).1 + ((i : ℤ × ℕ).2 : ℤ)) (fun i : ↥S => (i : ℤ × ℕ).2) hinj c
      hEzero
    funext i
    exact hc0 i
  -- Antilipschitz bound from finite dimensionality.
  obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith L hker
  refine ⟨(K : ℝ), by exact_mod_cast hK0, fun c' M hM AB hAB => ?_⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM s₁ le_rfl hs.le)
  have hLM : ‖L (fun i : ↥S => c' (i : ℤ × ℕ))‖ ≤ M := by
    refine (ContinuousMap.norm_le _ hM0).2 ?_
    rintro ⟨s, hs'⟩
    have hsum := hM s hs'.1 hs'.2
    have hsub : ∑ i : ↥S, c' (i : ℤ × ℕ) * (s : ℂ) ^ (i : ℤ × ℕ).1 *
        ((s : ℂ) * (Real.log s : ℂ)) ^ (i : ℤ × ℕ).2 =
        ∑ AB ∈ S, c' AB * (s : ℂ) ^ AB.1 * ((s : ℂ) * (Real.log s : ℂ)) ^ AB.2 :=
      Finset.sum_coe_sort S (fun AB => c' AB * (s : ℂ) ^ AB.1 * ((s : ℂ) * (Real.log s : ℂ)) ^ AB.2)
    show ‖∑ i : ↥S, c' (i : ℤ × ℕ) * (s : ℂ) ^ (i : ℤ × ℕ).1 *
        ((s : ℂ) * (Real.log s : ℂ)) ^ (i : ℤ × ℕ).2‖ ≤ M
    rw [hsub]
    exact hsum
  have hv := hK.le_mul_norm (map_zero L) (fun i : ↥S => c' (i : ℤ × ℕ))
  have hnorm : ‖c' AB‖ ≤ ‖(fun i : ↥S => c' (i : ℤ × ℕ))‖ :=
    norm_le_pi_norm (fun i : ↥S => c' (i : ℤ × ℕ)) ⟨AB, hAB⟩
  calc ‖c' AB‖ ≤ ‖(fun i : ↥S => c' (i : ℤ × ℕ))‖ := hnorm
    _ ≤ (K : ℝ) * ‖L (fun i : ↥S => c' (i : ℤ × ℕ))‖ := hv
    _ ≤ (K : ℝ) * M := mul_le_mul_of_nonneg_left hLM (NNReal.coe_nonneg K)

end Hilbert16.AdditiveA
