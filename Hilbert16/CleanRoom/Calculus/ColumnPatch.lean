import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Pending.BackgroundImaginarySlope
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.WindowStep
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # A correction near one real column

A smooth vector on an open set is cut off near a vertical segment. The cut vector is smooth on the plane, agrees with the
given one near the inner part of the segment, and its two vertical jets are bounded by an absolute constant when the
given jets are small against the widths of the two margins.
Source: `02-flags.tex:352–364,581–634`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

private theorem column_re (u w : ℝ) : ((u : ℂ) + Complex.I * (w : ℂ)).re = u := by simp

private theorem column_im (u w : ℝ) : ((u : ℂ) + Complex.I * (w : ℂ)).im = w := by simp

private theorem column_contDiff (u : ℝ) : ContDiff ℝ ∞ fun w : ℝ => (u : ℂ) + Complex.I * (w : ℂ) :=
  contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- The cut of a smooth vector near one vertical segment. Source: `02-flags.tex:352–364,581–634`. -/
theorem exists_columnPatch : ∃ c : ℝ, 1 ≤ c ∧ ∀ {m : ℕ} (G : ℂ → ComplexSpace m) {Ω : Set ℂ}, IsOpen Ω →
    ContDiffOn ℝ ∞ G Ω → ∀ {u₀ p p₂ q₂ q : ℝ}, p < p₂ → p₂ < q₂ → q₂ < q → p₂ - p ≤ 1 → q - q₂ ≤ 1 →
    (∀ t ∈ Icc p q, (u₀ : ℂ) + Complex.I * (t : ℂ) ∈ Ω) →
    (∀ᶠ u : ℝ in 𝓝 u₀, ∀ t ∈ Icc p p₂, ∀ i, ∀ r ≤ 2,
      ‖iteratedDeriv r (fun w : ℝ => G ((u : ℂ) + Complex.I * (w : ℂ)) i) t‖ ≤ (p₂ - p) ^ 2) →
    (∀ᶠ u : ℝ in 𝓝 u₀, ∀ t ∈ Icc p₂ q₂, ∀ i, ∀ r ≤ 2,
      ‖iteratedDeriv r (fun w : ℝ => G ((u : ℂ) + Complex.I * (w : ℂ)) i) t‖ ≤ 1) →
    (∀ᶠ u : ℝ in 𝓝 u₀, ∀ t ∈ Icc q₂ q, ∀ i, ∀ r ≤ 2,
      ‖iteratedDeriv r (fun w : ℝ => G ((u : ℂ) + Complex.I * (w : ℂ)) i) t‖ ≤ (q - q₂) ^ 2) →
    (∀ᶠ u : ℝ in 𝓝 u₀, (0 : ℝ) ∈ Icc p q → G u = 0 ∧ fderiv ℝ G u = 0) →
    ∃ E : ℂ → ComplexSpace m, ContDiff ℝ ∞ E ∧ HasCompactSupport E ∧
      (∀ (u t : ℝ) i, ∀ r ≤ 2, ‖iteratedDeriv r (fun w : ℝ => E ((u : ℂ) + Complex.I * (w : ℂ)) i) t‖ ≤ c) ∧
      (∀ u : ℝ, E u = 0 ∧ fderiv ℝ E u = 0) ∧
      (∀ z, E z = 0 ∨ z ∈ Ω ∧ z.im ∈ Icc p q ∧ ∀ i, ‖E z i‖ ≤ ‖G z i‖) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, |z.re - u₀| < r → p₂ < z.im → z.im < q₂ → z ∈ Ω ∧ E =ᶠ[𝓝 z] G := by
  classical
  obtain ⟨c, c1, jets⟩ := windowStep_jets 2
  refine ⟨4 * c, by linarith, fun {m} G {Ω} opened smooth {u₀ p p₂ q₂ q} low middle high thin₁ thin₂ rect left inner right flat => ?_⟩
  have columns : ∀ᶠ u : ℝ in 𝓝 u₀, ∀ t ∈ Icc p q, (u : ℂ) + Complex.I * (t : ℂ) ∈ Ω := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have continuous : Continuous fun z : ℝ × ℝ => (z.1 : ℂ) + Complex.I * (z.2 : ℂ) := by fun_prop
    exact continuous.continuousAt.eventually (opened.mem_nhds (rect t ht))
  obtain ⟨ε, ε0, near⟩ := Metric.eventually_nhds_iff.mp (columns.and (left.and (inner.and (right.and flat))))
  let r := ε / 2
  have r0 : 0 < r := half_pos ε0
  have close {u : ℝ} (hu : u ∈ Icc (u₀ - r) (u₀ + r)) : dist u u₀ < ε := by
    rw [Real.dist_eq, abs_lt]
    dsimp only [r] at hu
    constructor <;> linarith [hu.1, hu.2]
  let α : ℝ → ℝ := windowStep (u₀ - r) (u₀ - r / 2) (u₀ + r / 2) (u₀ + r)
  let κ : ℝ → ℝ := windowStep p p₂ q₂ q
  have αmem (u : ℝ) : 0 ≤ α u ∧ α u ≤ 1 := windowStep_mem u
  have κmem (t : ℝ) : 0 ≤ κ t ∧ κ t ≤ 1 := windowStep_mem t
  have αzero {u : ℝ} (h : u ∉ Icc (u₀ - r) (u₀ + r)) : α u = 0 :=
    windowStep_zero (by linarith) (by linarith) fun h' => h (Ioo_subset_Icc_self h')
  have κzero {t : ℝ} (h : t ∉ Icc p q) : κ t = 0 :=
    windowStep_zero low high fun h' => h (Ioo_subset_Icc_self h')
  let φ : ℂ → ℝ := fun z => α z.re * κ z.im
  have φsmooth : ContDiff ℝ ∞ φ :=
    (windowStep_contDiff.comp Complex.reCLM.contDiff).mul (windowStep_contDiff.comp Complex.imCLM.contDiff)
  let K : Set ℂ := Icc (u₀ - r) (u₀ + r) ×ℂ Icc p q
  have compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have φzero {z : ℂ} (h : z ∉ K) : φ z = 0 := by
    by_cases h' : z.re ∈ Icc (u₀ - r) (u₀ + r)
    · have : z.im ∉ Icc p q := fun h'' => h (Complex.mem_reProdIm.mpr ⟨h', h''⟩)
      simp only [φ, κzero this, mul_zero]
    · simp only [φ, αzero h', zero_mul]
  have inside : K ⊆ Ω := fun z hz => by
    obtain ⟨h₁, h₂⟩ := Complex.mem_reProdIm.mp hz
    have h := (near (close h₁)).1 z.im h₂
    rwa [show (z.re : ℂ) + Complex.I * (z.im : ℂ) = z by apply Complex.ext <;> simp] at h
  let E : ℂ → ComplexSpace m := fun z => if z ∈ Ω then φ z • G z else 0
  have on {z : ℂ} (hz : z ∈ Ω) : E z = φ z • G z := if_pos hz
  have off {z : ℂ} (hz : z ∉ K) : E z = 0 := by
    by_cases h : z ∈ Ω
    · rw [on h, φzero hz, zero_smul]
    · exact if_neg h
  have germOn {z : ℂ} (hz : z ∈ Ω) : E =ᶠ[𝓝 z] fun x => φ x • G x :=
    (opened.eventually_mem hz).mono fun x hx => on hx
  have germOff {z : ℂ} (hz : z ∉ K) : E =ᶠ[𝓝 z] fun _ => 0 :=
    (compact.isClosed.isOpen_compl.eventually_mem hz).mono fun x hx => off hx
  have Esmooth : ContDiff ℝ ∞ E := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hz : z ∈ Ω
    · exact (φsmooth.contDiffAt.smul (smooth.contDiffAt (opened.mem_nhds hz))).congr_of_eventuallyEq (germOn hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (germOff fun h => hz (inside h))
  refine ⟨E, Esmooth, HasCompactSupport.intro compact fun z hz => off hz, ?_, ?_, ?_, r / 2, half_pos r0, ?_⟩
  · intro u t i s hs
    have c0 : (0 : ℝ) ≤ 4 * c := by linarith
    have vanish (germ : (fun w : ℝ => E ((u : ℂ) + Complex.I * (w : ℂ)) i) =ᶠ[𝓝 t] fun _ => 0) :
        ‖iteratedDeriv s (fun w : ℝ => E ((u : ℂ) + Complex.I * (w : ℂ)) i) t‖ ≤ 4 * c := by
      rw [germ.iteratedDeriv_eq s, iteratedDeriv_const]
      split_ifs <;> simpa using c0
    by_cases hu : u ∈ Icc (u₀ - r) (u₀ + r)
    swap
    · refine vanish (Eventually.of_forall fun w => ?_)
      change E _ i = 0
      rw [off fun h => hu (by simpa only [column_re] using (Complex.mem_reProdIm.mp h).1)]
      rfl
    by_cases ht : t ∈ Icc p q
    swap
    · refine vanish ?_
      filter_upwards [isClosed_Icc.isOpen_compl.eventually_mem ht] with w hw
      change E _ i = 0
      rw [off fun h => hw (by simpa only [column_im] using (Complex.mem_reProdIm.mp h).2)]
      rfl
    obtain ⟨column, left, inner, right, _⟩ := near (close hu)
    have here : (u : ℂ) + Complex.I * (t : ℂ) ∈ Ω := column t ht
    let g : ℝ → ℂ := fun w => G ((u : ℂ) + Complex.I * (w : ℂ)) i
    have line : ContinuousAt (fun w : ℝ => (u : ℂ) + Complex.I * (w : ℂ)) t := (column_contDiff u).continuous.continuousAt
    have germ : (fun w : ℝ => E ((u : ℂ) + Complex.I * (w : ℂ)) i) =ᶠ[𝓝 t]
        fun w : ℝ => (α u : ℂ) * (((fun w : ℝ => ((κ w : ℝ) : ℂ)) * g) w) := by
      filter_upwards [line.eventually (opened.eventually_mem here)] with w hw
      change E _ i = _
      rw [on hw]
      simp only [Pi.smul_apply, Complex.real_smul, φ, column_re, column_im, Pi.mul_apply, g]
      push_cast
      ring
    have gsmooth (n : ℕ) : ContDiffAt ℝ n g t := by
      have h := ((contDiff_apply ℝ ℂ i).contDiffAt.comp _ (smooth.contDiffAt (opened.mem_nhds here))).comp t
        (column_contDiff u).contDiffAt
      exact h.of_le (by exact_mod_cast le_top)
    have κsmooth (n : ℕ) : ContDiffAt ℝ n (fun w : ℝ => ((κ w : ℝ) : ℂ)) t :=
      ((Complex.ofRealCLM.contDiff.comp windowStep_contDiff).of_le (by exact_mod_cast le_top)).contDiffAt
    obtain ⟨A, A1, leftA, rightA, small⟩ : ∃ A : ℝ, 1 ≤ A ∧ (t ≤ p₂ → (p₂ - p)⁻¹ ≤ A) ∧ (q₂ ≤ t → (q - q₂)⁻¹ ≤ A) ∧
        ∀ a ≤ 2, A ^ 2 * ‖iteratedDeriv a g t‖ ≤ 1 := by
      have pay {d x : ℝ} (hd : 0 < d) (h : x ≤ d ^ 2) : (d⁻¹) ^ 2 * x ≤ 1 := by
        calc (d⁻¹) ^ 2 * x ≤ (d⁻¹) ^ 2 * d ^ 2 := mul_le_mul_of_nonneg_left h (by positivity)
          _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hd.ne', one_pow]
      by_cases h₁ : t ≤ p₂
      · exact ⟨(p₂ - p)⁻¹, (one_le_inv₀ (sub_pos.mpr low)).mpr thin₁, fun _ => le_rfl,
          fun h => absurd (middle.trans_le (h.trans h₁)) (lt_irrefl _),
          fun a ha => pay (sub_pos.mpr low) (left t ⟨ht.1, h₁⟩ i a ha)⟩
      · by_cases h₂ : q₂ ≤ t
        · exact ⟨(q - q₂)⁻¹, (one_le_inv₀ (sub_pos.mpr high)).mpr thin₂, fun h => absurd h h₁, fun _ => le_rfl,
            fun a ha => pay (sub_pos.mpr high) (right t ⟨h₂, ht.2⟩ i a ha)⟩
        · exact ⟨1, le_rfl, fun h => absurd h h₁, fun h => absurd h h₂, fun a ha => by
            simpa using inner t ⟨(not_le.mp h₁).le, (not_le.mp h₂).le⟩ i a ha⟩
    have step (a : ℕ) (ha : a ≤ 2) : ‖iteratedDeriv a (fun w : ℝ => ((κ w : ℝ) : ℂ)) t‖ ≤ c * A ^ 2 := by
      have h := jets low middle high t A A1 leftA rightA a ha
      have real : iteratedDeriv a (fun w : ℝ => ((κ w : ℝ) : ℂ)) t = ((iteratedDeriv a κ t : ℝ) : ℂ) := by
        have := congrFun (Hilbert16.ImplicitRoots.realJet_ofReal a κ) t
        rwa [realJet, ← iteratedDeriv_eq_iterate] at this
      rw [real, Complex.norm_real, Real.norm_eq_abs]
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ A1 ha) (by linarith))
    rw [germ.iteratedDeriv_eq s, iteratedDeriv_const_mul_field, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (αmem u).1, iteratedDeriv_mul (κsmooth s) (gsmooth s)]
    have sum : ‖∑ a ∈ Finset.range (s + 1), (s.choose a : ℂ) * iteratedDeriv a (fun w : ℝ => ((κ w : ℝ) : ℂ)) t *
        iteratedDeriv (s - a) g t‖ ≤ 4 * c := by
      calc _ ≤ ∑ a ∈ Finset.range (s + 1), (s.choose a : ℝ) * c := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
            have ha' : a ≤ 2 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)).trans hs
            rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            calc _ ≤ c * A ^ 2 * ‖iteratedDeriv (s - a) g t‖ := mul_le_mul_of_nonneg_right (step a ha') (norm_nonneg _)
              _ = c * (A ^ 2 * ‖iteratedDeriv (s - a) g t‖) := by ring
              _ ≤ c * 1 := mul_le_mul_of_nonneg_left (small _ ((Nat.sub_le _ _).trans hs)) (by linarith)
              _ = c := mul_one _
        _ = 2 ^ s * c := by
            rw [← Finset.sum_mul]
            congr 1
            exact_mod_cast Nat.sum_range_choose s
        _ ≤ 2 ^ 2 * c := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (by linarith)
        _ = 4 * c := by norm_num
    calc _ ≤ 1 * (4 * c) := mul_le_mul (αmem u).2 sum (norm_nonneg _) zero_le_one
      _ = 4 * c := one_mul _
  · intro u
    by_cases hu : (u : ℂ) ∈ K
    · obtain ⟨h₁, h₂⟩ := Complex.mem_reProdIm.mp hu
      rw [Complex.ofReal_re] at h₁
      rw [Complex.ofReal_im] at h₂
      obtain ⟨zero, slope⟩ := (near (close h₁)).2.2.2.2 h₂
      have here := inside hu
      refine ⟨by rw [on here, zero, smul_zero], ?_⟩
      have dφ : HasFDerivAt φ (fderiv ℝ φ u) (u : ℂ) := ((φsmooth.differentiable (by simp)) _).hasFDerivAt
      have dG : HasFDerivAt G (0 : ℂ →L[ℝ] ComplexSpace m) (u : ℂ) := by
        have h := ((smooth.contDiffAt (opened.mem_nhds here)).differentiableAt (by simp)).hasFDerivAt
        rwa [slope] at h
      rw [(germOn here).fderiv_eq, show fderiv ℝ (fun x => φ x • G x) (u : ℂ) = _ from (dφ.smul dG).fderiv, zero]
      ext v
      simp
    · rw [off hu, (germOff hu).fderiv_eq]
      exact ⟨rfl, by simp⟩
  · intro z
    by_cases hz : z ∈ K
    · refine Or.inr ⟨inside hz, (Complex.mem_reProdIm.mp hz).2, fun i => ?_⟩
      rw [on (inside hz), Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (αmem _).1 (κmem _).1)]
      exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (αmem _).2 (κmem _).1 (κmem _).2)
    · exact Or.inl (off hz)
  · intro z hu h₁ h₂
    have hu' := abs_lt.mp hu
    have inK : z ∈ K := Complex.mem_reProdIm.mpr ⟨⟨by linarith [hu'.1], by linarith [hu'.2]⟩, ⟨by linarith, by linarith⟩⟩
    refine ⟨inside inK, ?_⟩
    have re₁ : ∀ᶠ x : ℂ in 𝓝 z, x.re ∈ Ioo (u₀ - r / 2) (u₀ + r / 2) :=
      Complex.continuous_re.continuousAt.eventually (isOpen_Ioo.eventually_mem ⟨by linarith [hu'.1], by linarith [hu'.2]⟩)
    have im₁ : ∀ᶠ x : ℂ in 𝓝 z, x.im ∈ Ioo p₂ q₂ :=
      Complex.continuous_im.continuousAt.eventually (isOpen_Ioo.eventually_mem ⟨h₁, h₂⟩)
    filter_upwards [germOn (inside inK), re₁, im₁] with x hx hre him
    have one : φ x = 1 := by
      change α x.re * κ x.im = 1
      rw [show α x.re = 1 from windowStep_one (by linarith) (by linarith) hre.1.le hre.2.le,
        show κ x.im = 1 from windowStep_one low high him.1.le him.2.le, one_mul]
    rw [hx, one, one_smul]

#print axioms exists_columnPatch

end Hilbert16.CleanRoom
