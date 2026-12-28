import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.AdditiveA.Pending.ConjugateGronwall
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
/-! # Transport along a radial leg in logarithmic time -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open scoped ComplexConjugate

private lemma hasDerivAt_norm_sq {g G : ℝ → ℂ} {s : ℝ}
    (hg : HasDerivAt g (G s) s) :
    HasDerivAt (fun t => ‖g t‖ ^ 2) (2 * (conj (g s) * G s).re) s := by
  have hr : HasDerivAt (fun t : ℝ => (g t).re) (G s).re s := by
    convert (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hg) using 1 <;>
      all_goals (first | rfl | simp [Complex.reCLM_apply])
  have hi : HasDerivAt (fun t : ℝ => (g t).im) (G s).im s := by
    convert (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hg) using 1 <;>
      all_goals (first | rfl | simp [Complex.imCLM_apply])
  have hr2 : HasDerivAt (fun t => (g t).re ^ 2)
      (2 * (g s).re * (G s).re) s := by
    convert hr.mul hr using 1
    · ext t
      simp [pow_two]
    · ring
  have hi2 : HasDerivAt (fun t => (g t).im ^ 2)
      (2 * (g s).im * (G s).im) s := by
    convert hi.mul hi using 1
    · ext t
      simp [pow_two]
    · ring
  have hsum := hr2.add hi2
  convert hsum using 1
  · ext t
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [pow_two]
    rfl
  · simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

private lemma sqrt_sq_mul_exp_bound {x y D : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ 2 ≤ y ^ 2 * Real.exp (2 * D)) : x ≤ y * Real.exp D := by
  have hsqrt := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hx, Real.sqrt_mul (sq_nonneg y),
    Real.sqrt_sq_eq_abs, abs_of_nonneg hy] at hsqrt
  have hexp : Real.sqrt (Real.exp (2 * D)) = Real.exp D := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos (2 * D)), Real.log_exp]
    congr 1
    ring
  rw [hexp] at hsqrt
  exact hsqrt

private theorem radial_norm_growth {g G M m : ℝ → ℂ} {a b K : ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (G s) s)
    (hM : ∀ s ∈ Icc a b, HasDerivAt M (m s) s)
    (hle : ∀ s ∈ Icc a b, ‖G s - m s * g s‖ ≤ K * ‖g s‖) :
    ‖g b‖ ≤ ‖g a‖ * Real.exp ((M b - M a).re + K * (b - a)) ∧
      ‖g a‖ ≤ ‖g b‖ * Real.exp (-(M b - M a).re + K * (b - a)) := by
  let q : ℝ → ℝ := fun s => ‖g s‖ ^ 2
  let A : ℝ → ℝ := fun s => (M s).re
  let α : ℝ → ℝ := fun s => A s + K * s
  let β : ℝ → ℝ := fun s => K * s - A s
  let φ : ℝ → ℝ := fun s => q s * Real.exp (-2 * α s)
  let ψ : ℝ → ℝ := fun s => q s * Real.exp (2 * β s)
  have hA (s : ℝ) (hs : s ∈ Icc a b) : HasDerivAt A (m s).re s := by
    convert (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hM s hs)) using 1 <;>
      simp [A, Complex.reCLM_apply] <;> rfl
  have hK' (s : ℝ) : HasDerivAt (fun t : ℝ => K * t) K s := by
    simpa using (hasDerivAt_id' s).const_mul K
  have hα (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt α ((m s).re + K) s := by
    convert (hA s hs).add (hK' s) using 1 <;> simp [α] <;> rfl
  have hβ (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt β (K - (m s).re) s := by
    convert (hK' s).sub (hA s hs) using 1 <;> simp [β] <;> rfl
  have hq (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt q (2 * (conj (g s) * G s).re) s := by
    simpa [q] using hasDerivAt_norm_sq (hg s hs)
  have hrem (s : ℝ) (hs : s ∈ Icc a b) :
      |(conj (g s) * (G s - m s * g s)).re| ≤ K * q s := by
    calc
      |(conj (g s) * (G s - m s * g s)).re| ≤
          ‖conj (g s) * (G s - m s * g s)‖ := Complex.abs_re_le_norm _
      _ = ‖g s‖ * ‖G s - m s * g s‖ := by simp [norm_mul]
      _ ≤ ‖g s‖ * (K * ‖g s‖) :=
        mul_le_mul_of_nonneg_left (hle s hs) (norm_nonneg _)
      _ = K * q s := by simp [q, pow_two]; ring
  have hdecomp (s : ℝ) :
      (conj (g s) * G s).re =
        (m s).re * q s + (conj (g s) * (G s - m s * g s)).re := by
    have hqdef : q s = (g s).re ^ 2 + (g s).im ^ 2 := by
      dsimp [q]
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring_nf
    have hmul : (conj (g s) * (m s * g s)).re = (m s).re * q s := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      rw [hqdef]
      ring
    have hsplit : G s = (G s - m s * g s) + m s * g s := by ring
    calc
      (conj (g s) * G s).re =
          (conj (g s) * ((G s - m s * g s) + m s * g s)).re := by rw [← hsplit]
      _ = (conj (g s) * (G s - m s * g s)).re +
          (conj (g s) * (m s * g s)).re := by rw [mul_add, Complex.add_re]
      _ = _ := by rw [hmul]; ring
  have hqUpper (s : ℝ) (hs : s ∈ Icc a b) :
      2 * (conj (g s) * G s).re ≤ 2 * ((m s).re + K) * q s := by
    have hr := (abs_le.mp (hrem s hs)).2
    rw [hdecomp s]
    nlinarith
  have hqLower (s : ℝ) (hs : s ∈ Icc a b) :
      2 * ((m s).re - K) * q s ≤ 2 * (conj (g s) * G s).re := by
    have hr := (abs_le.mp (hrem s hs)).1
    rw [hdecomp s]
    nlinarith
  have hφderiv (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt φ
        (2 * (conj (g s) * G s).re * Real.exp (-2 * α s) +
          q s * (Real.exp (-2 * α s) * (-2 * ((m s).re + K)))) s := by
    have harg : HasDerivAt (fun t : ℝ => -2 * α t) (-2 * ((m s).re + K)) s := by
      simpa using (hα s hs).const_mul (-2)
    have he : HasDerivAt (fun t : ℝ => Real.exp (-2 * α t))
        (Real.exp (-2 * α s) * (-2 * ((m s).re + K))) s := by
      convert (Real.hasDerivAt_exp (-2 * α s)).comp s harg using 1 <;>
        all_goals (first | rfl | (simp [Function.comp_def] <;> ring))
    convert (hq s hs).mul he using 1 <;>
      all_goals (first | rfl | (simp [φ] <;> ring))
  have hψderiv (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt ψ
        (2 * (conj (g s) * G s).re * Real.exp (2 * β s) +
          q s * (Real.exp (2 * β s) * (2 * (K - (m s).re)))) s := by
    have harg : HasDerivAt (fun t : ℝ => 2 * β t) (2 * (K - (m s).re)) s := by
      simpa using (hβ s hs).const_mul 2
    have he : HasDerivAt (fun t : ℝ => Real.exp (2 * β t))
        (Real.exp (2 * β s) * (2 * (K - (m s).re))) s := by
      convert (Real.hasDerivAt_exp (2 * β s)).comp s harg using 1 <;>
        all_goals (first | rfl | (simp [Function.comp_def] <;> ring))
    convert (hq s hs).mul he using 1 <;>
      all_goals (first | rfl | (simp [ψ] <;> ring))
  have hφnonpos (s : ℝ) (hs : s ∈ Icc a b) : deriv φ s ≤ 0 := by
    rw [(hφderiv s hs).deriv]
    have h := hqUpper s hs
    calc
      2 * (conj (g s) * G s).re * Real.exp (-2 * α s) +
          q s * (Real.exp (-2 * α s) * (-2 * ((m s).re + K))) =
          Real.exp (-2 * α s) *
            (2 * (conj (g s) * G s).re - 2 * ((m s).re + K) * q s) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
  have hψnonneg (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ deriv ψ s := by
    rw [(hψderiv s hs).deriv]
    have h := hqLower s hs
    calc
      2 * (conj (g s) * G s).re * Real.exp (2 * β s) +
          q s * (Real.exp (2 * β s) * (2 * (K - (m s).re))) =
          Real.exp (2 * β s) *
            (2 * (conj (g s) * G s).re - 2 * ((m s).re - K) * q s) := by ring
      _ ≥ 0 := mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
  have hφbound : ∀ ⦃x⦄, x ∈ Icc a b → φ x ≤ φ a :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := φ) (f' := fun s => deriv φ s) (a := a) (b := b)
      (fun s hs => (hφderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => by
        have hd := (hφderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt (s := Ici s)
        rw [(hφderiv s (Ico_subset_Icc_self hs)).deriv]
        exact hd)
      (B := fun _ : ℝ => φ a) (B' := fun _ => 0) le_rfl continuousOn_const
      (fun x _ => by simpa using (hasDerivAt_const x (φ a)).hasDerivWithinAt)
      (fun s hs => by
        exact hφnonpos s (Ico_subset_Icc_self hs))
  have hnegψderiv (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun t => -ψ t) (-(2 * (conj (g s) * G s).re * Real.exp (2 * β s) +
        q s * (Real.exp (2 * β s) * (2 * (K - (m s).re)))) ) s := by
    convert (hψderiv s hs).neg using 1 <;>
      all_goals (first | rfl | (simp <;> ring))
  have hψbound : ∀ ⦃x⦄, x ∈ Icc a b → -ψ x ≤ -ψ a :=
    image_le_of_deriv_right_le_deriv_boundary
      (f := fun s => -ψ s) (f' := fun s => deriv (fun t => -ψ t) s) (a := a) (b := b)
      (fun s hs => (hnegψderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => by
        have hd := (hnegψderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt (s := Ici s)
        rw [(hnegψderiv s (Ico_subset_Icc_self hs)).deriv]
        exact hd)
      (B := fun _ : ℝ => -ψ a) (B' := fun _ => 0) le_rfl continuousOn_const
      (fun x _ => by simpa using (hasDerivAt_const x (-ψ a)).hasDerivWithinAt)
      (fun s hs => by
        have h := hψnonneg s (Ico_subset_Icc_self hs)
        rw [(hψderiv s (Ico_subset_Icc_self hs)).deriv] at h
        rw [(hnegψderiv s (Ico_subset_Icc_self hs)).deriv]
        linarith)
  have hφab := hφbound (right_mem_Icc.mpr hab)
  have hψab : ψ a ≤ ψ b := by
    have h := hψbound (right_mem_Icc.mpr hab)
    linarith
  have hαdiff : α b - α a = (M b - M a).re + K * (b - a) := by
    simp [α, A, Complex.sub_re]
    ring
  have hβdiff : β b - β a = -(M b - M a).re + K * (b - a) := by
    simp [β, A, Complex.sub_re]
    ring
  have hforwardSq : q b ≤ q a * Real.exp (2 * ((M b - M a).re + K * (b - a))) := by
    have hmul := mul_le_mul_of_nonneg_right hφab (le_of_lt (Real.exp_pos (2 * α b)))
    have hleft : (q b * Real.exp (-2 * α b)) * Real.exp (2 * α b) = q b := by
      calc
        _ = q b * (Real.exp (-2 * α b) * Real.exp (2 * α b)) := by ring
        _ = q b := by rw [← Real.exp_add]; simp
    have hright : (q a * Real.exp (-2 * α a)) * Real.exp (2 * α b) =
        q a * Real.exp (2 * (α b - α a)) := by
      calc
        _ = q a * (Real.exp (-2 * α a) * Real.exp (2 * α b)) := by ring
        _ = q a * Real.exp (-2 * α a + 2 * α b) := by rw [← Real.exp_add]
        _ = q a * Real.exp (2 * (α b - α a)) := by congr 2 <;> ring
    calc
      q b = (q b * Real.exp (-2 * α b)) * Real.exp (2 * α b) := hleft.symm
      _ ≤ (q a * Real.exp (-2 * α a)) * Real.exp (2 * α b) := hmul
      _ = q a * Real.exp (2 * ((M b - M a).re + K * (b - a))) := by
        rw [hright, hαdiff]
  have hbackwardSq : q a ≤ q b * Real.exp (2 * (-(M b - M a).re + K * (b - a))) := by
    have hmul := mul_le_mul_of_nonneg_right hψab (le_of_lt (Real.exp_pos (-2 * β a)))
    have hleft : (q a * Real.exp (2 * β a)) * Real.exp (-2 * β a) = q a := by
      calc
        _ = q a * (Real.exp (2 * β a) * Real.exp (-2 * β a)) := by ring
        _ = q a := by rw [← Real.exp_add]; simp
    have hright : (q b * Real.exp (2 * β b)) * Real.exp (-2 * β a) =
        q b * Real.exp (2 * (β b - β a)) := by
      calc
        _ = q b * (Real.exp (2 * β b) * Real.exp (-2 * β a)) := by ring
        _ = q b * Real.exp (2 * β b + -2 * β a) := by rw [← Real.exp_add]
        _ = q b * Real.exp (2 * (β b - β a)) := by congr 2 <;> ring
    calc
      q a = (q a * Real.exp (2 * β a)) * Real.exp (-2 * β a) := hleft.symm
      _ ≤ (q b * Real.exp (2 * β b)) * Real.exp (-2 * β a) := hmul
      _ = q b * Real.exp (2 * (-(M b - M a).re + K * (b - a))) := by
        rw [hright, hβdiff]
  constructor
  · exact sqrt_sq_mul_exp_bound (norm_nonneg _) (norm_nonneg _) (by simpa [q] using hforwardSq)
  · exact sqrt_sq_mul_exp_bound (norm_nonneg _) (norm_nonneg _) (by simpa [q] using hbackwardSq)

/- Proof sketch. Treat the parametrization `s ↦ ε * exp s` on
`[log (min a b), log (max a b)]` (`Real.exp_log`). With `g s = f (ε e^s)`,
`G s = f' (ε e^s) * (ε e^s)`, `N s = μ (ε e^s)`, `n s = μ' (ε e^s) * (ε e^s)` (chain rule
`HasDerivAt.comp` with `Complex.ofReal` and `Real.exp`), one has
`‖G s - n s * g s‖ = e^s ‖f' - μ' f‖ ≤ C ‖g s‖` by `hle` at `τ = e^s`. Apply
The squared-norm growth estimate in `radial_norm_growth` then gives the endpoint bounds, and
`exp (C (log max - log min)) = (max / min) ^ C` (`Real.rpow_def_of_pos`, `Real.log_div`). -/
/-- Transport along the real ray `ε ℝ₊` between the moduli `a` and `b`,
with the relative error `C / |w|`. -/
theorem radial_leg_transport {f f' μ μ' : ℂ → ℂ} {ε a b C : ℝ} (hε : ε = 1 ∨ ε = -1)
    (ha : 0 < a) (hb : 0 < b) (hC : 0 ≤ C)
    (hf : ∀ τ : ℝ, min a b ≤ τ → τ ≤ max a b →
      HasDerivAt f (f' ((ε * τ : ℝ) : ℂ)) ((ε * τ : ℝ) : ℂ))
    (hμ : ∀ τ : ℝ, min a b ≤ τ → τ ≤ max a b →
      HasDerivAt μ (μ' ((ε * τ : ℝ) : ℂ)) ((ε * τ : ℝ) : ℂ))
    (hle : ∀ τ : ℝ, min a b ≤ τ → τ ≤ max a b →
      ‖f' ((ε * τ : ℝ) : ℂ) - μ' ((ε * τ : ℝ) : ℂ) * f ((ε * τ : ℝ) : ℂ)‖ ≤
        C / τ * ‖f ((ε * τ : ℝ) : ℂ)‖) :
    ‖f ((ε * b : ℝ) : ℂ)‖ ≤ ‖f ((ε * a : ℝ) : ℂ)‖ *
      Real.exp ((μ ((ε * b : ℝ) : ℂ) - μ ((ε * a : ℝ) : ℂ)).re) * (max a b / min a b) ^ C := by
  let lo := Real.log (min a b)
  let hi := Real.log (max a b)
  let γ : ℝ → ℂ := fun s => ((ε * Real.exp s : ℝ) : ℂ)
  let F : ℝ → ℂ := fun s => f' (γ s) * γ s
  let M : ℝ → ℂ := fun s => μ (γ s)
  let m : ℝ → ℂ := fun s => μ' (γ s) * γ s
  have hmin : 0 < min a b := lt_min ha hb
  have hmax : 0 < max a b := lt_of_lt_of_le ha (le_max_left a b)
  have hlohi : lo ≤ hi := Real.log_le_log hmin min_le_max
  have hγ' (s : ℝ) : HasDerivAt γ (γ s) s := by
    have he : HasDerivAt (fun t : ℝ => ε * Real.exp t) (ε * Real.exp s) s := by
      convert (Real.hasDerivAt_exp s).const_mul ε using 1 <;> ring
    simpa [γ] using he.ofReal_comp
  have hτbounds {s : ℝ} (hs : s ∈ Icc lo hi) :
      min a b ≤ Real.exp s ∧ Real.exp s ≤ max a b := by
    constructor
    · rw [← Real.exp_log hmin]
      exact Real.exp_le_exp.mpr hs.1
    · rw [← Real.exp_log hmax]
      exact Real.exp_le_exp.mpr hs.2
  have hf' (s : ℝ) (hs : s ∈ Icc lo hi) :
      HasDerivAt (fun t => f (γ t)) (F s) s := by
    have hb := hτbounds hs
    have h := hf (Real.exp s) hb.1 hb.2
    convert h.complexToReal_fderiv.comp_hasDerivAt s (hγ' s) using 1 <;>
      simp [F, γ] <;> rfl
  have hM' (s : ℝ) (hs : s ∈ Icc lo hi) :
      HasDerivAt M (m s) s := by
    have hb := hτbounds hs
    have h := hμ (Real.exp s) hb.1 hb.2
    convert h.complexToReal_fderiv.comp_hasDerivAt s (hγ' s) using 1 <;>
      simp [M, m, γ] <;> rfl
  have hnormγ (s : ℝ) : ‖γ s‖ = Real.exp s := by
    rw [show γ s = ((ε * Real.exp s : ℝ) : ℂ) by rfl, Complex.norm_real,
      Real.norm_eq_abs]
    rcases hε with hε | hε <;> simp [hε]
  have hle' (s : ℝ) (hs : s ∈ Icc lo hi) :
      ‖F s - m s * f (γ s)‖ ≤ C * ‖f (γ s)‖ := by
    have hb := hτbounds hs
    have heq : F s - m s * f (γ s) =
        (f' (γ s) - μ' (γ s) * f (γ s)) * γ s := by
      dsimp [F, m]
      ring
    rw [heq, norm_mul, hnormγ]
    calc
      ‖f' (γ s) - μ' (γ s) * f (γ s)‖ * Real.exp s ≤
          (C / Real.exp s * ‖f (γ s)‖) * Real.exp s := by
            apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos s))
            exact hle (Real.exp s) hb.1 hb.2
      _ = C * ‖f (γ s)‖ := by
        field_simp [ne_of_gt (Real.exp_pos s)]
  have hgr := radial_norm_growth (g := fun s => f (γ s)) (G := F)
      (M := M) (m := m) (a := lo) (b := hi) (K := C) hlohi hC hf' hM' hle'
  have hpow : Real.exp (C * (hi - lo)) = (max a b / min a b) ^ C := by
    rw [Real.rpow_def_of_pos (div_pos hmax hmin), Real.log_div hmax.ne' hmin.ne']
    dsimp [hi, lo]
    ring_nf
  by_cases hab : a ≤ b
  · have hA : γ lo = ((ε * a : ℝ) : ℂ) := by
      unfold γ lo
      rw [min_eq_left hab, Real.exp_log ha]
    have hB : γ hi = ((ε * b : ℝ) : ℂ) := by
      unfold γ hi
      rw [max_eq_right hab, Real.exp_log hb]
    have hbound := hgr.1
    rw [hA, hB] at hbound
    have hMab : (M hi - M lo).re =
        (μ ((ε * b : ℝ) : ℂ) - μ ((ε * a : ℝ) : ℂ)).re := by
      simp [M, hA, hB]
    rw [hMab, Real.exp_add, hpow] at hbound
    simpa only [mul_assoc] using hbound
  · have hba : b ≤ a := le_of_not_ge hab
    have hA : γ lo = ((ε * b : ℝ) : ℂ) := by
      unfold γ lo
      rw [min_eq_right hba, Real.exp_log hb]
    have hB : γ hi = ((ε * a : ℝ) : ℂ) := by
      unfold γ hi
      rw [max_eq_left hba, Real.exp_log ha]
    have hbound := hgr.2
    rw [hA, hB] at hbound
    have hMba : -((M hi - M lo).re) =
        (μ ((ε * b : ℝ) : ℂ) - μ ((ε * a : ℝ) : ℂ)).re := by
      simp [M, hA, hB]
    rw [hMba, Real.exp_add, hpow] at hbound
    simpa only [mul_assoc] using hbound

end Hilbert16.AdditiveA
