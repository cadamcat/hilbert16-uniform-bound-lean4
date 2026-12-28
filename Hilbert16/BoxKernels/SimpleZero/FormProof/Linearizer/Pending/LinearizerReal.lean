import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Defs
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.CoordDerivReal
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.StateDerivFderiv
/-!
# The linearizer is real on real points
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric Filter
open scoped Topology

private theorem eq_ofReal_of_im {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext (Complex.ofReal_re z.re).symm (hz.trans (Complex.ofReal_im z.re).symm)

private theorem intervalIntegral_im_eq_zero {f : ℝ → ℂ} {a b : ℝ}
    (h : ∀ t ∈ Set.uIcc a b, (f t).im = 0) : (∫ t in a..b, f t).im = 0 := by
  have heq : (∫ t in a..b, f t) = ∫ t in a..b, ((f t).re : ℂ) :=
    intervalIntegral.integral_congr fun t ht => eq_ofReal_of_im (h t ht)
  rw [heq, intervalIntegral.integral_ofReal, Complex.ofReal_im]

/-
Proof sketch:
Put `w = complexify x`, `c = root w` (real by `hreal`), `u = w last - c` (real). For real `t ∈ [0,1]`
the point `setStateC w (c + t u)` is the complexification of a real point (state `c.re + t u.re`)
and lies in `polyC ρ ⊆ E.domain` (ordinary and profile blocks below `ρa ≤ ρ/8`, state within
`ρ/8 + ρ/8` of `ζ₀`). On the open domain `E.value` is real on real points (`E.real_values`), so
`stateDeriv E.value = coordDeriv last E.value` (`stateDeriv_eq_fderiv`) is real on real points of the
domain (`coordDeriv_im_eq_zero`), analytic there (`AnalyticOnNhd.fderiv`), and the same argument
again makes `stateDeriv (stateDeriv E.value)` real there. Hence the integrands of `taylorQ1` at
`(w, t u)` are real, so `taylorQ1`, `taylorQ`, `taylorRatio` at `(w, t u)` are real
(`intervalIntegral.integral_ofReal` after rewriting the integrand as `((·.re : ℝ) : ℂ)`), the
integral in `linPotential` is real, and `linearizerOf = u exp(-G)` is real.
-/
/-- The linearizer of a real-on-real factor with a real root is real on real
points of the tube. -/
theorem linearizerOf_real {k r : ℕ} (E : BoundedAnalyticField (k + r + 1)) (ω₀ : Space k)
    (ζ₀ : ℝ) {ρ ρa : ℝ} (hpoly : polyC (complexify ω₀) (ζ₀ : ℂ) ρ ⊆ E.domain) (hρa : ρa ≤ ρ / 8)
    {root : ComplexSpace (k + r + 1) → ℂ}
    (hnear : ∀ w ∈ baseBoxC (complexify ω₀) ρa, ‖root w - ζ₀‖ ≤ ρ / 8)
    (hreal : ∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρa →
      (root (complexify x)).im = 0)
    {x : Space (k + r + 1)} (hx : complexify x ∈ baseBoxC (complexify ω₀) ρa)
    (hu : ‖complexify x (Fin.last _) - root (complexify x)‖ < ρ / 8) :
    (linearizerOf E.value root (complexify x)).im = 0 := by
  let w : ComplexSpace (k + r + 1) := complexify x
  let u : ℂ := w (Fin.last (k + r)) - root w
  have huim : u.im = 0 := by
    have hwim : (w (Fin.last (k + r))).im = 0 := by
      change ((x (Fin.last (k + r)) : ℂ)).im = 0
      exact Complex.ofReal_im _
    rw [show u = w (Fin.last (k + r)) - root w from rfl, Complex.sub_im, hwim,
      hreal x hx, sub_zero]
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (stateDeriv E.value (setStateC w (root w + (t : ℂ) * u))).im = 0 ∧
      (stateDeriv (stateDeriv E.value) (setStateC w (root w + (t : ℂ) * u))).im = 0 := by
    intro t ht0 ht1
    let ζ : ℂ := root w + (t : ℂ) * u
    have hρ8 : 0 < ρ / 8 := lt_of_le_of_lt (norm_nonneg u) hu
    have hρ : 0 < ρ := by
      simpa using (lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mp hρ8
    have hρaρ : ρa < ρ := lt_of_le_of_lt hρa (div_lt_self hρ (by norm_num : (1 : ℝ) < 8))
    have hζim : ζ.im = 0 := by
      have htuim : ((t : ℂ) * u).im = 0 := by
        rw [eq_ofReal_of_im huim, ← Complex.ofReal_mul, Complex.ofReal_im]
      rw [show ζ = root w + (t : ℂ) * u from rfl, Complex.add_im, hreal x hx, htuim, add_zero]
    let y : Space (k + r + 1) := Function.update x (Fin.last (k + r)) ζ.re
    have hpy : setStateC w ζ = complexify y := by
      ext i
      by_cases hi : i = Fin.last (k + r)
      · subst i
        rw [setStateC_last]
        dsimp [complexify, y]
        rw [Function.update_self]
        exact eq_ofReal_of_im hζim
      · rw [setStateC, Function.update_of_ne hi]
        dsimp [complexify, y]
        rw [Function.update_of_ne hi]
        rfl
    have hmem : setStateC w ζ ∈ polyC (complexify ω₀) (ζ₀ : ℂ) ρ := by
      refine ⟨?_, ?_, ?_⟩
      · rw [argOrdC_setStateC]
        exact lt_trans hx.1 hρaρ
      · rw [argProfC_setStateC]
        exact lt_trans hx.2 hρaρ
      · rw [setStateC_last]
        have htu : ‖(t : ℂ) * u‖ < ρ / 8 := by
          calc
            ‖(t : ℂ) * u‖ = ‖(t : ℂ)‖ * ‖u‖ := norm_mul _ _
            _ = t * ‖u‖ := by rw [Complex.norm_of_nonneg ht0]
            _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
            _ = ‖u‖ := one_mul _
            _ < ρ / 8 := hu
        have hroot : ‖root w - (ζ₀ : ℂ)‖ ≤ ρ / 8 := by simpa using hnear w hx
        have hsplit : ζ - (ζ₀ : ℂ) = (root w - (ζ₀ : ℂ)) + (t : ℂ) * u := by
          simp only [ζ]
          ring
        rw [hsplit]
        have hsum : ‖(root w - (ζ₀ : ℂ)) + (t : ℂ) * u‖ ≤
            ‖root w - (ζ₀ : ℂ)‖ + ‖(t : ℂ) * u‖ := norm_add_le _ _
        have hlt : ‖root w - (ζ₀ : ℂ)‖ + ‖(t : ℂ) * u‖ < ρ / 4 := by
          calc
            ‖root w - (ζ₀ : ℂ)‖ + ‖(t : ℂ) * u‖ < ρ / 8 + ρ / 8 :=
              add_lt_add_of_le_of_lt hroot htu
            _ = ρ / 4 := by ring
        exact lt_of_le_of_lt hsum (lt_trans hlt (div_lt_self hρ (by norm_num : (1 : ℝ) < 4)))
    have hp : complexify y ∈ E.domain := by
      rw [← hpy]
      exact hpoly hmem
    have h1eq : stateDeriv E.value (complexify y) =
        coordDeriv (Fin.last (k + r)) E.value (complexify y) := by
      rw [stateDeriv_eq_fderiv ((E.analytic _ hp).differentiableAt)]
      rfl
    have h1im : (stateDeriv E.value (complexify y)).im = 0 := by
      rw [h1eq]
      exact coordDeriv_im_eq_zero E.analytic (E.domain_open.mem_nhds hp)
        (fun y' hy' => E.real_values y' hy') (Fin.last (k + r))
    have hGan : AnalyticOnNhd ℂ (coordDeriv (Fin.last (k + r)) E.value) E.domain :=
      analyticOnNhd_coordDeriv E.analytic (Fin.last (k + r))
    have hagree : stateDeriv E.value =ᶠ[𝓝 (complexify y)]
        coordDeriv (Fin.last (k + r)) E.value := by
      filter_upwards [E.domain_open.mem_nhds hp] with z hz
      rw [stateDeriv_eq_fderiv ((E.analytic z hz).differentiableAt)]
      rfl
    have hSdiff : DifferentiableAt ℂ (stateDeriv E.value) (complexify y) :=
      ((hGan _ hp).differentiableAt).congr_of_eventuallyEq hagree
    have h2eq : stateDeriv (stateDeriv E.value) (complexify y) =
        coordDeriv (Fin.last (k + r)) (coordDeriv (Fin.last (k + r)) E.value)
          (complexify y) := by
      rw [stateDeriv_eq_fderiv hSdiff]
      rw [hagree.fderiv_eq]
      rfl
    have hGre : ∀ y' : Space (k + r + 1), complexify y' ∈ E.domain →
        (coordDeriv (Fin.last (k + r)) E.value (complexify y')).im = 0 := by
      intro y' hy'
      exact coordDeriv_im_eq_zero E.analytic (E.domain_open.mem_nhds hy')
        (fun y'' hy'' => E.real_values y'' hy'') (Fin.last (k + r))
    have h2im : (stateDeriv (stateDeriv E.value) (complexify y)).im = 0 := by
      rw [h2eq]
      exact coordDeriv_im_eq_zero hGan (E.domain_open.mem_nhds hp) hGre
        (Fin.last (k + r))
    constructor
    · rw [show setStateC w (root w + (t : ℂ) * u) = complexify y from hpy]
      exact h1im
    · rw [show setStateC w (root w + (t : ℂ) * u) = complexify y from hpy]
      exact h2im
  have hQ1 : ∀ v : ℂ, (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      (stateDeriv (stateDeriv E.value) (setStateC w (root w + (s : ℂ) * v))).im = 0) →
      (taylorQ1 E.value root w v).im = 0 := by
    intro v hv
    unfold taylorQ1
    refine intervalIntegral_im_eq_zero ?_
    intro s hs
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := by
      rwa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
    rw [eq_ofReal_of_im (Complex.ofReal_im (1 - s)),
      eq_ofReal_of_im (hv s hsI.1 hsI.2), ← Complex.ofReal_mul, Complex.ofReal_im]
  have hscale (s t : ℝ) : root w + (s : ℂ) * ((t : ℂ) * u) =
      root w + ((s * t : ℝ) : ℂ) * u := by
    rw [← mul_assoc, ← Complex.ofReal_mul]
  have hQ1tu (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      (taylorQ1 E.value root w ((t : ℂ) * u)).im = 0 := by
    refine hQ1 ((t : ℂ) * u) ?_
    intro s hs0 hs1
    have hσ0 : 0 ≤ s * t := mul_nonneg hs0 ht0
    have hσ1 : s * t ≤ 1 := by
      calc
        s * t ≤ 1 * t := mul_le_mul_of_nonneg_right hs1 ht0
        _ = t := one_mul _
        _ ≤ 1 := ht1
    have hder := (hseg (s * t) hσ0 hσ1).2
    rw [show setStateC w (root w + (s : ℂ) * ((t : ℂ) * u)) =
        setStateC w (root w + ((s * t : ℝ) : ℂ) * u) from congr_arg (setStateC w) (hscale s t)]
    exact hder
  have hbim : (stateDeriv E.value (setStateC w (root w))).im = 0 := by
    have hb := (hseg 0 (le_refl (0 : ℝ)) zero_le_one).1
    rw [show setStateC w (root w) = setStateC w (root w + (0 : ℂ) * u) by simp]
    exact hb
  have hQ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      (taylorQ E.value root w ((t : ℂ) * u)).im = 0 := by
    unfold taylorQ
    have hv : ((t : ℂ) * u).im = 0 := by
      rw [eq_ofReal_of_im huim, ← Complex.ofReal_mul, Complex.ofReal_im]
    have hprod : ((t : ℂ) * u) * taylorQ1 E.value root w ((t : ℂ) * u) =
        (((t : ℂ) * u).re : ℂ) * ((taylorQ1 E.value root w ((t : ℂ) * u)).re : ℂ) :=
      congr_arg₂ (fun a b => a * b) (eq_ofReal_of_im hv) (eq_ofReal_of_im (hQ1tu t ht0 ht1))
    rw [eq_ofReal_of_im hbim, hprod, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_im]
  have hratio (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      (taylorRatio E.value root w ((t : ℂ) * u)).im = 0 := by
    unfold taylorRatio
    rw [eq_ofReal_of_im (hQ1tu t ht0 ht1), eq_ofReal_of_im (hQ t ht0 ht1),
      ← Complex.ofReal_div, Complex.ofReal_im]
  have hGim : (linPotential E.value root w u).im = 0 := by
    unfold linPotential
    have hint : (∫ t in (0 : ℝ)..1, taylorRatio E.value root w ((t : ℂ) * u)).im = 0 := by
      refine intervalIntegral_im_eq_zero ?_
      intro t ht
      have htI : t ∈ Set.Icc (0 : ℝ) 1 := by
        rwa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      exact hratio t htI.1 htI.2
    have hprod : u * ∫ t in (0 : ℝ)..1, taylorRatio E.value root w ((t : ℂ) * u) =
        (u.re : ℂ) * ((∫ t in (0 : ℝ)..1, taylorRatio E.value root w ((t : ℂ) * u)).re : ℂ) :=
      congr_arg₂ (fun a b => a * b) (eq_ofReal_of_im huim) (eq_ofReal_of_im hint)
    rw [hprod, ← Complex.ofReal_mul, Complex.ofReal_im]
  unfold linearizerOf
  rw [show w (Fin.last (k + r)) - root w = u from rfl]
  have hexp : (Complex.exp (-linPotential E.value root w u)).im = 0 := by
    have hneg : (-linPotential E.value root w u).im = 0 := by
      rw [Complex.neg_im, hGim, neg_zero]
    rw [eq_ofReal_of_im hneg, Complex.exp_ofReal_im]
  have hprod : u * Complex.exp (-linPotential E.value root w u) =
      (u.re : ℂ) * ((Complex.exp (-linPotential E.value root w u)).re : ℂ) :=
    congr_arg₂ (fun a b => a * b) (eq_ofReal_of_im huim) (eq_ofReal_of_im hexp)
  rw [hprod, ← Complex.ofReal_mul, Complex.ofReal_im]

end Hilbert16.BoxKernels
