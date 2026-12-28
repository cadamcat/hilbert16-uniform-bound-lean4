import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ScalarDampedIntegral
/-! # Damped decay with forcing from two exponentially thin endpoints -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set

/-- Comparison on the last half of the elapsed interval removes the
initial state and the left layer, while retaining the remaining right
layer. The constant is independent of the ratio of the two clocks. -/
theorem scalar_two_endpoint_decay (z forcing : ℝ → ℝ) (L W σ H r : ℝ)
    (hL : 0 < L) (hW : 0 < W) (hσ : 0 < σ) (hH : 0 ≤ H) (hr : 0 ≤ r)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt z (-W*z t+forcing t) t)
    (hstate : ∀ t ∈ Icc (0 : ℝ) 1, |z t| ≤ r)
    (hforcing : ∀ t ∈ Icc (0 : ℝ) 1,
      |forcing t| ≤ H*L*(Real.exp (-σ*L*t)+Real.exp (-σ*L*(1-t)))) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      |z t| ≤ r*Real.exp (-W*(t/2))+
        (H/σ)*(Real.exp (-σ*L*(t/2))+Real.exp (-σ*L*(1-t))) := by
  let ψ := fun s : ℝ => (H/σ)*(Real.exp (-σ*L*(1-s))-Real.exp (-σ*L*s))
  let dψ := fun s : ℝ => H*L*(Real.exp (-σ*L*s)+Real.exp (-σ*L*(1-s)))
  have hψ (s : ℝ) : HasDerivAt ψ (dψ s) s := by
    have hl := (((hasDerivAt_id s).const_mul (-σ*L)).exp)
    have hr := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul (-σ*L)).exp
    simp only [id_eq,Pi.sub_apply] at hl hr
    convert (hr.sub hl).const_mul (H/σ) using 1 <;>
      dsimp only [ψ,dψ] <;> field_simp <;> ring
  intro t ht
  have hhalf : t/2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.1,ht.2]⟩
  have hsub : Icc (t/2) t ⊆ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨hhalf.1.trans hs.1,hs.2.trans ht.2⟩
  have hinc (s : ℝ) (hs : s ∈ Icc (t/2) t) : ψ (t/2) ≤ ψ s := by
    have hp : 0 ≤ σ*L := mul_nonneg hσ.le hL.le
    have he₁ : Real.exp (-σ*L*(1-t/2)) ≤ Real.exp (-σ*L*(1-s)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hs.1 hp]
    have he₂ : Real.exp (-σ*L*s) ≤ Real.exp (-σ*L*(t/2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hs.1 hp]
    exact mul_le_mul_of_nonneg_left (by linarith only [he₁,he₂]) (div_nonneg hH hσ.le)
  have hb := scalar_damped_integral_bound z forcing ψ dψ (t/2) t W r hW hr
    (fun s hs => hd s (hsub hs)) hψ hinc (fun s hs => hforcing s (hsub hs))
    (hstate (t/2) hhalf) t ⟨by linarith [ht.1],le_rfl⟩
  have hprim : ψ t-ψ (t/2) ≤
      (H/σ)*(Real.exp (-σ*L*(t/2))+Real.exp (-σ*L*(1-t))) := by
    dsimp only [ψ]
    nlinarith only [mul_nonneg (div_nonneg hH hσ.le) (Real.exp_nonneg (-σ*L*t)),
      mul_nonneg (div_nonneg hH hσ.le) (Real.exp_nonneg (-σ*L*(1-t/2)))]
  rw [show t-t/2 = t/2 by ring] at hb
  linarith only [hb,hprim]

end Hilbert16.RawPackets
