import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L3Straighten
/-!
# Circle averages of real-symmetric functions

Reversing the circle parameter conjugates the orbit of a conjugate point, and
both straightening kernels are conjugated by the same reversal. Hence the
orbit average and the orbit primitive of a real-symmetric function are
real-symmetric, and real at real points.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Hilbert16.Blueprint Hilbert16.AdditivePrimitives
open scoped Real ComplexConjugate

variable {m : ℕ} {W : Fin m → ℤ}

theorem circleChar_one_sub (k : ℤ) (θ : ℝ) : circleChar k (1 - θ) = conj (circleChar k θ) := by
  have h1 : circleChar k (1 - θ) * circleChar k θ = 1 := by
    rw [← circleChar_add]; simp
  have h2 : conj (circleChar k θ) * circleChar k θ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_circleChar]; simp
  have hne := circleChar_ne_zero k θ
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

theorem torusAct_one_sub_conj (θ : ℝ) (z : ComplexSpace m) :
    torusAct W (1 - θ) (conjV z) = conjV (torusAct W θ z) := by
  funext i; simp [torusAct, conjV, circleChar_one_sub]

theorem projKernel_zero_one_sub (θ : ℝ) : projKernel 0 (1 - θ) = conj (projKernel 0 θ) := by
  simp [projKernel]

theorem invKernel_one_zero_one_sub (θ : ℝ) :
    invKernel 1 0 (1 - θ) = conj (invKernel 1 0 θ) := by
  simp only [invKernel, Nat.cast_one, mul_one, neg_zero, circleChar_zero_freq]
  simp [Complex.conj_ofReal, Complex.conj_I, map_sub, map_ofNat]
  ring

/-- Orbit integrals of a real-symmetric function against a kernel conjugated
by reversal are real-symmetric. -/
theorem torusIntegral_conj {κ : ℝ → ℂ} (hκ : ∀ θ, κ (1 - θ) = conj (κ θ))
    {f : ComplexSpace m → ℂ} (U : Set (ComplexSpace m)) (hinv : TorusInvariant W U)
    (hf : ∀ y ∈ U, f (conjV y) = conj (f y)) (z : ComplexSpace m) (hz : z ∈ U) :
    torusIntegral W κ f (conjV z) = conj (torusIntegral W κ f z) := by
  unfold torusIntegral
  rw [← intervalIntegral.intervalIntegral_conj]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ => κ θ * f (torusAct W θ (conjV z))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro θ _
  simp only
  rw [hκ, torusAct_one_sub_conj, hf _ (hinv θ z hz), map_mul]

theorem straightAvg_conj {f : ComplexSpace m → ℂ} (U : Set (ComplexSpace m))
    (hinv : TorusInvariant W U) (hf : ∀ y ∈ U, f (conjV y) = conj (f y))
    (z : ComplexSpace m) (hz : z ∈ U) :
    straightAvg W f (conjV z) = conj (straightAvg W f z) :=
  torusIntegral_conj projKernel_zero_one_sub U hinv hf z hz

theorem straightPrim_conj {f : ComplexSpace m → ℂ} (U : Set (ComplexSpace m))
    (hinv : TorusInvariant W U) (hf : ∀ y ∈ U, f (conjV y) = conj (f y))
    (z : ComplexSpace m) (hz : z ∈ U) :
    straightPrim W f (conjV z) = conj (straightPrim W f z) :=
  torusIntegral_conj invKernel_one_zero_one_sub U hinv hf z hz

/-- Real-symmetric functions are real at real points. -/
theorem im_eq_zero_of_conj {g : ComplexSpace m → ℂ} (x : Space m)
    (hg : g (conjV (complexify x)) = conj (g (complexify x))) : (g (complexify x)).im = 0 := by
  rw [conjV_complexify] at hg
  have := congrArg Complex.im hg
  simp only [Complex.conj_im] at this
  linarith

#print axioms torusIntegral_conj
#print axioms straightAvg_conj
#print axioms straightPrim_conj

end Hilbert16.TerminalAnnuli
