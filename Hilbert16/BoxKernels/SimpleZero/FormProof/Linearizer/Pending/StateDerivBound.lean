import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Defs
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.StateDerivFderiv
import Hilbert16.BoxKernels.UniformCauchyBounds
/-!
# Cauchy bound for the second state derivative
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric Filter
open scoped Topology

/-
Proof sketch:
`polyC (complexify ω₀) ζ₀ s` is the sup-norm ball of radius `s` around `C = mkArgC (complexify ω₀) 0 ζ₀`
(blocks of `Fin.append`; `pi_norm_lt_iff`). So `ball C ρ ⊆ E.domain` and `w ∈ ball C (3ρ/4)`;
`complex_jet_two_le` (UniformCauchyBounds.lean) with `R = ρ/2` bounds
`complexProfileJet [Fin.last _, Fin.last _] E.value w = coordDeriv last (coordDeriv last E.value) w`
by `16 E.bound / R² = 64 E.bound / ρ²`. On the open domain, `stateDeriv E.value = coordDeriv last E.value`
(`stateDeriv_eq_fderiv`, `E.analytic`), so their `fderiv`s agree at `w`
(`Filter.EventuallyEq.fderiv_eq`), and `coordDeriv last E.value` is analytic (hence differentiable)
there (`AnalyticOnNhd.fderiv`); a second `stateDeriv_eq_fderiv` identifies
`stateDeriv (stateDeriv E.value) w` with the jet.
-/

open Hilbert16.Blueprint.Elimination

private theorem natAdd_zero_eq_last (n : ℕ) :
    Fin.natAdd n (0 : Fin 1) = Fin.last n := by
  ext
  simp

private theorem mkArgC_ord {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ)
    (j : Fin k) :
    mkArgC ω X z (Fin.castAdd 1 (Fin.castAdd r j)) = ω j := by
  rw [mkArgC, Fin.append_left, Fin.append_left]

private theorem mkArgC_prof {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ)
    (j : Fin r) :
    mkArgC ω X z (Fin.castAdd 1 (Fin.natAdd k j)) = X j := by
  rw [mkArgC, Fin.append_left, Fin.append_right]

private theorem mkArgC_state {k r : ℕ} (ω : ComplexSpace k) (X : ComplexSpace r) (z : ℂ) :
    mkArgC ω X z (Fin.last (k + r)) = z := by
  rw [← natAdd_zero_eq_last (k + r), mkArgC, Fin.append_right]

private theorem sub_ord {k r : ℕ} (ω : ComplexSpace k) (ζ : ℂ)
    (w : ComplexSpace (k + r + 1)) (j : Fin k) :
    (w - mkArgC ω (0 : ComplexSpace r) ζ) (Fin.castAdd 1 (Fin.castAdd r j)) =
      (argOrdC w - ω) j := by
  simp only [Pi.sub_apply, argOrdC, mkArgC_ord]

private theorem sub_prof {k r : ℕ} (ω : ComplexSpace k) (ζ : ℂ)
    (w : ComplexSpace (k + r + 1)) (j : Fin r) :
    (w - mkArgC ω (0 : ComplexSpace r) ζ) (Fin.castAdd 1 (Fin.natAdd k j)) =
      argProfC w j := by
  rw [Pi.sub_apply, mkArgC_prof, argProfC, Pi.zero_apply, sub_zero]

private theorem sub_state {k r : ℕ} (ω : ComplexSpace k) (ζ : ℂ)
    (w : ComplexSpace (k + r + 1)) :
    (w - mkArgC ω (0 : ComplexSpace r) ζ) (Fin.last (k + r)) =
      w (Fin.last (k + r)) - ζ := by
  rw [Pi.sub_apply, mkArgC_state]

/-- The admitted polydisc is the sup-norm ball around `(ω, 0, ζ)`. -/
private theorem polyC_eq_ball {k r : ℕ} (ω : ComplexSpace k) (ζ : ℂ) {s : ℝ} (hs : 0 < s) :
    polyC (k := k) (r := r) ω ζ s = ball (mkArgC ω (0 : ComplexSpace r) ζ) s := by
  ext w
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hs]
  simp only [polyC, Set.mem_ofPred_eq]
  constructor
  · intro ⟨hOrd, hProf, hState⟩ i
    refine Fin.addCases ?_ ?_ i
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro a
        rw [sub_ord]
        exact (pi_norm_lt_iff hs).1 hOrd a
      · intro b
        rw [sub_prof]
        exact (pi_norm_lt_iff hs).1 hProf b
    · intro j
      have hj : j = 0 := by
        ext
        exact Nat.lt_one_iff.mp j.isLt
      subst hj
      rw [natAdd_zero_eq_last, sub_state]
      exact hState
  · intro hcoord
    refine ⟨?_, ?_, ?_⟩
    · rw [pi_norm_lt_iff hs]
      intro j
      rw [← sub_ord]
      exact hcoord _
    · rw [pi_norm_lt_iff hs]
      intro j
      rw [← sub_prof]
      exact hcoord _
    · rw [← sub_state]
      exact hcoord _

private theorem cauchy_two_scale (B ρ : ℝ) :
    16 * B / (ρ / 2) ^ 2 = 64 * B / ρ ^ 2 := by
  rw [show (ρ / 2) ^ 2 = ρ ^ 2 / 4 by ring]
  rw [div_div_eq_mul_div]
  ring

private theorem stateDeriv_eq_coordDeriv {k r : ℕ} {F : ComplexSpace (k + r + 1) → ℂ}
    {w : ComplexSpace (k + r + 1)} (hF : DifferentiableAt ℂ F w) :
    stateDeriv F w = coordDeriv (Fin.last (k + r)) F w := by
  rw [stateDeriv_eq_fderiv hF]
  rfl

private theorem complexProfileJet_two_last {n : ℕ} (i : Fin n) (F : ComplexSpace n → ℂ) :
    complexProfileJet [i, i] F = coordDeriv i (coordDeriv i F) := by
  rw [complexProfileJet_cons, complexProfileJet_cons]
  rfl

/-- Cauchy bound for the second state derivative on three quarters of the
admitted polydisc. -/
theorem stateDeriv_two_bound {k r : ℕ} (E : BoundedAnalyticField (k + r + 1)) (ω₀ : Space k)
    (ζ₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hpoly : polyC (complexify ω₀) (ζ₀ : ℂ) ρ ⊆ E.domain)
    {w : ComplexSpace (k + r + 1)} (hw : w ∈ polyC (complexify ω₀) (ζ₀ : ℂ) (3 * ρ / 4)) :
    ‖stateDeriv (stateDeriv E.value) w‖ ≤ 64 * E.bound / ρ ^ 2 := by
  set C : ComplexSpace (k + r + 1) :=
    mkArgC (complexify ω₀) (0 : ComplexSpace r) (ζ₀ : ℂ)
  have hρ4 : 0 < 3 * ρ / 4 := by positivity
  have hhalf : 0 < ρ / 2 := by positivity
  have hpoly_ball : polyC (complexify ω₀) (ζ₀ : ℂ) ρ = ball C ρ :=
    polyC_eq_ball (complexify ω₀) (ζ₀ : ℂ) hρ
  have hsmall_ball : polyC (complexify ω₀) (ζ₀ : ℂ) (3 * ρ / 4) = ball C (3 * ρ / 4) :=
    polyC_eq_ball (complexify ω₀) (ζ₀ : ℂ) hρ4
  have hdom : ball C ρ ⊆ E.domain := by
    rw [← hpoly_ball]
    exact hpoly
  have hwball : w ∈ ball C (3 * ρ / 4) := by
    rw [← hsmall_ball]
    exact hw
  have htwo : 2 * (ρ / 2) = ρ := by ring
  have hthree : 3 * (ρ / 2) / 2 = 3 * ρ / 4 := by ring
  have hdomR : ball C (2 * (ρ / 2)) ⊆ E.domain := by
    rw [htwo]
    exact hdom
  have hwR : w ∈ ball C (3 * (ρ / 2) / 2) := by
    rw [hthree]
    exact hwball
  have hjet :=
    complex_jet_two_le (E := E) (C := C) (R := ρ / 2) hhalf hdomR hwR
      (Fin.last (k + r)) (Fin.last (k + r))
  have hw_dom : w ∈ E.domain := hdom (ball_subset_ball (by linarith) hwball)
  have hEq : stateDeriv E.value =ᶠ[𝓝 w] coordDeriv (Fin.last (k + r)) E.value := by
    filter_upwards [E.domain_open.mem_nhds hw_dom] with y hy
    exact stateDeriv_eq_coordDeriv ((E.analytic y hy).differentiableAt)
  have hcoord : AnalyticOnNhd ℂ (coordDeriv (Fin.last (k + r)) E.value) E.domain :=
    analyticOnNhd_coordDeriv E.analytic (Fin.last (k + r))
  have hdiffC : DifferentiableAt ℂ (coordDeriv (Fin.last (k + r)) E.value) w :=
    (hcoord w hw_dom).differentiableAt
  have hdiffS : DifferentiableAt ℂ (stateDeriv E.value) w :=
    (hEq.differentiableAt_iff).mpr hdiffC
  have hident : stateDeriv (stateDeriv E.value) w =
      complexProfileJet [Fin.last (k + r), Fin.last (k + r)] E.value w := by
    rw [stateDeriv_eq_coordDeriv hdiffS, coordDeriv, hEq.fderiv_eq, ← coordDeriv]
    exact congrFun (complexProfileJet_two_last (Fin.last (k + r)) E.value).symm w
  rw [hident]
  calc ‖complexProfileJet [Fin.last (k + r), Fin.last (k + r)] E.value w‖
      ≤ 16 * E.bound / (ρ / 2) ^ 2 := hjet
    _ = 64 * E.bound / ρ ^ 2 := cauchy_two_scale E.bound ρ

end Hilbert16.BoxKernels
