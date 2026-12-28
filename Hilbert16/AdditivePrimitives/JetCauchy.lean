import Mathlib.Analysis.Complex.Liouville
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.ResonanceInverse
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
/-!
# Cauchy estimates for coordinate jets

If an analytic function is bounded by `M` on a closed polydisc of radius `δ`
(a closed ball for the sup norm), its jet along a word of length `n` at the
center is bounded by `M (n / δ)^n`. The proof shrinks the polydisc by `δ / n`
for each derivative and applies the one-variable Cauchy estimate on a circle
in the corresponding coordinate direction.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m : ℕ} {U : Set (ComplexSpace m)}

private theorem deriv_affine_comp {G : ComplexSpace m → ℂ} {y : ComplexSpace m}
    {v : ComplexSpace m} (hG : DifferentiableAt ℂ G y) :
    deriv (fun ζ : ℂ => G (y + ζ • v)) 0 = fderiv ℂ G y v := by
  let L : ℂ → ComplexSpace m := fun ζ => y + ζ • v
  have hL : HasDerivAt L v 0 := by
    dsimp [L]
    simpa [add_comm] using ((hasDerivAt_id (0 : ℂ)).smul_const v).add_const y
  have hG' : HasFDerivAt G (fderiv ℂ G y) (L 0) := by
    simpa [L] using hG.hasFDerivAt
  have hcomp := HasFDerivAt.comp (x := (0 : ℂ)) hG' hL.hasFDerivAt
  calc
    deriv (fun ζ : ℂ => G (y + ζ • v)) 0 = deriv (G ∘ L) 0 := rfl
    _ = fderiv ℂ G y v := by
      rw [hcomp.hasDerivAt.deriv]
      simp

/-- Cauchy estimate for jets on polydiscs. -/
theorem norm_complexProfileJet_le {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z : ComplexSpace m} {δ M : ℝ} (hδ : 0 < δ) (hball : Metric.closedBall z δ ⊆ U)
    (hM : ∀ y ∈ Metric.closedBall z δ, ‖f y‖ ≤ M) (word : List (Fin m)) :
    ‖Elimination.complexProfileJet word f z‖ ≤ M * ((word.length : ℝ) / δ) ^ word.length := by
  cases word with
  | nil =>
      have hcenter : z ∈ Metric.closedBall z δ := by
        rw [Metric.mem_closedBall, dist_self]
        exact le_of_lt hδ
      simpa [Elimination.complexProfileJet] using hM z hcenter
  | cons i tail =>
      let n : ℕ := tail.length + 1
      let nr : ℝ := n
      let ε : ℝ := δ / nr
      have hn : 0 < n := by dsimp [n]; omega
      have hnr : 0 < nr := by dsimp [nr]; exact_mod_cast hn
      have hε : 0 < ε := div_pos hδ hnr
      have hbound : ∀ w : List (Fin m), w.length ≤ n → ∀ y : ComplexSpace m,
          dist y z ≤ δ - (w.length : ℝ) * ε →
          ‖Elimination.complexProfileJet w f y‖ ≤ M * (nr / δ) ^ w.length := by
        intro w
        induction w with
        | nil =>
            intro _ y hy
            have hy' : dist y z ≤ δ := by simpa using hy
            have hyball : y ∈ Metric.closedBall z δ := Metric.mem_closedBall.mpr hy'
            simpa [Elimination.complexProfileJet] using hM y hyball
        | cons j w ih =>
            intro hw y hy
            have hlen : w.length + 1 ≤ n := by simpa using hw
            have htail : w.length ≤ n := Nat.le_of_succ_le hlen
            have hy' : dist y z ≤ δ - ((w.length : ℝ) + 1) * ε := by
              simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hy
            have hlen_nonneg : 0 ≤ (w.length : ℝ) := Nat.cast_nonneg _
            have hmove (ζ : ℂ) (hζ : ‖ζ‖ ≤ ε) :
                dist (y + ζ • Pi.single j (1 : ℂ)) z ≤ δ - (w.length : ℝ) * ε := by
              have heq : (y + ζ • Pi.single j (1 : ℂ)) - z =
                  (y - z) + ζ • Pi.single j (1 : ℂ) := by abel
              rw [dist_eq_norm, heq]
              calc
                ‖(y - z) + ζ • Pi.single j (1 : ℂ)‖ ≤
                    ‖y - z‖ + ‖ζ • Pi.single j (1 : ℂ)‖ := norm_add_le _ _
                _ = dist y z + ‖ζ‖ := by simp [dist_eq_norm, norm_smul, Pi.norm_single]
                _ ≤ (δ - ((w.length : ℝ) + 1) * ε) + ε := add_le_add hy' hζ
                _ = δ - (w.length : ℝ) * ε := by ring
            have hmoveδ (ζ : ℂ) (hζ : ‖ζ‖ ≤ ε) :
                dist (y + ζ • Pi.single j (1 : ℂ)) z ≤ δ := by
              exact (hmove ζ hζ).trans (sub_le_self _ (mul_nonneg hlen_nonneg hε.le))
            have hyδ : dist y z ≤ δ := by
              have hnonneg : 0 ≤ ((w.length : ℝ) + 1) * ε :=
                mul_nonneg (add_nonneg (Nat.cast_nonneg w.length) zero_le_one) hε.le
              exact hy'.trans (sub_le_self _ hnonneg)
            have hyU : y ∈ U := hball (Metric.mem_closedBall.mpr hyδ)
            let G : ComplexSpace m → ℂ := Elimination.complexProfileJet w f
            let L : ℂ → ComplexSpace m := fun ζ => y + ζ • Pi.single j (1 : ℂ)
            let g : ℂ → ℂ := fun ζ => G (L ζ)
            have hGanalytic : AnalyticOnNhd ℂ G U := by
              simpa [G] using analyticOnNhd_jet hf w
            have hGdiff : DifferentiableOn ℂ G U := hGanalytic.differentiableOn
            have hLdiff : Differentiable ℂ L := by
              simpa [L, add_comm] using
                (differentiable_id.smul_const (Pi.single j (1 : ℂ))).add_const y
            have hclosure : closure (Metric.ball (0 : ℂ) ε) ⊆ Metric.closedBall 0 ε :=
              closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
            have hmaps : Set.MapsTo L (closure (Metric.ball (0 : ℂ) ε)) U := by
              intro ζ hζ
              have hζball : ζ ∈ Metric.closedBall 0 ε := hclosure hζ
              have hζnorm : ‖ζ‖ ≤ ε := by
                simpa [Metric.mem_closedBall, dist_eq_norm] using hζball
              exact hball (Metric.mem_closedBall.mpr (hmoveδ ζ hζnorm))
            have hcomp : DifferentiableOn ℂ (G ∘ L)
                (closure (Metric.ball (0 : ℂ) ε)) :=
              hGdiff.comp hLdiff.differentiableOn hmaps
            have hdisc : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) ε) := by
              change DiffContOnCl ℂ (G ∘ L) (Metric.ball (0 : ℂ) ε)
              exact hcomp.diffContOnCl
            have hC : ∀ ζ ∈ Metric.sphere (0 : ℂ) ε,
                ‖g ζ‖ ≤ M * (nr / δ) ^ w.length := by
              intro ζ hζ
              have hζnorm : ‖ζ‖ ≤ ε := by
                have hζ' : dist ζ 0 = ε := Metric.mem_sphere.mp hζ
                simpa [dist_eq_norm] using hζ'.le
              have hsmall := hmove ζ hζnorm
              simpa [g, G, L] using ih htail _ hsmall
            have hderivBound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
              hε hdisc hC
            have hderivId :
                deriv g 0 = fderiv ℂ G y (Pi.single j (1 : ℂ)) := by
              simpa [g, G, L] using
                deriv_affine_comp (G := G) (y := y)
                  (v := Pi.single j (1 : ℂ)) ((hGanalytic y hyU).differentiableAt)
            have hrecip : ε⁻¹ = nr / δ := by
              dsimp [ε]
              field_simp [hδ.ne', hnr.ne']
            calc
              ‖Elimination.complexProfileJet (j :: w) f y‖ = ‖deriv g 0‖ := by
                rw [complexProfileJet_cons, coordDeriv, ← hderivId]
              _ ≤ (M * (nr / δ) ^ w.length) / ε := hderivBound
              _ = M * (nr / δ) ^ (w.length + 1) := by
                rw [div_eq_mul_inv, hrecip, pow_succ]
                ring
      have hlen_real : ((i :: tail).length : ℝ) = nr := by simp [n, nr]
      have hprod : nr * ε = δ := by
        change nr * (δ / nr) = δ
        exact mul_div_cancel₀ δ hnr.ne'
      have hcenter : dist z z ≤ δ - ((i :: tail).length : ℝ) * ε := by
        rw [dist_self, hlen_real, hprod]
        linarith [hδ]
      have hfinal := hbound (i :: tail) (by simp [n]) z hcenter
      simpa [n, nr] using hfinal

end Hilbert16.AdditivePrimitives
