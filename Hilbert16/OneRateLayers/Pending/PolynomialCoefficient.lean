import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.SeriesCoefficient
/-!
# Taylor coefficients of polynomial functions
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/- Proof sketch. Apply `multiTaylorCoefficient_eq_of_hasSum` with `ρ = 1` and `b α = P.coeff (Finsupp.equivFunOnFinite.symm α)`. Analyticity: polynomial evaluation is a finite sum of products of coordinates (`MvPolynomial.eval_eq`, `AnalyticAt` closed under `+`, `*`, `pow`, constants and the coordinate CLMs; or `ContDiff`/`Differentiable` and `analyticOnNhd_of_differentiableOn_complexSpace` in `AdditivePrimitives/Holomorphy`). Expansion: `b` vanishes outside the finite set `P.support.image Finsupp.equivFunOnFinite` (`MvPolynomial.mem_support_iff`), so `hasSum_sum_of_ne_finset_zero` reduces to `MvPolynomial.eval_eq` (`∑ s ∈ P.support, coeff s * ∏ i, X i ^ s i`), reindexed by `Finsupp.equivFunOnFinite` (`Finset.sum_image` with injectivity). -/
/-- The Taylor coefficients of a polynomial function are its coefficients. -/
theorem multiTaylorCoefficient_eval {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (α : Fin m → ℕ) :
    multiTaylorCoefficient (fun X : ComplexSpace m => MvPolynomial.eval X P) α =
      P.coeff (Finsupp.equivFunOnFinite.symm α) := by
  classical
  let e : (Fin m →₀ ℕ) ≃ (Fin m → ℕ) := Finsupp.equivFunOnFinite
  let b : (Fin m → ℕ) → ℂ := fun β => P.coeff (e.symm β)
  have hf : AnalyticOnNhd ℂ (fun X : ComplexSpace m => MvPolynomial.eval X P)
      (Metric.ball 0 1) := by
    intro X hX
    have hcoord : ∀ i : Fin m, AnalyticAt ℂ (fun Y : ComplexSpace m => Y i) X := by
      have hid : AnalyticAt ℂ (fun Y : ComplexSpace m => Y) X := analyticAt_id
      have hpi : AnalyticAt ℂ (fun Y : ComplexSpace m => fun i : Fin m => Y i) X := by
        simpa using hid
      exact analyticAt_pi_iff.mp hpi
    apply P.induction_on
    · intro a
      simpa only [MvPolynomial.eval_C] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace m => a) X)
    · intro p q hp hq
      simp_rw [map_add]
      exact hp.add hq
    · intro p i hp
      simp_rw [map_mul, MvPolynomial.eval_X]
      exact hp.mul (hcoord i)
  have hb : ∀ X : ComplexSpace m, ‖X‖ < 1 →
      HasSum (fun β => b β * fastMonomial X β) (MvPolynomial.eval X P) := by
    intro X hX
    let s : Finset (Fin m → ℕ) := P.support.image e
    have hzero : ∀ β, β ∉ s → b β * fastMonomial X β = 0 := by
      intro β hβ
      have hcoeff : P.coeff (e.symm β) = 0 := by
        by_contra hcoeff
        apply hβ
        change β ∉ P.support.image e at hβ
        exact Finset.mem_image.mpr
          ⟨e.symm β, MvPolynomial.mem_support_iff.mpr hcoeff, e.apply_symm_apply β⟩
      simp [b, hcoeff]
    have hsum : HasSum (fun β => b β * fastMonomial X β)
        (∑ β ∈ s, b β * fastMonomial X β) :=
      hasSum_sum_of_ne_finset_zero hzero
    have heval : (∑ β ∈ s, b β * fastMonomial X β) = MvPolynomial.eval X P := by
      dsimp [s]
      rw [Finset.sum_image e.injective.injOn, MvPolynomial.eval_eq']
      simp [b, e, fastMonomial]
    rw [heval] at hsum
    exact hsum
  have hcoeff := multiTaylorCoefficient_eq_of_hasSum
    (ρ := (1 : ℝ)) (f := fun X : ComplexSpace m => MvPolynomial.eval X P)
    (by norm_num) hf hb
  simpa [b, e] using congrFun hcoeff α

end Hilbert16.OneRateLayers
