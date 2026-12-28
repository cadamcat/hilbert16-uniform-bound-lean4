import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.OneRateLayers.NormalResidualDefs
/-!
# Uniqueness of multi-index power series
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/- Proof sketch. Induction on `m`. For `m = 0` the index type is `Unique` and `fastMonomial X default = 1`, so `HasSum.unique` gives `d default = 0`. Step: reindex `Fin (m + 1) → ℕ` by `Fin.consEquiv`/`Equiv.piFinSucc` as `ℕ × (Fin m → ℕ)`; for `X = Fin.cons z X'` the monomial is `z ^ k * fastMonomial X' α'` (`Fin.prod_univ_succ`). Summable in `ℂ` implies summable norms (`summable_norm_iff`, finite dimension over `ℝ`), so `HasSum.prod_fiberwise`/`HasSum.sigma` gives `HasSum (fun k => g k X' * z ^ k) 0` with `g k X' = ∑' α', d (cons k α') * fastMonomial X' α'` for `‖z‖ < ρ`, `‖X'‖ < ρ` (sup norm). A one-variable power series vanishing on a disk has zero coefficients (`HasFPowerSeriesAt.eq_zero` for `FormalMultilinearSeries.ofScalars`, or divide by `z` and let `z → 0` inductively). So `g k X' = 0` on the ball, and the induction hypothesis gives `d (cons k ·) = 0`. -/
private def complexCons {n : ℕ} (z : ℂ) (X : ComplexSpace n) : ComplexSpace (n + 1) :=
  Fin.cons (α := fun _ : Fin (n + 1) => ℂ) z X

private lemma fastMonomial_complexCons {n : ℕ} (z : ℂ) (X : ComplexSpace n)
    (k : ℕ) (β : Fin n → ℕ) :
    fastMonomial (complexCons z X) (Fin.cons k β) = z ^ k * fastMonomial X β := by
  simp [fastMonomial, complexCons, Fin.prod_univ_succ]

private lemma norm_cons_lt {n : ℕ} (z : ℂ) (X : ComplexSpace n) {ρ : ℝ}
    (hz : ‖z‖ < ρ) (hX : ‖X‖ < ρ) : ‖complexCons z X‖ < ρ := by
  apply lt_of_le_of_lt ?_ (max_lt_iff.mpr ⟨hz, hX⟩)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  cases i using Fin.cases with
  | zero => simpa [complexCons] using (le_max_left ‖z‖ ‖X‖)
  | succ j =>
      simpa [complexCons] using (le_trans (norm_le_pi_norm X j) (le_max_right ‖z‖ ‖X‖))

private lemma scalarPowerSeries_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {c : ℕ → ℂ}
    (hc : ∀ z : ℂ, ‖z‖ < ρ → HasSum (fun k => c k * z ^ k) 0) : c = 0 := by
  let r : NNReal := ⟨ρ / 2, by linarith [hρ]⟩
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrpos : 0 < r := by
    change 0 < ρ / 2
    linarith [hρ]
  have hrlt : (r : ℝ) < ρ := by
    change ρ / 2 < ρ
    linarith
  have hnormr : ‖(r : ℂ)‖ = (r : ℝ) := by
    simp [Complex.norm_real, Real.norm_of_nonneg r.property]
  have hseriesAtR : HasSum (fun k => c k * (r : ℂ) ^ k) 0 :=
    hc (r : ℂ) (by rw [hnormr]; exact hrlt)
  have hsumNorm : Summable (fun k => ‖c k‖ * (r : ℝ) ^ k) := by
    have hs := summable_norm_iff.mpr hseriesAtR.summable
    convert hs using 1
    ext k
    simp [norm_mul, norm_pow, hnormr]
  have hradius : ENNReal.ofNNReal r ≤ p.radius :=
    p.le_radius_of_summable (by
      simpa [p, FormalMultilinearSeries.ofScalars_norm] using hsumNorm)
  have hp : HasFPowerSeriesAt (fun _ : ℂ => 0) p 0 := by
    refine ⟨ENNReal.ofNNReal r, ?_⟩
    refine ⟨hradius, ENNReal.coe_pos.mpr hrpos, ?_⟩
    intro z hz
    have hzR : ENNReal.ofNNReal ‖z‖₊ < ENNReal.ofNNReal r := by
      simpa only [mem_eball_zero_iff, enorm_eq_nnnorm] using hz
    have hzreal : ‖z‖ < (r : ℝ) := by exact_mod_cast hzR
    have hzρ : ‖z‖ < ρ := hzreal.trans hrlt
    have hsum := hc z hzρ
    convert hsum using 1
    ext k
    simp [p, FormalMultilinearSeries.ofScalars_apply_eq]
    ring
  have hpzero := HasFPowerSeriesAt.eq_zero hp
  funext k
  have hk := congrFun hpzero k
  exact (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := c) k).1 hk

set_option maxHeartbeats 1000000 in
/-- A multi-index power series that sums to zero on a ball about the origin has zero coefficients. -/
theorem multiIndexSeries_eq_zero {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {d : (Fin m → ℕ) → ℂ}
    (hd : ∀ X : ComplexSpace m, ‖X‖ < ρ → HasSum (fun α => d α * fastMonomial X α) 0) :
    d = 0 := by
  classical
  induction m generalizing ρ with
  | zero =>
      funext α
      have hnorm0 : ‖(0 : ComplexSpace 0)‖ = 0 := by
        simp [Pi.norm_def']
      have h0 : ‖(0 : ComplexSpace 0)‖ < ρ := by rw [hnorm0]; exact hρ
      have hzero := (hd (0 : ComplexSpace 0) h0).tsum_eq
      rw [tsum_eq_single α (by
        intro β hβα
        exact False.elim (hβα (Subsingleton.elim β α)))] at hzero
      simpa [fastMonomial] using hzero
  | succ n ih =>
      let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
      let g : ComplexSpace n → ℕ → ℂ := fun X k =>
        ∑' β, d (Fin.cons k β) * fastMonomial X β
      let z₀ : ℂ := (ρ / 2 : ℝ)
      have hz₀ : ‖z₀‖ < ρ := by
        change ‖((ρ / 2 : ℝ) : ℂ)‖ < ρ
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hρ])]
        linarith
      have hsliceSummable : ∀ X : ComplexSpace n, ‖X‖ < ρ → ∀ k : ℕ,
          Summable (fun β => d (Fin.cons k β) * fastMonomial X β) := by
        intro X hX k
        have hfull := hd (complexCons z₀ X) (norm_cons_lt z₀ X hz₀ hX)
        let f : (Fin (n + 1) → ℕ) → ℂ := fun α =>
          d α * fastMonomial (complexCons z₀ X) α
        have hf : Summable f := hfull.summable
        have hpair : Summable (fun p : ℕ × (Fin n → ℕ) => f (e p)) :=
          hf.comp_injective e.injective
        have hinj : Function.Injective (fun β : Fin n → ℕ => (k, β)) := by
          intro β γ h
          exact congrArg Prod.snd h
        have hfiber := hpair.comp_injective hinj
        have hfiber' : Summable (fun β : Fin n → ℕ =>
            (d (Fin.cons k β) * fastMonomial X β) * z₀ ^ k) := by
          convert hfiber using 1
          ext β
          dsimp [f, e, Fin.consEquiv]
          rw [fastMonomial_complexCons]
          ring
        have hz₀pow : z₀ ^ k ≠ 0 := pow_ne_zero _ (by
          dsimp [z₀]
          exact Complex.ofReal_ne_zero.mpr (by linarith [hρ]))
        simpa [mul_assoc, hz₀pow] using hfiber'.mul_right ((z₀ ^ k)⁻¹)
      have hgzero : ∀ X : ComplexSpace n, ‖X‖ < ρ → ∀ k, g X k = 0 := by
        intro X hX
        have hfun : (fun k : ℕ => g X k) = 0 := by
          apply scalarPowerSeries_eq_zero hρ
          intro z hz
          let f : (Fin (n + 1) → ℕ) → ℂ := fun α =>
            d α * fastMonomial (complexCons z X) α
          have hfull : HasSum f 0 := hd (complexCons z X) (norm_cons_lt z X hz hX)
          have hpair : HasSum (fun p : ℕ × (Fin n → ℕ) => f (e p)) 0 :=
            e.hasSum_iff.mpr hfull
          have hpair' : HasSum (fun p : ℕ × (Fin n → ℕ) =>
              (d (Fin.cons p.1 p.2) * fastMonomial X p.2) * z ^ p.1) 0 := by
            convert hpair using 1
            ext p
            dsimp [f, e, Fin.consEquiv]
            rw [fastMonomial_complexCons]
            ring
          have hsum : HasSum (fun k : ℕ => g X k * z ^ k) 0 := by
            refine hpair'.prod_fiberwise ?_
            intro k
            simpa [g, mul_assoc] using (hsliceSummable X hX k).hasSum.mul_right (z ^ k)
          exact hsum
        intro k
        exact congrFun hfun k
      have htail : ∀ k : ℕ, (fun β : Fin n → ℕ => d (Fin.cons k β)) = 0 := by
        intro k
        apply ih hρ
        intro X hX
        have hsum := (hsliceSummable X hX k).hasSum
        simpa [g, hgzero X hX k] using hsum
      funext α
      have hα : Fin.cons (α 0) (Fin.tail α) = α := Fin.cons_self_tail α
      rw [← hα]
      exact congrFun (htail (α 0)) (Fin.tail α)

end Hilbert16.OneRateLayers
