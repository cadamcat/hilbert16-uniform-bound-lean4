import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
/-! # Leading derivative mass for exact triangular paths -/

noncomputable section

namespace Hilbert16.PackageProofs.BackgroundSensitivity

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The derivative of a triangular relation on the real path. -/
theorem rate_eq_of_dependent (P : FreePath F) {i : Fin m} (hi : i ∉ Set.range F.freeNode)
    {u : ℝ} (hu : P.start < u) :
    P.rate i u = ∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) +
      deriv (fun v => P.referenceBackground v i) u := by
  have hdl : ∀ l, Differentiable ℝ (P.referenceLog l) := fun l =>
    (P.referenceLog_smooth l).differentiable (by simp)
  have hb : Differentiable ℝ (fun v => P.referenceBackground v i) :=
    (contDiff_pi.mp P.referenceBackground_smooth i).differentiable (by simp)
  have heq : P.referenceLog i =ᶠ[𝓝 u]
      (fun v => ∑ l, (F.coefficient i l) * Real.exp (P.referenceLog l v) +
        P.referenceBackground v i) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact P.dependent_agreement i v hv hi
  have hder : HasDerivAt
      (fun v => ∑ l, (F.coefficient i l) * Real.exp (P.referenceLog l v) +
        P.referenceBackground v i)
      (∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) +
        deriv (fun v => P.referenceBackground v i) u) u := by
    refine (HasDerivAt.fun_sum fun l _ => ?_).add (hb u).hasDerivAt
    exact ((hdl l u).hasDerivAt.exp).const_mul _
  unfold FreePath.rate
  rw [heq.deriv_eq, hder.deriv]
  rfl

/-- The leading positive derivative estimate. -/
theorem leading_derivative_estimate {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
    {N : ℕ} {width start : ℝ} (E : PathEstimates P D N width start) {M : ℝ}
    (hM : ∀ i u, start < u → |deriv (fun v => P.referenceBackground v i) u| ≤ M)
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ u in atTop,
      ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u) ≤
        K * P.rate i u := by
  obtain ⟨j₀, -, hc, hzero⟩ := F.leading i hi
  set c := F.coefficient i j₀ with hcdef
  set S := ∑ l, |F.coefficient i l| with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hcS : c ≤ S := by
    have := Finset.single_le_sum (f := fun l => |F.coefficient i l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j₀)
    exact ((abs_of_pos hc).symm).le.trans this
  set ε := c / (2 * (S + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεS : S * ε ≤ c / 2 := by
    have e : S * ε = c / 2 * (S / (S + 1)) := by rw [hεdef]; field_simp
    have : S / (S + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    rw [e]; nlinarith
  have hε1 : ε ≤ 1 := by rw [hεdef, div_le_one (by positivity)]; linarith
  refine ⟨4 * S / c, by positivity, ?_⟩
  have hgap : ∀ᶠ u in atTop, ∀ l, j₀ < l →
      Real.exp (P.referenceLog l u) ≤ ε * Real.exp (P.referenceLog j₀ u) := by
    rw [eventually_all]
    intro l
    by_cases hl : j₀ < l
    · filter_upwards [(E.gap_diverges j₀ l hl).eventually_ge_atTop (Real.log (1 / ε))]
        with u hu _
      have h1 : Real.exp (P.referenceLog l u - P.referenceLog j₀ u) ≤ ε := by
        calc Real.exp (P.referenceLog l u - P.referenceLog j₀ u)
            ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith)
          _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
      calc Real.exp (P.referenceLog l u)
          = Real.exp (P.referenceLog l u - P.referenceLog j₀ u) *
              Real.exp (P.referenceLog j₀ u) := by rw [← Real.exp_add]; ring_nf
        _ ≤ ε * Real.exp (P.referenceLog j₀ u) := by gcongr
    · exact Filter.Eventually.of_forall (fun u h => absurd h hl)
  filter_upwards [hgap, (E.rate_diverges j₀).eventually_ge_atTop (4 * M / c),
    eventually_gt_atTop start, eventually_gt_atTop P.start] with u hgu hAu hus hPs
  have hpos := fun l => E.positive l u hus
  set A := Real.exp (P.referenceLog j₀ u) * P.rate j₀ u with hAdef
  have hA0 : 0 < A := mul_pos (Real.exp_pos _) (hpos j₀).2
  have hAge : 4 * M / c ≤ A := by
    have : P.rate j₀ u ≤ A :=
      le_mul_of_one_le_left (hpos j₀).2.le (Real.one_le_exp (by linarith [(hpos j₀).1]))
    linarith
  have hterm : ∀ l, l ≠ j₀ → F.coefficient i l ≠ 0 →
      Real.exp (P.referenceLog l u) * P.rate l u ≤ ε * A := by
    intro l hl hcl
    have hjl : j₀ < l := by
      rcases lt_or_gt_of_ne hl with h | h
      · exact absurd (hzero l h) hcl
      · exact h
    have h1 := hgu l hjl
    have hr := E.rate_order j₀ l u hjl hus
    have hl0 := (hpos l).2
    calc Real.exp (P.referenceLog l u) * P.rate l u
        ≤ (ε * Real.exp (P.referenceLog j₀ u)) * P.rate j₀ u := by gcongr
      _ = ε * A := by rw [hAdef]; ring
  have hupper : ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u) ≤
      S * A := by
    rw [hSdef, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    by_cases hcl : F.coefficient i l = 0
    · simp [hcl]
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      by_cases hl : l = j₀
      · rw [hl]
      · exact (hterm l hl hcl).trans (by nlinarith)
  have hlower : c * A / 4 ≤ P.rate i u := by
    rw [rate_eq_of_dependent P hi hPs]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun l => F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u))
      (Finset.mem_univ j₀)
    have hrest : -(S * (ε * A)) ≤ ∑ l ∈ Finset.univ.erase j₀,
        F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) := by
      have h1 : -(S * (ε * A)) ≤
          ∑ l ∈ Finset.univ.erase j₀, -(|F.coefficient i l| * (ε * A)) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
        apply neg_le_neg
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      refine h1.trans (Finset.sum_le_sum fun l hl => ?_)
      have hl' := Finset.ne_of_mem_erase hl
      by_cases hcl : F.coefficient i l = 0
      · simp [hcl]
      · have h2 := hterm l hl' hcl
        have h3 : 0 ≤ Real.exp (P.referenceLog l u) * P.rate l u :=
          mul_nonneg (Real.exp_pos _).le (hpos l).2.le
        have h4 := neg_abs_le (F.coefficient i l)
        have h5 := abs_nonneg (F.coefficient i l)
        nlinarith
    have hb := (abs_le.mp (hM i u hus)).1
    have f1 : S * (ε * A) ≤ c * A / 2 := by
      have := mul_le_mul_of_nonneg_right hεS hA0.le
      nlinarith
    have f2 : M ≤ c * A / 4 := by
      rw [div_le_iff₀ hc] at hAge; linarith
    have hsum_eq : ∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) =
        c * A + ∑ l ∈ Finset.univ.erase j₀,
          F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) := by
      rw [← hsplit]
    rw [hsum_eq]
    linarith
  calc ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u)
      ≤ S * A := hupper
    _ ≤ 4 * S / c * P.rate i u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith

end Hilbert16.PackageProofs.BackgroundSensitivity
