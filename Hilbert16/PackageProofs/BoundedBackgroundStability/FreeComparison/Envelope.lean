import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Iterate
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedBackgroundStability.Basic
/-! # Finite exponential envelopes for triangular background variations -/

noncomputable section

namespace Hilbert16.PackageProofs.BoundedBackgroundStability.FreeComparison

open Hilbert16.Blueprint Set Filter
open scoped Topology

private theorem self_le_exp (x : ℝ) : x ≤ Real.exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

private theorem exp_iterate_mono_count (x : ℝ) {a b : ℕ} (hab : a ≤ b) :
    (Real.exp^[a]) x ≤ (Real.exp^[b]) x :=
  (Real.exp_monotone.monotone_iterate_of_le_map (self_le_exp x)) hab

private theorem tendsto_exp_iterate {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (N : ℕ) :
    Tendsto (fun q => (Real.exp^[N]) (x q)) atTop atTop := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    simpa only [Function.iterate_succ_apply', Function.comp_def] using
      Real.tendsto_exp_atTop.comp ih

private theorem eventually_affine_le_exp {ι : Type*} {l : Filter ι} {x : ι → ℝ}
    (hx : Tendsto x l atTop) (C M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ t in l, C * x t + M ≤ Real.exp (x t) := by
  have hexp : Tendsto (fun t => Real.exp (x t) / x t) l atTop := by
    simpa only [Function.comp_def, pow_one] using (Real.tendsto_exp_div_pow_atTop 1).comp hx
  filter_upwards [hx.eventually_ge_atTop 1, hexp.eventually_ge_atTop (C + M)] with t ht he
  have hpos : 0 < x t := lt_of_lt_of_le zero_lt_one ht
  have hbound := (le_div_iff₀ hpos).mp he
  have hMbound : M ≤ M * x t := by nlinarith
  nlinarith

/-- Triangularity bounds every current scale by a fixed finite exponential
iterate of its original value, uniformly on the bounded background box.
Source: 02-flags.tex:223–229. -/
theorem exponential_envelope {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (Z : ℕ → Space m → Space m)
    (hpos : ∀ q b i, 0 < Z q b i)
    (hfree : ∀ q b l, Z q b (F.freeNode l) = A.scale q (F.freeNode l))
    (hdep : ∀ q b i, i ∉ Set.range F.freeNode →
      Real.log (Z q b i) = ∑ j, F.coefficient i j * Z q b j + b i)
    (M : ℝ) (hM : 0 ≤ M) (i : Fin m) :
    ∀ᶠ t : ℕ × Space m in boundedBackgroundFilter m M,
      Z t.1 t.2 i ≤ (Real.exp^[2 * (m - i.val)]) (A.scale t.1 i) := by
  classical
  have aux : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r →
      ∀ᶠ t : ℕ × Space m in boundedBackgroundFilter m M,
        Z t.1 t.2 i ≤ (Real.exp^[2 * r]) (A.scale t.1 i) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir
      by_cases hi : i ∈ Set.range F.freeNode
      · obtain ⟨l, rfl⟩ := hi
        apply Eventually.of_forall
        intro t
        rw [hfree]
        simpa only [Function.iterate_zero_apply] using
          exp_iterate_mono_count (A.scale t.1 (F.freeNode l)) (Nat.zero_le (2 * r))
      · have hr : 0 < r := by have hi := i.isLt; omega
        let X : ℕ × Space m → ℝ := fun t => (Real.exp^[2 * (r - 1)]) (A.scale t.1 i)
        have hX : Tendsto X (boundedBackgroundFilter m M) atTop :=
          (tendsto_exp_iterate (A.diverges i) (2 * (r - 1))).comp (background_time_tendsto m M)
        have htail : ∀ j : Fin m, ∀ᶠ t : ℕ × Space m in boundedBackgroundFilter m M,
            i < j → Z t.1 t.2 j ≤ X t := by
          intro j
          by_cases hij : i < j
          · have hsmaller : m - j.val < r := by have hj := j.isLt; omega
            have hbound := ih (m - j.val) hsmaller j rfl
            have horder : ∀ᶠ q in atTop, A.scale q j ≤ A.scale q i := by
              filter_upwards [(A.hierarchy i j hij).eventually
                (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with q hq
              exact ((div_lt_iff₀ (A.positive q i)).mp hq).le.trans_eq (one_mul _)
            filter_upwards [hbound, (background_time_tendsto m M).eventually horder]
              with t ht hord _
            exact (ht.trans ((Real.exp_monotone.iterate (2 * (m - j.val))) hord)).trans
              (exp_iterate_mono_count (A.scale t.1 i) (by omega))
          · exact Eventually.of_forall fun _ h => (hij h).elim
        let C : ℝ := ∑ j, |F.coefficient i j|
        have hlarge := eventually_affine_le_exp hX C M hM
        filter_upwards [Filter.eventually_all.mpr htail, background_box_eventually m M,
          hlarge] with t ht hb hlarge
        have hsum : (∑ j, F.coefficient i j * Z t.1 t.2 j) ≤ C * X t := by
          calc
            (∑ j, F.coefficient i j * Z t.1 t.2 j) ≤
                ∑ j, |F.coefficient i j| * X t := by
              apply Finset.sum_le_sum
              intro j _
              by_cases hij : i < j
              · exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hpos t.1 t.2 j).le).trans
                  (mul_le_mul_of_nonneg_left (ht j hij) (abs_nonneg _))
              · simp only [F.triangular i j (le_of_not_gt hij), abs_zero, zero_mul, le_refl]
            _ = C * X t := (Finset.sum_mul _ _ _).symm
        have hlog : Real.log (Z t.1 t.2 i) ≤ Real.exp (X t) := by
          rw [hdep t.1 t.2 i hi]
          exact (add_le_add hsum ((le_abs_self _).trans (hb i))).trans hlarge
        rw [show 2 * r = 2 + 2 * (r - 1) by omega, Function.iterate_add_apply]
        change Z t.1 t.2 i ≤ Real.exp (Real.exp (X t))
        calc
          Z t.1 t.2 i = Real.exp (Real.log (Z t.1 t.2 i)) :=
            (Real.exp_log (hpos t.1 t.2 i)).symm
          _ ≤ Real.exp (Real.exp (X t)) := Real.exp_le_exp.mpr hlog
  exact aux (m - i.val) i rfl

/-- Different selected height blocks separate every fixed exponential
iterate of a later original scale by a vanishing ratio.
Source: 02-flags.tex:223–230. -/
theorem different_height_iterate_ratio {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (hA : HeightSeparated A) (i j : Fin m)
    (hij : i < j) (hdifferent : ¬ SameHeight A i j) (N : ℕ) :
    Tendsto (fun q => (Real.exp^[N]) (A.scale q j) / A.scale q i) atTop (𝓝 0) := by
  rcases hA i j hij with hsame | hfar
  · exact (hdifferent hsame).elim
  let X : ℕ → ℝ := fun q => (Real.exp^[N]) (A.scale q j)
  have hX : Tendsto X atTop atTop := tendsto_exp_iterate (A.diverges j) N
  have hexp : Tendsto (fun q => Real.exp (X q) / X q) atTop atTop := by
    simpa only [Function.comp_def, pow_one] using (Real.tendsto_exp_div_pow_atTop 1).comp hX
  have hsmall : Tendsto (fun q => X q / Real.exp (X q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_atTop_zero.comp hexp
  have hdenom : ∀ᶠ q in atTop, Real.exp (X q) ≤ A.scale q i := by
    simpa only [X, Function.iterate_succ_apply'] using (hfar (N + 1)).mono (fun _ h => h.le)
  apply squeeze_zero' ?_ ?_ hsmall
  · filter_upwards [hX.eventually_ge_atTop 0] with q hq
    exact div_nonneg hq (A.positive q i).le
  · filter_upwards [hX.eventually_ge_atTop 0, hdenom] with q hq hd
    exact div_le_div_of_nonneg_left hq (Real.exp_pos _) hd

end Hilbert16.PackageProofs.BoundedBackgroundStability.FreeComparison
