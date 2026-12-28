import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.FlagSequences.UniformBackgrounds
import Hilbert16.Separation.Flags
import Hilbert16.Separation.HeightBlocks
/-!
# Finite exponential envelopes for background variations

Every reevaluated scale is bounded uniformly by a fixed exponential iterate
of its original selected value. The bound uses triangularity and bounded
backgrounds and does not require saturation.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- The real exponential increases every real input. -/
theorem real_self_le_exp (x : ℝ) : x ≤ Real.exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

/-- Exponential iterates increase with their finite iteration count. -/
theorem exp_iterate_mono_count (x : ℝ) {a b : ℕ} (hab : a ≤ b) :
    (Real.exp^[a]) x ≤ (Real.exp^[b]) x :=
  (Real.exp_monotone.monotone_iterate_of_le_map (real_self_le_exp x)) hab

/-- Any fixed nonnegative affine expression in a divergent positive input
is eventually bounded by its exponential. -/
theorem eventually_affine_le_exp {ι : Type*} {l : Filter ι} {x : ι → ℝ}
    (hx : Tendsto x l atTop) (C M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ t in l, C * x t + M ≤ Real.exp (x t) := by
  have hexp : Tendsto (fun t => Real.exp (x t) / x t) l atTop := by
    simpa only [Function.comp_def, pow_one] using (Real.tendsto_exp_div_pow_atTop 1).comp hx
  filter_upwards [hx.eventually_ge_atTop 1, hexp.eventually_ge_atTop (C + M)] with t ht he
  have hpos : 0 < x t := lt_of_lt_of_le zero_lt_one ht
  have hbound := (le_div_iff₀ hpos).mp he
  have hMbound : M ≤ M * x t := by nlinarith
  nlinarith

/-- A finite uniform exponential envelope controls every current scale by
its original selected scale, regardless of saturation.
Source: 02-flags.tex:223–229. -/
theorem background_exponential_envelope {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (V : RealBackgroundVariation A) (M : ℝ) (hM : 0 ≤ M)
    (i : Fin m) :
    ∀ᶠ t : ℕ × Space m in backgroundVariationFilter m M,
      V.scale t.1 t.2 i ≤ (Real.exp^[2 * (m - i.val)]) (A.scale t.1 i) := by
  classical
  have aux : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r →
      ∀ᶠ t : ℕ × Space m in backgroundVariationFilter m M,
        V.scale t.1 t.2 i ≤ (Real.exp^[2 * r]) (A.scale t.1 i) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir
      by_cases hfree : i ∈ Set.range F.freeNode
      · apply Eventually.of_forall
        intro t
        rw [variation_free_value V i hfree]
        simpa only [Function.iterate_zero_apply] using
          exp_iterate_mono_count (A.scale t.1 i) (Nat.zero_le (2 * r))
      · have hr : 0 < r := by have hi := i.isLt; omega
        let X : ℕ × Space m → ℝ := fun t => (Real.exp^[2 * (r - 1)]) (A.scale t.1 i)
        have hX : Tendsto X (backgroundVariationFilter m M) atTop :=
          (tendsto_exp_iterate (A.diverges i) (2 * (r - 1))).comp (background_time_tendsto m M)
        have htail : ∀ j : Fin m, ∀ᶠ t : ℕ × Space m in backgroundVariationFilter m M,
            i < j → V.scale t.1 t.2 j ≤ X t := by
          intro j
          by_cases hij : i < j
          · have hsmaller : m - j.val < r := by have hj := j.isLt; omega
            have hbound := ih (m - j.val) hsmaller j rfl
            have horder := (background_time_tendsto m M).eventually
              ((orderedOfFlag A).eventually_le_of_le hij.le)
            filter_upwards [hbound, horder] with t ht hord _
            exact (ht.trans ((Real.exp_monotone.iterate (2 * (m - j.val))) hord)).trans
              (exp_iterate_mono_count (A.scale t.1 i) (by omega))
          · exact Eventually.of_forall fun _ h => (hij h).elim
        let C : ℝ := ∑ j, |F.coefficient i j|
        have hlarge := eventually_affine_le_exp hX C M hM
        filter_upwards [Filter.eventually_all.mpr htail, background_box_eventually m M,
          hX.eventually_ge_atTop 1, hlarge] with t ht hb hXt hlarge
        have hsum : (∑ j, F.coefficient i j * V.scale t.1 t.2 j) ≤ C * X t := by
          calc
            (∑ j, F.coefficient i j * V.scale t.1 t.2 j) ≤
                ∑ j, |F.coefficient i j| * X t := by
              apply Finset.sum_le_sum
              intro j _
              by_cases hij : i < j
              · exact (mul_le_mul_of_nonneg_right (le_abs_self _) (V.positive t.1 t.2 j).le).trans
                  (mul_le_mul_of_nonneg_left (ht j hij) (abs_nonneg _))
              · simp only [F.triangular i j (le_of_not_gt hij), abs_zero, zero_mul, le_refl]
            _ = C * X t := (Finset.sum_mul _ _ _).symm
        have hlog : Real.log (V.scale t.1 t.2 i) ≤ Real.exp (X t) := by
          rw [V.dependent t.1 t.2 i hfree]
          exact (add_le_add hsum ((le_abs_self _).trans (hb i))).trans hlarge
        rw [show 2 * r = 2 + 2 * (r - 1) by omega, Function.iterate_add_apply]
        change V.scale t.1 t.2 i ≤ Real.exp (Real.exp (X t))
        calc
          V.scale t.1 t.2 i = Real.exp (Real.log (V.scale t.1 t.2 i)) :=
            (Real.exp_log (V.positive t.1 t.2 i)).symm
          _ ≤ Real.exp (Real.exp (X t)) := Real.exp_le_exp.mpr hlog
  exact aux (m - i.val) i rfl

#print axioms exp_iterate_mono_count
#print axioms eventually_affine_le_exp
#print axioms background_exponential_envelope

end Hilbert16.FlagSequences
