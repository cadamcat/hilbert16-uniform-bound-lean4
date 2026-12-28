import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.BackgroundVariation
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.BackgroundEnvelope
/-! # Height comparisons under exact background reevaluation -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.FlagSequences Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- Convergent backgrounds eventually lie in one fixed finite box. -/
theorem flag_background_box (S : FlagSequence F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ q in atTop, ∀ i, |S.background q i| ≤ M := by
  refine ⟨‖S.backgroundLimit‖ + 1, by positivity, ?_⟩
  filter_upwards [S.background_converges.norm.eventually
    (gt_mem_nhds (lt_add_one ‖S.backgroundLimit‖))] with q hq
  intro i
  exact (show |S.background q i| ≤ ‖S.background q‖ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (S.background q) i).trans hq.le

/-- A second flag with the same free values is exactly the canonical
variation evaluated at its own current backgrounds. -/
theorem variation_eq_of_same_free (S T : FlagSequence F)
    (hfree : ∀ q l, S.scale q (F.freeNode l) = T.scale q (F.freeNode l)) (q : ℕ) :
    (packetBackgroundVariation S).scale q (T.background q) = T.scale q := by
  symm
  apply triangularScale_unique
  · intro l
    exact (hfree q l).symm
  · intro i hi
    rw [← T.exact_dependency q i hi, Real.exp_log (T.positive q i)]

/-- Each reevaluated scale has a fixed finite exponential envelope in
the original scale. Saturation is unnecessary for this comparison. -/
theorem same_free_scale_envelope (S T : FlagSequence F)
    (hfree : ∀ q l, S.scale q (F.freeNode l) = T.scale q (F.freeNode l)) (i : Fin m) :
    ∀ᶠ q in atTop, T.scale q i ≤ (Real.exp^[2 * m]) (S.scale q i) := by
  obtain ⟨M, hM, hbox⟩ := flag_background_box T
  have ht : Tendsto (fun q => (q, T.background q)) atTop
      (backgroundVariationFilter m M) :=
    tendsto_id.prodMk (tendsto_principal.mpr hbox)
  have h := ht.eventually
    (background_exponential_envelope S (packetBackgroundVariation S) M hM i)
  filter_upwards [h] with q hq
  have heq := congrFun (variation_eq_of_same_free S T hfree q) i
  change (packetBackgroundVariation S).scale q (T.background q) i ≤ _ at hq
  rw [heq] at hq
  exact hq.trans (exp_iterate_mono_count (S.scale q i) (by omega))

/-- A finite exponential comparison transfers in both directions between
flags with exactly the same free scales. -/
theorem same_free_tower_comparison (S T : FlagSequence F)
    (hfree : ∀ q l, S.scale q (F.freeNode l) = T.scale q (F.freeNode l))
    (i j : Fin m)
    (h : ∃ N : ℕ, ∀ᶠ q in atTop, S.scale q i ≤ (Real.exp^[N]) (S.scale q j)) :
    ∃ N : ℕ, ∀ᶠ q in atTop, T.scale q i ≤ (Real.exp^[N]) (T.scale q j) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨2 * m + N + 2 * m, ?_⟩
  filter_upwards [same_free_scale_envelope S T hfree i, hN,
    same_free_scale_envelope T S (fun q l => (hfree q l).symm) j] with q hi hij hj
  calc
    T.scale q i ≤ (Real.exp^[2 * m]) (S.scale q i) := hi
    _ ≤ (Real.exp^[2 * m]) ((Real.exp^[N]) (S.scale q j)) :=
      (Real.exp_monotone.iterate (2 * m)) hij
    _ ≤ (Real.exp^[2 * m]) ((Real.exp^[N]) ((Real.exp^[2 * m]) (T.scale q j))) :=
      (Real.exp_monotone.iterate (2 * m)) ((Real.exp_monotone.iterate N) hj)
    _ = (Real.exp^[2 * m + N + 2 * m]) (T.scale q j) := by
      simp only [Function.iterate_add_apply]

/-- Exact free values preserve every finite height class. -/
theorem same_free_sameHeight_iff (S T : FlagSequence F)
    (hfree : ∀ q l, S.scale q (F.freeNode l) = T.scale q (F.freeNode l))
    (i j : Fin m) : SameHeight S i j ↔ SameHeight T i j := by
  constructor
  · intro h
    exact ⟨same_free_tower_comparison S T hfree i j h.1,
      same_free_tower_comparison S T hfree j i h.2⟩
  · intro h
    exact ⟨same_free_tower_comparison T S (fun q l => (hfree q l).symm) i j h.1,
      same_free_tower_comparison T S (fun q l => (hfree q l).symm) j i h.2⟩

/-- Strict separation by every finite exponential iterate also survives
exact background reevaluation. -/
theorem same_free_heightSeparated (S T : FlagSequence F)
    (hfree : ∀ q l, S.scale q (F.freeNode l) = T.scale q (F.freeNode l))
    (hS : HeightSeparated S) : HeightSeparated T := by
  intro i j hij
  rcases hS i j hij with hsame | hfar
  · exact Or.inl ((same_free_sameHeight_iff S T hfree i j).mp hsame)
  · right
    intro N
    filter_upwards [hfar (2 * m + N + 2 * m),
      same_free_scale_envelope S T hfree j,
      same_free_scale_envelope T S (fun q l => (hfree q l).symm) i]
      with q hq hj hi
    have hcomp : (Real.exp^[2 * m]) ((Real.exp^[N]) (T.scale q j)) <
        (Real.exp^[2 * m]) (T.scale q i) := by
      calc
        (Real.exp^[2 * m]) ((Real.exp^[N]) (T.scale q j)) ≤
            (Real.exp^[2 * m]) ((Real.exp^[N]) ((Real.exp^[2 * m]) (S.scale q j))) :=
          (Real.exp_monotone.iterate (2 * m)) ((Real.exp_monotone.iterate N) hj)
        _ = (Real.exp^[2 * m + N + 2 * m]) (S.scale q j) := by
          simp only [Function.iterate_add_apply]
        _ < S.scale q i := hq
        _ ≤ (Real.exp^[2 * m]) (T.scale q i) := hi
    exact (Real.exp_strictMono.iterate (2 * m)).lt_iff_lt.mp hcomp

end Hilbert16.AnalyticOperations
