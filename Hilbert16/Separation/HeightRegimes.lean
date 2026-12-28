import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Sequences
import Hilbert16.Separation.Flags
import Hilbert16.Separation.HeightBlocks
/-!
Selected regimes for comparisons at every fixed exponential height.
The subsequence convention of §2, lines 17–23, is made explicit before
using distinct height blocks in the path construction at lines 324–334.
-/

open Set Filter
open scoped Topology ENNReal

namespace Hilbert16.Separation

universe u v
variable {ι : Type u} {κ : Type v} {l : Filter ι} {l' : Filter κ} {m : ℕ}

/-- Restrict a scale family along a map tending to its original filter. -/
def OrderedScaleFamily.reindex (S : OrderedScaleFamily l m) (σ : κ → ι)
    (hσ : Tendsto σ l' l) : OrderedScaleFamily l' m where
  value i t := S.value i (σ t)
  positive i t := S.positive i (σ t)
  divergent i := (S.divergent i).comp hσ
  separated i j hij := (S.separated i j hij).comp hσ

/-- Restriction preserves the exact flag equations and bounded backgrounds.
Height blocks and saturation are to be tested in the selected regime. -/
def LogarithmicFlag.reindex (F : LogarithmicFlag l m) (σ : κ → ι)
    (hσ : Tendsto σ l' l) : LogarithmicFlag l' m where
  scales := F.scales.reindex σ hσ
  node := F.node
  background i t := F.background i (σ t)
  background_bound i := by
    obtain ⟨M, hM⟩ := F.background_bound i
    exact ⟨M, hσ.eventually hM⟩
  equation i r hr t := F.equation i r hr (σ t)

/-- Every scale ratio against every fixed finite exponential tower has an
extended nonnegative limit. The choice precedes the height-block partition. -/
def OrderedScaleFamily.HasSelectedHeightLimits (S : OrderedScaleFamily l m) : Prop :=
  ∀ i j : Fin m, ∀ N : ℕ, ∃ a : ℝ≥0∞,
    Tendsto (fun t => ENNReal.ofReal
      (S.value i t / (Real.exp^[N]) (S.value j t))) l (𝓝 a)

/-- A single subsequence selects all pairwise tower comparisons, since their
index set is countable and the extended nonnegative interval is compact. -/
theorem OrderedScaleFamily.exists_selectedHeightLimits
    (S : OrderedScaleFamily (atTop : Filter ℕ) m) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ),
      (S.reindex σ hσ.tendsto_atTop).HasSelectedHeightLimits := by
  let x : ℕ → (Fin m × Fin m × ℕ) → ℝ≥0∞ := fun t p =>
    ENNReal.ofReal (S.value p.1 t / (Real.exp^[p.2.2]) (S.value p.2.1 t))
  obtain ⟨a, σ, hσ, ha⟩ := CompactSpace.tendsto_subseq x
  refine ⟨σ, hσ, ?_⟩
  intro i j N
  refine ⟨a (i, j, N), ?_⟩
  simpa only [Function.comp_def, x, OrderedScaleFamily.reindex] using
    ((continuous_apply (i, j, N)).tendsto a).comp ha

/-- Every fixed exponential tower of a divergent real input diverges. -/
theorem tendsto_exp_iterate_atTop {f : ι → ℝ} (hf : Tendsto f l atTop) (N : ℕ) :
    Tendsto (fun t => (Real.exp^[N]) (f t)) l atTop := by
  induction N with
  | zero => exact hf
  | succ N ih =>
    simpa only [Function.iterate_succ_apply', Function.comp_def] using
      Real.tendsto_exp_atTop.comp ih

theorem OrderedScaleFamily.expIterate_positive (S : OrderedScaleFamily l m)
    (i : Fin m) (N : ℕ) (t : ι) : 0 < (Real.exp^[N]) (S.value i t) := by
  cases N with
  | zero => exact S.positive i t
  | succ N => rw [Function.iterate_succ_apply']; exact Real.exp_pos _

/-- A finite ratio limit is absorbed by one more exponential level. -/
theorem OrderedScaleFamily.eventually_le_tower_of_finite_limit
    (S : OrderedScaleFamily l m) {i j : Fin m} {N : ℕ} {a : ℝ≥0∞}
    (ha : a ≠ ∞) (h : Tendsto (fun t => ENNReal.ofReal
      (S.value i t / (Real.exp^[N]) (S.value j t))) l (𝓝 a)) :
    ∀ᶠ t in l, S.value i t ≤ (Real.exp^[N + 1]) (S.value j t) := by
  have hreal : Tendsto (fun t => S.value i t / (Real.exp^[N]) (S.value j t))
      l (𝓝 a.toReal) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal
      (div_nonneg (S.positive i _).le (S.expIterate_positive j N _).le)] using
      (ENNReal.tendsto_toReal ha).comp h
  have hexp : Tendsto (fun t => Real.exp ((Real.exp^[N]) (S.value j t)) /
      (Real.exp^[N]) (S.value j t)) l atTop := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_exp_div_pow_atTop 1).comp
        (tendsto_exp_iterate_atTop (S.divergent j) N)
  filter_upwards [hreal.eventually (gt_mem_nhds (lt_add_one a.toReal)),
      hexp.eventually (eventually_ge_atTop (a.toReal + 1))] with t hrt het
  rw [Function.iterate_succ_apply']
  exact (div_le_div_iff_of_pos_right (S.expIterate_positive j N t)).mp
    (hrt.le.trans het)

/-- In a selected regime, distinct ordered height blocks are separated by
every fixed finite exponential tower. -/
theorem LogarithmicFlag.tendsto_div_tower_of_not_sameHeight
    (F : LogarithmicFlag l m) (hsel : F.scales.HasSelectedHeightLimits)
    {i j : Fin m} (hij : i ≤ j) (hheight : ¬ F.SameHeight i j) (N : ℕ) :
    Tendsto (fun t => F.scales.value i t /
      (Real.exp^[N]) (F.scales.value j t)) l atTop := by
  obtain ⟨a, ha⟩ := hsel i j N
  have hatop : a = ∞ := by
    by_contra hfinite
    exact hheight ⟨⟨N + 1,
      F.scales.eventually_le_tower_of_finite_limit hfinite ha⟩,
      ⟨0, F.scales.eventually_le_of_le hij⟩⟩
  exact ENNReal.tendsto_ofReal_nhds_top.mp (hatop ▸ ha)

/-- Taking one logarithm still leaves domination by every fixed tower of
a scale in a lower height block. -/
theorem LogarithmicFlag.tendsto_log_div_tower_of_not_sameHeight
    (F : LogarithmicFlag l m) (hsel : F.scales.HasSelectedHeightLimits)
    {i j : Fin m} (hij : i ≤ j) (hheight : ¬ F.SameHeight i j) (N : ℕ) :
    Tendsto (fun t => Real.log (F.scales.value i t) /
      (Real.exp^[N]) (F.scales.value j t)) l atTop := by
  have hlarge := (F.tendsto_div_tower_of_not_sameHeight hsel hij hheight (N + 2)).eventually
    (eventually_ge_atTop 1)
  have hlower : ∀ᶠ t in l, Real.exp ((Real.exp^[N]) (F.scales.value j t)) ≤
      Real.log (F.scales.value i t) := by
    filter_upwards [hlarge] with t ht
    have htower : (Real.exp^[N + 2]) (F.scales.value j t) ≤ F.scales.value i t := by
      simpa only [one_mul] using
        (le_div_iff₀ (F.scales.expIterate_positive j (N + 2) t)).mp ht
    have hlog := Real.log_le_log (F.scales.expIterate_positive j (N + 2) t) htower
    simpa only [show N + 2 = (N + 1) + 1 by omega,
      Function.iterate_succ_apply', Real.log_exp] using hlog
  have hexp : Tendsto (fun t => Real.exp ((Real.exp^[N]) (F.scales.value j t)) /
      (Real.exp^[N]) (F.scales.value j t)) l atTop := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_exp_div_pow_atTop 1).comp
        (tendsto_exp_iterate_atTop (F.scales.divergent j) N)
  exact tendsto_atTop_mono' l
    (hlower.mono fun t ht => div_le_div_of_nonneg_right ht
      (F.scales.expIterate_positive j N t).le) hexp

end Hilbert16.Separation

#print axioms Hilbert16.Separation.OrderedScaleFamily.exists_selectedHeightLimits
#print axioms Hilbert16.Separation.OrderedScaleFamily.eventually_le_tower_of_finite_limit
#print axioms Hilbert16.Separation.LogarithmicFlag.tendsto_div_tower_of_not_sameHeight
#print axioms Hilbert16.Separation.LogarithmicFlag.tendsto_log_div_tower_of_not_sameHeight
