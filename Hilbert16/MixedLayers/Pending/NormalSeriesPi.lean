import Hilbert16.Blueprint.Controls
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:737–753,1368–1400`.

Use an Encodable instance from Countable I and an increasing cofinal sequence of finite subsets to form analytic partial sums. The Weierstrass bound hv gives uniform convergence on U. Apply the already-proved analyticOnNhd_of_tendstoUniformlyOn. Pointwise summability from the same norm bound and norm_tsum_le plus tsum monotonicity give the second claim. Empty/finite I work with the same finite-subset exhaustion. Constants: the imported multivariable uniform-limit lemma was audited with only standard axioms; U is open, v summable and nonnegative, all estimates uniform on U. -/
theorem normalSeries_pi_analytic_bound {I : Type*} [Countable I] {d : ℕ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (f : I → ComplexSpace d → ℂ) (v : I → ℝ)
    (hv : Summable v) (hv0 : ∀ i, 0 ≤ v i) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hbound : ∀ i x, x ∈ U → ‖f i x‖ ≤ v i) :
    AnalyticOnNhd ℂ (fun x => ∑' i : I, f i x) U ∧
      ∀ x ∈ U, ‖∑' i : I, f i x‖ ≤ ∑' i : I, v i := by
  classical
  letI : Encodable I := Encodable.ofCountable I
  let finiteIndices : ℕ → Finset I :=
    (fun s : Finset ℕ =>
      s.preimage Encodable.encode Encodable.encode_injective.injOn) ∘ Finset.range
  have hfiniteIndices : Tendsto finiteIndices atTop atTop := by
    simpa only [finiteIndices] using
      (tendsto_finset_preimage_atTop_atTop Encodable.encode_injective).comp
        tendsto_finset_range
  let partialSum : ℕ → ComplexSpace d → ℂ := fun n =>
    ∑ i ∈ finiteIndices n, f i
  have hpartial : ∀ n, AnalyticOnNhd ℂ (partialSum n) U := by
    intro n
    simpa [partialSum] using
      (Finset.analyticOnNhd_sum (finiteIndices n) (fun i _ => hf i))
  have huniformFinite : TendstoUniformlyOn
      (fun s : Finset I => fun x => ∑ i ∈ s, f i x)
      (fun x => ∑' i : I, f i x) atTop U :=
    tendstoUniformlyOn_tsum hv (fun i x hx => hbound i x hx)
  have huniform : TendstoUniformlyOn partialSum
      (fun x => ∑' i : I, f i x) atTop U := by
    intro w hw
    filter_upwards [hfiniteIndices.eventually (huniformFinite w hw)] with n hn
    intro x hx
    simpa [partialSum] using hn x hx
  have hanalytic : AnalyticOnNhd ℂ (fun x => ∑' i : I, f i x) U :=
    analyticOnNhd_of_tendstoUniformlyOn hU hpartial huniform
  refine ⟨hanalytic, ?_⟩
  intro x hx
  have hnorm : ∀ i, ‖f i x‖ ≤ v i := fun i => hbound i x hx
  have hsumnorm : Summable (fun i => ‖f i x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hv
  calc
    ‖∑' i : I, f i x‖ ≤ ∑' i : I, ‖f i x‖ := norm_tsum_le_tsum_norm hsumnorm
    _ ≤ ∑' i : I, v i := hsumnorm.tsum_le_tsum hnorm hv

end Hilbert16.MixedLayers
