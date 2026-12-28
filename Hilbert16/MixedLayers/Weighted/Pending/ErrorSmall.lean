import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m k : ℕ} {F : FlagSignature m k}

/-- A vanishing modulus is below any positive number beyond a common threshold on the last reference
logarithm. Source: `02-flags.tex:88–96`. -/
theorem vanishingModulus_le_of_ready (hm : 0 < m) (εm : VanishingModulus) (eps : ℝ) (heps : 0 < eps) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (P : FreePath F) (u : ℝ), P.start < u → H.Ready P u → εm.value u ≤ eps := by
  have hvanishing : ∀ᶠ u : ℝ in atTop, εm.value u < eps :=
    εm.tends_zero.eventually (isOpen_Iio.mem_nhds heps)
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hvanishing
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m := ⟨[(RateExpression.logarithm last, Real.exp u₀)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    have he' : e = (RateExpression.logarithm last, Real.exp u₀) := by
      simpa [H] using he
    left
    exact ⟨last, congrArg Prod.fst he'⟩
  · intro P u hu hready
    have hlast : P.smallestNode = last := by
      apply Fin.ext
      have h := P.smallest_last
      dsimp [last]
      omega
    have hreadyLast : Real.exp u₀ ≤ P.referenceLog last u := by
      have h := hready (RateExpression.logarithm last, Real.exp u₀) (by simp [H])
      change Real.exp u₀ ≤ P.referenceLog last u at h
      exact h
    rw [← hlast, P.smallest_log u hu, Real.exp_le_exp] at hreadyLast
    exact (hu₀ u hreadyLast).le

end Hilbert16.MixedLayers
