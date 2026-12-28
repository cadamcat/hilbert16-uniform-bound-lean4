import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
/-! # The real column of a controlled chart test -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/- Proof sketch. Let `j₀ : Fin m := ⟨0, hm⟩`. The rooms start at the common start
(`T.geometry.common_start`), so `(u : ℂ) ∈ (T.geometry.room true j₀).domain` by `T.geometry.root_ray j₀ rfl true u`.
Then `T.full_ordinary_range` gives the ordinary domain, the first conjunct of `hT` the box, and the drift conjunct
of `hT` (the sixth) at height `|(u : ℂ).im| = 0` gives `‖E.background (T.ordinary.value u) l - ref‖ ≤ M * 0`,
hence equality (`norm_le_zero_iff`, `sub_eq_zero`). At most about 30 proof lines. -/
/-- The real ray after the common start of a controlled chart test lies in its ordinary domain, its ordinary values
there lie in the box, and the chart backgrounds at those values are the real reference backgrounds of the path.
Source: `08-mixed.tex:611–631,1285–1297`; `02-flags.tex:581–634`. -/
theorem ChartControlledTest.real_column {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus} {T : PacketTest F n b W}
    (hT : ChartControlledTest E box M pw εm T) (hm : 0 < m) {u : ℝ}
    (hu : T.geometry.commonStart < u) :
    (u : ℂ) ∈ T.ordinary.domain ∧ T.ordinary.value u ∈ box ∧
      ∀ l, E.background (T.ordinary.value u) l = (T.path.referenceBackground u l : ℂ) := by
  let j₀ : Fin m := ⟨0, by omega⟩
  have hroom : (u : ℂ) ∈ (T.geometry.room true j₀).domain := by
    apply T.geometry.root_ray j₀ (by rfl) true u
    rw [T.geometry.common_start true j₀]
    exact hu
  have hordinary := T.room_ordinary_range hroom
  refine ⟨hordinary.1, hT.1 true j₀ (u : ℂ) hroom, ?_⟩
  intro l
  have hdrift := hT.2.2.2.2.2.1 true j₀ (u : ℂ) hroom (by simp) l
  have hnorm :
      ‖E.background (T.ordinary.value u) l - (T.path.referenceBackground u l : ℂ)‖ ≤ 0 := by
    simpa using hdrift
  have hsub : E.background (T.ordinary.value u) l - (T.path.referenceBackground u l : ℂ) = 0 :=
    norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
  exact sub_eq_zero.mp hsub

end Hilbert16.MixedLayers
