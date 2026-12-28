import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
/-!
# Hypotheses of the meromorphic pole margins

The pole margins of a retained clock ratio on the meromorphic bands only use the shape of the
ratio at a test input: the bin scale times a bounded factor whose argument is small against the
angular phase `Im z · Λ_k` of that scale. This file names that shape, the controls of a test that the
flag estimates use, and the joining of two coverage thresholds.
Source: `08-mixed.tex:579–613`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The numerical controls of a test used by the flag estimates: the geometric constant, the
buffer and logarithmic powers, and the vanishing error.
Source: `04-calculus.tex:46–70`. -/
def TestControls {W : PacketRequest m n k b} (M : ℝ) (pw : ℕ) (εm : VanishingModulus)
    (T : PacketTest F n b W) : Prop :=
  T.geometry.constant ≤ M ∧ T.geometry.bufferPower ≤ pw ∧ T.geometry.polylogPower ≤ pw ∧
    ∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ εm.value u

theorem ChartControlledTest.testControls {E : FlagChartExtension D} {box : Set (ComplexSpace n)}
    {W : PacketRequest m n k b} {M : ℝ} {pw : ℕ} {εm : VanishingModulus} {T : PacketTest F n b W}
    (h : ChartControlledTest E box M pw εm T) : TestControls M pw εm T :=
  ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩

/-- The union of the comparisons of two thresholds. -/
def thresholdJoin (H₁ H₂ : RateThreshold m) : RateThreshold m :=
  ⟨H₁.comparisons ++ H₂.comparisons⟩

theorem thresholdJoin_comparisons {H₁ H₂ : RateThreshold m}
    (h₁ : ∀ e ∈ H₁.comparisons, ChartComparison e) (h₂ : ∀ e ∈ H₂.comparisons, ChartComparison e) :
    ∀ e ∈ (thresholdJoin H₁ H₂).comparisons, ChartComparison e := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

theorem ready_thresholdJoin {H₁ H₂ : RateThreshold m} {P : FreePath F} {u : ℝ} :
    (thresholdJoin H₁ H₂).Ready P u ↔ H₁.Ready P u ∧ H₂.Ready P u := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨h₁, h₂⟩ e he
    rcases List.mem_append.mp he with he | he
    · exact h₁ e he
    · exact h₂ e he

/-- The entering angular speed of a band is negligible against the cost of a source mechanism, up
to a constant fixed first. Source: `08-mixed.tex:651–662,1185–1203`. -/
def EnteringSpeedCostControl (E E' : FlagChartExtension D) (box : Set (ComplexSpace n))
    (j : Fin m) (node : Fin m) (cos : Option (Fin m)) : Prop :=
  ∃ K₀ : ℝ, ∀ (W : PacketRequest m n k b) (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (eps : ℝ),
    0 < eps → ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, ChartControlledTest E box M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
        Real.log (2 + T.path.rate ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ z.re) ≤
          K₀ + eps * mechanismCost E' node cos (T.input z)

end Hilbert16.MixedLayers
