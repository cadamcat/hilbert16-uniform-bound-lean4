import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Uniform readiness on cofinally selected equal inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Filter

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b}
  {A : ControlledPacketTests F b W ℕ} {B : ControlledPacketTests F b R ℕ}

/-- Cofinally selected paths keep the available clock-free thresholds on
every shorter backward window when their working anchors agree.
Source: 03-separation.tex:91–112,1211–1287,1335–1392; 04-calculus.tex:46–77. -/
theorem ControlledPacketTests.UniformClockFreeThresholds.onCofinalInputs
    (forward : A.UniformClockFreeThresholds)
    {index : ℕ → ℕ} (cofinal : Tendsto index atTop atTop)
    (same : ∀ i, (A.test (index i)).SameInputs (B.test i))
    (anchors : ∀ i, (B.test i).workingAnchor = (A.test (index i)).workingAnchor)
    (backstep : R.backstep ≤ W.backstep)
    (comparisons : ∀ d ∈ B.threshold.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) :
    B.UniformClockFreeThresholds := by
  intro H free names step fits
  have seen (d : RateExpression m × ℝ) (held : d ∈ H.comparisons) :
      ∃ t ∈ A.threshold.comparisons, d.1 = t.1 := by
    obtain ⟨e, inB, equal⟩ := names d held
    obtain ⟨t, inA, next⟩ := comparisons e inB
    exact ⟨t, inA, equal.trans next⟩
  obtain ⟨N, window⟩ := forward H free seen step (by linarith only [fits, backstep])
  obtain ⟨N', later⟩ := eventually_atTop.mp (cofinal.eventually_ge_atTop N)
  refine ⟨N', fun i late u past => ?_⟩
  rw [anchors i] at past
  exact RateThreshold.ready_congr (same i).2.1 (same i).2.2.2.2.1 (window (index i) (later i late) u past)

#print axioms ControlledPacketTests.UniformClockFreeThresholds.onCofinalInputs

end Hilbert16.Blueprint
