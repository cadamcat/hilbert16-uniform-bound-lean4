import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReadyAngularGrowth
/-! # Forward threshold readiness on fitted families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b}
  {A : ControlledPacketTests F b W ℕ} {B : ControlledPacketTests F b R ℕ}

/-- Read the native uniform numerical comparisons at the fitted
backstep and at the same or later anchors, preserving the actual
independent free data of every member of the family.
Source: 03-separation.tex:91–112,1211–1287,1335–1392; 04-calculus.tex:34–77. -/
theorem uniformClockFreeThresholds_of_fitted_family
    (uniform : A.UniformClockFreeThresholds) (backstep : R.backstep ≤ W.backstep)
    (expressions : ExpressionsKept B A)
    (same : ∀ q, (A.test q).SameInputs (B.test q))
    (anchor : ∀ q, (A.test q).workingAnchor ≤ (B.test q).workingAnchor) : B.UniformClockFreeThresholds := by
  intro cut clockFree threshold paidStep stepBound
  have onNative : ∀ e ∈ cut.comparisons, ∃ d ∈ A.threshold.comparisons, e.1 = d.1 := by
    intro e present
    obtain ⟨c, hc, ec⟩ := threshold e present
    obtain ⟨d, hd, cd⟩ := expressions c hc
    exact ⟨d, hd, ec.trans cd⟩
  have fitsStep : paidStep ≤ W.backstep + 1 := by linarith
  obtain ⟨N, ready⟩ := uniform cut clockFree onNative paidStep fitsStep
  refine ⟨N, fun q late u past => ?_⟩
  exact (PacketTest.SameInputs.ready_iff (same q) cut u).mpr
    (ready q late u ((sub_le_sub_right (anchor q) _).trans past))

#print axioms uniformClockFreeThresholds_of_fitted_family

end Hilbert16.CleanRoom.JointGrowth
