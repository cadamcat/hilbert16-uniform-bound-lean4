import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteFamilyTargets
import Hilbert16.CleanRoom.Tools.JointLawLaterDomainSlack
/-! # Uniform vertical drift after a common forward shift -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Metric Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R Q : PacketRequest m n k b}

/-- One common amount added to the prescribed cut suffices for every
member, using full-ray threshold readiness on the tail and eventual
readiness on the finitely many earlier members.
Source: 03-separation.tex:91–112,1211–1287,1335–1392; 04-calculus.tex:46–77. -/
theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.UniformClockFreeThresholds.exists_common_delay
    {A : ControlledPacketTests F b R ℕ} (forward : A.UniformClockFreeThresholds)
    (H : RateThreshold m) (clockFree : H.ClockFree)
    (names : ∀ e ∈ H.comparisons, ∃ d ∈ A.threshold.comparisons, e.1 = d.1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ q u,
      (A.test q).workingAnchor - R.backstep + c ≤ u → H.Ready (A.test q).path u := by
  obtain ⟨N, tail⟩ := forward H clockFree names R.backstep (by linarith)
  obtain ⟨u₀, head⟩ := eventually_atTop.mp
    (Hilbert16.CleanRoom.finiteFamily_eventually_ready (A.reindex (fun i : Fin N => i.val)) names)
  let c := max 0 (u₀ + A.anchorFloor + R.backstep)
  have nonnegative : 0 ≤ c := le_max_left _ _
  refine ⟨c, nonnegative, fun q u after => ?_⟩
  by_cases late : N ≤ q
  · exact tail q late u ((le_add_of_nonneg_right nonnegative).trans after)
  · apply head u _ ⟨q, Nat.lt_of_not_ge late⟩
    have low := (A.anchor_floor q).trans (A.test q).working_anchor_after_tuning
    have paid : u₀ + A.anchorFloor + R.backstep ≤ c := le_max_right _ _
    linarith

#print axioms ControlledPacketTests.UniformClockFreeThresholds.exists_common_delay
end Hilbert16.CleanRoom.JointGrowth
