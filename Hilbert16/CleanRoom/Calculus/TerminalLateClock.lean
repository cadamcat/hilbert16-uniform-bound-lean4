import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.LateFarThreshold
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The clock of a late coupled threshold

An upper bound for the shift of the working anchors gives the clock allowance
of the late threshold. The far rate and gap comparisons hold on a tail from
the prescribed backstep. Source: `03-separation.tex:91–112,1335–1394`; `04-calculus.tex:59–72`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {D : PacketData C}

/-- The late threshold dominates every clock-free threshold on the tail and its clock allowance
comes from the original allowance and the bound of the working-anchor offset. -/
theorem exists_late_far_threshold_clockWithin
    (S : ControlledHistoryFamily D R)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    {M v : ℝ} (nonneg : 0 ≤ M)
    (offset : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (familyClock : ClockValuesAtMost S.family.threshold 0)
    {p : Fin m} {ell : Space m} {G : CoupledFamily S.family S.evaluation p ell}
    (base : CoupledFarThreshold G) (baseClock : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G,
      ClockValuesAtMost far.threshold (max v (M + 1)) ∧
      (∀ q u, far.threshold.Ready (S.family.test q).path u → base.threshold.Ready (S.family.test q).path u) ∧
      LateFarDominance S.family far.threshold := by
  let far := enlargeCoupledFarThreshold base (M + 1)
  refine ⟨far, clockValuesAtMost_late_far baseClock familyClock nonneg,
    fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro H hH gate
  obtain ⟨N, ready⟩ := S.forward H hH gate (R.backstep + 1) le_rfl
  refine ⟨N, fun q hq u _ hfar => ready q hq u ?_⟩
  obtain ⟨t, ht, hclock⟩ := clock
  have lower := raiseComparisonThreshold_level hfar ht
  change M + 1 ≤ t.1.eval (S.family.test q).path u at lower
  rw [hclock] at lower
  simp only [RateExpression.eval] at lower
  linarith [offset q, R.backstep_nonnegative]

#print axioms exists_late_far_threshold_clockWithin

end Hilbert16.CleanRoom
