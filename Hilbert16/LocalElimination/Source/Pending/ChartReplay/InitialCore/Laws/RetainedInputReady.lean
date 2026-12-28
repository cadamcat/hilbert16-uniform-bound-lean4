import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Finite preparation for retaining the original test -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Core : PacketCore Tag F n b}

/-- Prepare the full output plan and cap the join angles before choosing
the input family. For the sample and an auxiliary contour height we take
ten extra Taylor orders above the retained order `r`. After division by
a correction power of degree at most `r + 2` and by a difference of
squared tangents of size at least a constant times the eighth power of
the larger height, the Taylor remainder still gains a positive power.
Source: `03-separation.tex:91–112`, `04-calculus.tex:697–712,729–745,795–812,831–833`. -/
def initialChartRetainedInputReady (D : PacketData Core) (R Q : PacketRequest m n k b) : Prop :=
  complexSupplyReady D R Q ∧ PlannedOutputControls D R Q ∧
    (∀ j, Q.maximumJoinEpsilon j ≤ 1 / 2) ∧ (D.plan R).working.Refines Q ∧
    max D.coherenceOrder 1 + 10 ≤ Q.taylorOrder

/-- The finite labels, ordinary room and numerical controls all come
from the fixed output plan before the test family is chosen.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,223–231,697–712,741–742,831–833`. -/
theorem initialChartRetainedInputReady_exists (D : PacketData Core)
    (R : PacketRequest m n k b) :
    ∃ Q, initialChartRetainedInputReady D R Q := by
  let W := (D.plan R).working
  let Q : PacketRequest m n k b :=
    { W with
      maximumJoinEpsilon := fun j => min (W.maximumJoinEpsilon j) (1 / 2)
      maximumJoinEpsilon_positive := fun j =>
        lt_min (W.maximumJoinEpsilon_positive j) (by norm_num)
      jetOrder := max W.jetOrder D.coherenceOrder
      taylorOrder := max W.taylorOrder (max D.coherenceOrder 1 + 10) }
  have refines : W.Refines Q :=
    ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => min_le_left _ _,
      fun _ h => h, subset_rfl, le_max_left _ _, le_max_left _ _, le_rfl,
      subset_rfl, subset_rfl, fun _ h => h⟩
  refine ⟨Q, ⟨(D.plan R).refines.trans refines, D.availability.initial_joins R,
    (D.plan R).buffer_requests, (D.plan R).safe_interval, (D.plan R).collar_window,
    le_max_right _ _⟩, ?_, (fun _ => min_le_right _ _), refines, le_max_right _ _⟩
  exact ⟨le_rfl, fun _ => min_le_left _ _, fun _ h => h, le_rfl, le_rfl,
    le_max_left _ _, le_max_left _ _, le_rfl⟩

/-- Later input refinements keep the entire prepared output plan.
Source: 03-separation.tex:91–112; 04-calculus.tex:223–231. -/
theorem initialChartRetainedInputReady_enlarge (D : PacketData Core)
    (R Q Q' : PacketRequest m n k b) (h : initialChartRetainedInputReady D R Q)
    (refines : Q.Refines Q') (joins : Q'.retainedJoins = Q.retainedJoins)
    (buffers : ∀ p ∈ Q.angularBufferPowers, p ∈ Q'.angularBufferPowers)
    (safe : Q'.safeIntervalLength ≤ Q.safeIntervalLength)
    (collar : Q.collarWindowConstant ≤ Q'.collarWindowConstant) :
    initialChartRetainedInputReady D R Q' := by
  obtain ⟨ready, ⟨side, epsilon, buffer, hsafe, hcollar, jet, taylor, backstep⟩, half, output, floor⟩ := h
  have ⟨_, _, _, _, side', epsilon', _, _, jet', taylor', backstep', _, _, _⟩ := refines
  exact ⟨complexSupplyReady_enlarge D R Q Q' ready refines joins buffers safe collar,
    ⟨side.trans side', fun j => (epsilon' j).trans (epsilon j),
      fun p hp => buffers p (buffer p hp), safe.trans hsafe, hcollar.trans collar,
      jet.trans jet', taylor.trans taylor', backstep.trans backstep'⟩,
    (fun j => (epsilon' j).trans (half j)), output.trans refines, floor.trans taylor'⟩

/-- The input plan preserves the extra Taylor orders for interpolation
at the sample and an adjoining contour.
Source: `04-calculus.tex:697–712,741–742,795–812`. -/
theorem initialChartRetainedInputReady_two_height_order (D : PacketData Core)
    {R Q : PacketRequest m n k b} (h : initialChartRetainedInputReady D R Q) :
    max D.coherenceOrder 1 + 10 ≤ (D.plan Q).working.taylorOrder :=
  h.2.2.2.2.trans (D.plan Q).refines.2.2.2.2.2.2.2.2.2.1

/-- The order on the working input suffices for interpolation with fixed
lower jets. Source: `04-calculus.tex:697–711,779–786`. -/
theorem initialChartRetainedInputReady_taylor (D : PacketData Core)
    {R Q : PacketRequest m n k b} (h : initialChartRetainedInputReady D R Q) :
    max D.coherenceOrder 1 + 2 ≤ (D.plan Q).working.taylorOrder :=
  (Nat.add_le_add (le_refl _) (by decide : 2 ≤ 10)).trans
    (initialChartRetainedInputReady_two_height_order D h)

/-- The retargeted output test is obtained from the actual working input
of the ready request, including its full angular rooms.
Source: 04-calculus.tex:34–42,46–77. -/
theorem initialChartRetainedInputReady_working (D : PacketData Core)
    {R Q : PacketRequest m n k b} (h : initialChartRetainedInputReady D R Q) :
    (D.plan R).working.Refines (D.plan Q).working :=
  h.2.2.2.1.trans (D.plan Q).refines

#print axioms initialChartRetainedInputReady_exists
#print axioms initialChartRetainedInputReady_enlarge
#print axioms initialChartRetainedInputReady_working

end Hilbert16.LocalElimination
