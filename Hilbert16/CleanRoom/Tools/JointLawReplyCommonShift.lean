import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReadyAngularGrowth
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawReplyAnchorClock
/-! # A common anchor shift beyond a selected reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R ℕ} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- On a fixed numerical reply, a single additional shift clears the
reply anchors at every member. The certified tail needs no shift and
the finitely many earlier members supply the remaining allowance.
Source: 03-separation.tex:91–112,1211–1287,1335–1392; 04-calculus.tex:46–77,95–122. -/
theorem ResponseAtTargets.exists_common_reply_shift (O : FlagPacketResponse A seed)
    {far : RateThreshold m} (numerical : CommonFar A far) (targets : ResponseAtTargets O far)
    (uniform : A.UniformClockFreeThresholds) :
    ∃ allowance : ℝ, 0 ≤ allowance ∧ ∀ shift ≥ allowance, ∀ q,
      (O.family.test q).workingAnchor ≤ (A.test q).workingAnchor + shift := by
  obtain ⟨N, aligned, _⟩ := targets.retains_clock_free_anchor_tail O numerical uniform
  let delay (q : ℕ) := max 0 ((O.family.test q).workingAnchor - (A.test q).workingAnchor)
  let allowance := ∑ q ∈ Finset.range N, delay q
  have nonneg (q : ℕ) : 0 ≤ delay q := le_max_left _ _
  have allowance_nonneg : 0 ≤ allowance := Finset.sum_nonneg fun q _ => nonneg q
  refine ⟨allowance, allowance_nonneg, fun shift allowed q => ?_⟩
  by_cases late : N ≤ q
  · rw [aligned q late]
    exact le_add_of_nonneg_right (allowance_nonneg.trans allowed)
  · have term : delay q ≤ allowance := Finset.single_le_sum (f := delay) (fun r _ => nonneg r)
      (Finset.mem_range.mpr (Nat.lt_of_not_ge late))
    have difference : (O.family.test q).workingAnchor - (A.test q).workingAnchor ≤ shift :=
      (le_max_right _ _).trans (term.trans allowed)
    linarith

/-- The clock-free forward comparisons of the whole replied family
are still uniform. Moving its anchors right keeps the original margins
while the compared numerical expressions are the same.
Source: 03-separation.tex:91–112,1211–1287,1335–1392; 04-calculus.tex:46–77,95–122. -/
theorem FlagPacketResponse.uniformClockFreeThresholds (O : FlagPacketResponse A seed)
    (uniform : A.UniformClockFreeThresholds) : O.family.UniformClockFreeThresholds := by
  intro cut clockFree expressions backstep bound
  have reads : ∀ e ∈ cut.comparisons, ∃ d ∈ A.threshold.comparisons, e.1 = d.1 := by
    intro e he
    obtain ⟨c, hc, ec⟩ := expressions e he
    obtain ⟨d, hd, cd⟩ := O.family_threshold_expressions c hc
    exact ⟨d, hd, ec.trans cd⟩
  obtain ⟨N, ready⟩ := uniform cut clockFree reads backstep bound
  refine ⟨N, fun q late u past => ?_⟩
  have earlier := sub_le_sub_right (FlagPacketResponse.workingAnchor_le_of_domain O q) backstep
  exact (PacketTest.SameInputs.ready_iff (O.same_inputs q) cut u).mpr
    (ready q late u (earlier.trans past))

#print axioms ResponseAtTargets.exists_common_reply_shift
#print axioms FlagPacketResponse.uniformClockFreeThresholds

end Hilbert16.CleanRoom
