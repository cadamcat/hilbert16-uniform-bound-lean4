import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReadyAngularGrowth
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Exact reply anchors on certified forward families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R ℕ} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The prepared numerical window ensures exact retention of the old
working anchor wherever its left endpoint meets the numerical threshold.
Source: 03-separation.tex:91–112,1211–1287,1335–1392; 04-calculus.tex:46–77,95–122. -/
theorem ResponseAtTargets.exact_anchors_on_numerical_window (O : FlagPacketResponse A seed)
    {far : RateThreshold m} (numerical : CommonFar A far) (targets : ResponseAtTargets O far) :
    ∃ H, CommonFar A H ∧ ∀ q,
      H.Ready (A.test q).path ((A.test q).workingAnchor - R.backstep) →
      (O.family.test q).workingAnchor = (A.test q).workingAnchor := by
  obtain ⟨H, comparison, window⟩ := targets.numerical_seed_window O numerical
  refine ⟨H, comparison, fun q ready => le_antisymm ?_ (FlagPacketResponse.workingAnchor_le_of_domain O q)⟩
  have starts := window q ((A.test q).workingAnchor - R.backstep) ⟨le_rfl, ready⟩
  linarith

/-- A numerical reply keeps the exact anchors and every comparison on a
tail of a certified family, including families that list the anchor clock.
Source: 03-separation.tex:91–112,1211–1287,1335–1392; 04-calculus.tex:46–77,95–122. -/
theorem ResponseAtTargets.retains_clock_free_anchor_tail (O : FlagPacketResponse A seed)
    {far : RateThreshold m} (numerical : CommonFar A far) (targets : ResponseAtTargets O far)
    (uniform : A.UniformClockFreeThresholds) :
    ∃ N : ℕ, (∀ q : ℕ, N ≤ q →
      (O.family.test q).workingAnchor = (A.test q).workingAnchor) ∧
      (O.family.reindex (fun q : ℕ => q + N)).UniformClockFreeThresholds := by
  obtain ⟨H, comparison, anchor⟩ := targets.exact_anchors_on_numerical_window O numerical
  obtain ⟨N, ready⟩ := uniform H comparison.clockFree comparison.expressions R.backstep (by linarith)
  have exactTime (q : ℕ) (late : N ≤ q) :
      (O.family.test q).workingAnchor = (A.test q).workingAnchor :=
    anchor q (ready q late _ le_rfl)
  refine ⟨N, exactTime, ?_⟩
  intro cut clockFree names step bound
  have reads : ∀ e ∈ cut.comparisons, ∃ d ∈ A.threshold.comparisons, e.1 = d.1 := by
    intro e he
    obtain ⟨c, hc, ec⟩ := names e he
    obtain ⟨d, hd, cd⟩ := O.family_threshold_expressions c hc
    exact ⟨d, hd, ec.trans cd⟩
  obtain ⟨M, pays⟩ := uniform cut clockFree reads step bound
  refine ⟨M, fun q hq u past => ?_⟩
  change (O.family.test (q + N)).workingAnchor - step ≤ u at past
  rw [exactTime (q + N) (Nat.le_add_left _ _)] at past
  exact (PacketTest.SameInputs.ready_iff (O.same_inputs (q + N)) cut u).mpr
    (pays (q + N) (hq.trans (Nat.le_add_right q N)) u past)

#print axioms ResponseAtTargets.exact_anchors_on_numerical_window
#print axioms ResponseAtTargets.retains_clock_free_anchor_tail

end Hilbert16.CleanRoom
