import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BranchTestJets
import Hilbert16.CleanRoom.Calculus.ClockMixedWeights
import Hilbert16.CleanRoom.Calculus.ComparisonHeights
import Hilbert16.CleanRoom.Calculus.TargetTrials
/-! # Anchor-window control of prescribed graph jets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {D : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁}
  {ι κ : Type} {A : ControlledPacketTests F b₁ R ι}
  {order J : ℕ} {M E : ℝ} {N : Set (Space n)}

/-- The target height and the graph jets are small on the original anchor
windows if the graph jet estimate is paid by the incoming ordinary jets
and the smallest clock.
Source: `04-calculus.tex:48–57,675–687,746–786`. -/
theorem TargetData.slow_of_branchJetBound (T : TargetData D order J M E N A κ)
    (control : OrdinaryTaylorControl A R.taylorOrder) (orders : J + 2 ≤ R.taylorOrder)
    {K : ℝ} (K0 : 0 ≤ K)
    (curveJet : ∀ a {η : ℝ}, 0 ≤ η →
      (∀ l e, 1 ≤ e → e ≤ J + 2 →
        ‖realJet e (fun s => ((A.test (T.member a)).ordinary.real_reference s l : ℂ)) (T.point a).re‖ ≤ η) →
      ∀ e, 0 < e → e ≤ J + 2 → ∀ j,
        |iteratedDeriv e (fun s => T.curve a s j) (T.point a).re| ≤
          η + K * (η + Real.exp (-Real.exp (T.point a).re))) :
    T.Slow := by
  obtain ⟨height, height_le⟩ := comparisonHeightModulus A
  intro L
  let μ := control.smallJets L
  let clock := mixedClockModulus μ
  let total : VanishingModulus := {
    value := fun t => height.value t + (μ.value t + K * clock.value t)
    nonnegative := fun t => add_nonneg (height.nonnegative t)
      (add_nonneg (μ.nonnegative t) (mul_nonneg K0 (clock.nonnegative t)))
    tends_zero := by
      simpa only [add_zero, mul_zero] using height.tends_zero.add (μ.tends_zero.add
        (clock.tends_zero.const_mul K)) }
  refine ⟨total, fun a close => ⟨?_, ?_⟩⟩
  · exact (height_le (T.member a) (T.sign a) (T.band a) (T.point a) (T.usable a).1).trans
      (le_add_of_nonneg_right (add_nonneg (μ.nonnegative _) (mul_nonneg K0 (clock.nonnegative _))))
  · intro e low high j
    have past := (A.test (T.member a)).cut_lt_re_of_mem_room (T.usable a).1
    have dom := PacketTest.real_mem_domain (A.test (T.member a)) past
    exact (curveJet a (μ.nonnegative _) (fun l d d0 hd =>
      control.positive_jet_small L (T.member a) l d (by omega) (hd.trans orders) _ dom past.le close)
      e low high j).trans (le_add_of_nonneg_left (height.nonnegative _))

#print axioms TargetData.slow_of_branchJetBound

end Hilbert16.CleanRoom
