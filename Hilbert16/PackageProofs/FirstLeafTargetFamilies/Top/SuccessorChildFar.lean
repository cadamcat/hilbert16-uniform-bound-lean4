import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
/-!
# A parent threshold for the actual child anchor and upgrade

Source: 03-separation.tex:901–907,1045–1058,1065–1116,1243–1256.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

/-- One far threshold of the parent coupling places the real part beyond the
child narrowing's start and the child's anchor margin, and makes the child
upgrade's threshold ready on the child path.
Source: 03-separation.tex:78–112,1065–1092,1211–1218,1243–1256,1396–1407. -/
theorem leaf_successor_upgrade_far {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) {ell' : Space m}
    {hp : p.val + 1 < m}
    (next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ ell')
    (same : SamePacketPath G.test next.test)
    (B : CoupledProxyFamily next.coupled)
    (upgrade : PrecedingTransitionUpgrade next.coupled B) :
    ∃ far : CoupledFarThreshold G.coupled,
      (∀ u, G.test.path.start < u → far.threshold.Ready G.test.path u →
        ∀ sign j, ((B.narrowing ()).geometry.room sign j).start < u) ∧
      (∀ u, (B.narrowing ()).geometry.commonStart < u →
        far.threshold.Ready G.test.path u →
          next.test.workingAnchor + upgrade.anchorMargin ≤ u ∧
            upgrade.far.threshold.Ready next.test.path u) := by
  let N := (B.narrowing ()).geometry
  have hUpgradeReady : ∀ᶠ u in atTop,
      upgrade.far.threshold.Ready next.test.path u := by
    exact Hilbert16.PackageProofs.WeightedMaximum.eventually_ready_coupledFarThreshold upgrade.far ()
  obtain ⟨U, hU⟩ := eventually_atTop.mp hUpgradeReady
  let X : ℝ := max (max N.commonStart
    (next.test.workingAnchor + upgrade.anchorMargin)) U
  let extra : RateExpression m × ℝ :=
    (.logarithm G.test.path.smallestNode, Real.exp (X + 1))
  let far : CoupledFarThreshold G.coupled := {
    threshold := ⟨G.control.far.threshold.comparisons ++ [extra]⟩
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact G.control.far.expressions e he
      · have heExtra : e = extra := by simpa using he
        subst e
        obtain ⟨t, ht, hte⟩ := G.family.logarithm_comparisons G.test.path.smallestNode
        exact ⟨t, ht, by simpa [extra] using hte.symm⟩
    packet_ready := by
      intro i u hready
      exact G.control.far.packet_ready i u
        (fun e he => hready e (List.mem_append.mpr (Or.inl he)))
  }
  have hExtra : ∀ u, far.threshold.Ready G.test.path u →
      Real.exp (X + 1) ≤ G.test.path.referenceLog G.test.path.smallestNode u := by
    intro u hready
    have h := hready extra (by simp [far, extra])
    simpa [far, extra, RateExpression.eval] using h
  have hNleX : N.commonStart ≤ X := by
    dsimp [X]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hAnchorLeX : next.test.workingAnchor + upgrade.anchorMargin ≤ X := by
    dsimp [X]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hUleX : U ≤ X := by
    dsimp [X]
    exact le_max_right _ _
  refine ⟨far, ?_, ?_⟩
  · intro u hstart hready sign j
    have hforce := hExtra u hready
    rw [G.test.path.smallest_log u hstart] at hforce
    have hXu : X < u := by
      have hle : X + 1 ≤ u := Real.exp_le_exp.mp hforce
      linarith
    rw [N.common_start sign j]
    exact lt_of_le_of_lt hNleX hXu
  · intro u hu hready
    have hNextStart : next.test.path.start < u :=
      lt_of_le_of_lt N.path_start hu
    have hSmallest : G.test.path.smallestNode = next.test.path.smallestNode := by
      apply Fin.ext
      have hG := G.test.path.smallest_last
      have hNext := next.test.path.smallest_last
      omega
    obtain ⟨_, hReference, _, _, _, _⟩ := same
    have hReferenceValue :
        G.test.path.referenceLog G.test.path.smallestNode u = Real.exp u := by
      rw [hSmallest, hReference]
      exact next.test.path.smallest_log u hNextStart
    have hforce := hExtra u hready
    rw [hReferenceValue] at hforce
    have hXu : X < u := by
      have hle : X + 1 ≤ u := Real.exp_le_exp.mp hforce
      linarith
    refine ⟨le_trans hAnchorLeX hXu.le, ?_⟩
    apply hU u
    exact le_trans hUleX hXu.le

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
