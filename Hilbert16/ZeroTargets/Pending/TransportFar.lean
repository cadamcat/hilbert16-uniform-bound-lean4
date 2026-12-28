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
import Hilbert16.ZeroTargets.Pending.ReadyConj
/-
Zero subtrees: one far threshold on the parent path for a transported upgrade.

Mathematical names only. The parent's far threshold, together with one
clock comparison of the smallest free logarithm `exp u`, forces the real
part beyond the child narrowing's start, beyond the child's working anchor
plus the upgrade's anchor margin, and beyond a point after which the
upgrade's own threshold is ready on the child path. The parent and the
child test share their reference logarithms, so readiness is read on either
path. Source: 03-separation.tex:78–112,1065–1092,1211–1218,1243–1256,
1396–1407.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/- Proof sketch.
Let `N := (B.narrowing ()).geometry`, `T := I.next.test`, `F₀ := (V.state I.next.history).family`.
(a) `∀ᶠ u in atTop, upgrade.far.threshold.Ready T.path u`: each comparison `e` of
`upgrade.far` has `e.1 = t.1` for some `t ∈ F₀.threshold.comparisons`
(`upgrade.far.expressions`), and `F₀.comparisons_diverge () t ht`; combine with
`eventually_ready_of_pointwise` (Pending/ReadyConj.lean). Take `U` from
`eventually_atTop`.
(b) `X := max (max N.commonStart (T.workingAnchor + upgrade.anchorMargin)) U`.
`far` = `G.control.far` with the extra comparison `(.logarithm G.test.path.smallestNode, Real.exp (X + 1))`
appended (`threshold := ⟨G.control.far.threshold.comparisons ++ [_]⟩`; `expressions` of
the extra one from `(V.state G.history).family.logarithm_comparisons`; `packet_ready`
and `room_ready` from the base by restricting `Ready` to the left part of the list).
(c) Ready gives `Real.exp (X + 1) ≤ G.test.path.referenceLog G.test.path.smallestNode u`.
For `G.test.path.start < u` this is `Real.exp u` (`smallest_log`), so `X < u`.
For `N.commonStart < u`: `T.path.start ≤ N.commonStart` (`N.path_start`), the reference
logarithms agree (`I.same_path`, second component), and both smallest nodes have value
`m - 1` (`smallest_last`, so they are equal by `Fin.ext`), so again the left side is
`Real.exp u` and `X < u`. Then `u ≥ U` gives the upgrade readiness and
`T.workingAnchor + upgrade.anchorMargin ≤ X < u`. -/
/-- One far threshold of the parent coupling places the real part beyond the
child narrowing's start and the child's anchor margin, and makes the child
upgrade's threshold ready on the child path.
Source: 03-separation.tex:78–112,1065–1092,1211–1218,1243–1256,1396–1407. -/
theorem exists_childTransport_far {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {D : PacketData C} {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    {earlier : EarlierChildrenUpgraded G a} {hp : p.val + 1 < m}
    (I : ChildIsolation G a earlier hp)
    (B : CoupledProxyFamily I.next.coupled)
    (upgrade : PrecedingTransitionUpgrade I.next.coupled B) :
    ∃ far : CoupledFarThreshold G.coupled,
      (∀ u, G.test.path.start < u → far.threshold.Ready G.test.path u →
        ∀ sign j, ((B.narrowing ()).geometry.room sign j).start < u) ∧
      (∀ u, (B.narrowing ()).geometry.commonStart < u →
        far.threshold.Ready G.test.path u →
          I.next.test.workingAnchor + upgrade.anchorMargin ≤ u ∧
            upgrade.far.threshold.Ready I.next.test.path u) := by
  let N := (B.narrowing ()).geometry
  have hUpgradeReady : ∀ᶠ u in atTop,
      upgrade.far.threshold.Ready I.next.test.path u := by
    apply eventually_ready_of_pointwise
    intro e he
    obtain ⟨t, ht, hte⟩ := upgrade.far.expressions e he
    exact (hte ▸ (V.state I.next.history).family.comparisons_diverge () t ht).eventually
      (eventually_ge_atTop e.2)
  obtain ⟨U, hU⟩ := eventually_atTop.mp hUpgradeReady
  let X : ℝ := max (max N.commonStart
    (I.next.test.workingAnchor + upgrade.anchorMargin)) U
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
  have hAnchorLeX : I.next.test.workingAnchor + upgrade.anchorMargin ≤ X := by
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
    have hNextStart : I.next.test.path.start < u :=
      lt_of_le_of_lt N.path_start hu
    have hSmallest : G.test.path.smallestNode = I.next.test.path.smallestNode := by
      apply Fin.ext
      have hG := G.test.path.smallest_last
      have hNext := I.next.test.path.smallest_last
      omega
    obtain ⟨_, hReference, _, _, _, _⟩ := I.same_path
    have hReferenceValue :
        G.test.path.referenceLog G.test.path.smallestNode u = Real.exp u := by
      rw [hSmallest, hReference]
      exact I.next.test.path.smallest_log u hNextStart
    have hforce := hExtra u hready
    rw [hReferenceValue] at hforce
    have hXu : X < u := by
      have hle : X + 1 ≤ u := Real.exp_le_exp.mp hforce
      linarith
    refine ⟨le_trans hAnchorLeX hXu.le, ?_⟩
    apply hU u
    exact le_trans hUleX hXu.le

end Hilbert16.ZeroTargets
