import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.TransportPackage
/-!
# The far threshold of one member's transported upgrade

A family upgrade of the next family of a uniform child transition is read on member `q`. The
member's own far threshold, together with one clock comparison of the smallest free logarithm
`exp u` with the member's own number `X`, forces the real part beyond `X`: beyond the start of the
member's narrowing, beyond the next family's working anchor plus the upgrade's anchor margin, and
into the region where the upgrade's own threshold is ready. Conversely, every point past
`X + 1` at which the member's far threshold is ready is ready for the new threshold (this is what
a common family threshold reads on each member).
Source: 03-separation.tex:78–112,1065–1092,1211–1218,1243–1256,1396–1407.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The far threshold of member `q` for the transported upgrade: the member's far threshold with
one clock comparison of its own number `X`.
Source: 03-separation.tex:78–112,1065–1092,1211–1218,1243–1256,1396–1407. -/
theorem uniform_member_transport_far {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) {c : ℝ} (hp : p.val + 1 < m)
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (B : CoupledProxyFamily P'.coupling.coupled)
    (upgrade : PrecedingTransitionUpgrade P'.coupling.coupled B) (q : ℕ)
    (hsame : SamePacketPath (P.member q).test (P'.source.family.test q))
    (X : ℝ) (hXstart : (B.narrowing q).geometry.commonStart ≤ X)
    (hXanchor : (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ X)
    (hXready : ∀ u, X ≤ u → upgrade.far.threshold.Ready (P'.source.family.test q).path u) :
    ∃ far : CoupledFarThreshold (P.member q).coupled,
      (∀ u, (P.member q).test.path.start < u → X + 1 ≤ u →
        (P.member q).control.far.threshold.Ready (P.member q).test.path u →
          far.threshold.Ready (P.member q).test.path u) ∧
      (∀ u, (P.member q).test.path.start < u → far.threshold.Ready (P.member q).test.path u →
        ∀ sign j, ((B.narrowing q).geometry.room sign j).start < u) ∧
      (∀ u, (B.narrowing q).geometry.commonStart < u →
        far.threshold.Ready (P.member q).test.path u →
          (P'.source.family.test q).workingAnchor + upgrade.anchorMargin ≤ u ∧
            upgrade.far.threshold.Ready (P'.source.family.test q).path u) := by
  let extra : RateExpression m × ℝ :=
    (.logarithm (P.member q).test.path.smallestNode, Real.exp (X + 1))
  let far : CoupledFarThreshold (P.member q).coupled := {
    threshold := ⟨(P.member q).control.far.threshold.comparisons ++ [extra]⟩
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact (P.member q).control.far.expressions e he
      · have heExtra : e = extra := by simpa using he
        subst e
        obtain ⟨t, ht, hte⟩ := (P.member q).family.logarithm_comparisons
          (P.member q).test.path.smallestNode
        exact ⟨t, ht, by simpa [extra] using hte.symm⟩
    packet_ready := by
      intro i u hready
      exact (P.member q).control.far.packet_ready i u
        (fun e he => hready e (List.mem_append.mpr (Or.inl he)))
  }
  have hExtra : ∀ u, far.threshold.Ready (P.member q).test.path u →
      Real.exp (X + 1) ≤
        (P.member q).test.path.referenceLog (P.member q).test.path.smallestNode u := by
    intro u hready
    have h := hready extra (by simp [far, extra])
    simpa [far, extra, RateExpression.eval] using h
  refine ⟨far, ?_, ?_, ?_⟩
  · intro u hstart hX hready e he
    rcases List.mem_append.mp he with he | he
    · exact hready e he
    · have heExtra : e = extra := by simpa using he
      subst e
      have hlog := (P.member q).test.path.smallest_log u hstart
      have hexp : Real.exp (X + 1) ≤ Real.exp u := Real.exp_le_exp.mpr hX
      simpa [extra, RateExpression.eval, hlog] using hexp
  · intro u hstart hready sign j
    have hforce := hExtra u hready
    rw [(P.member q).test.path.smallest_log u hstart] at hforce
    have hXu : X < u := by
      have hle : X + 1 ≤ u := Real.exp_le_exp.mp hforce
      linarith
    rw [((B.narrowing q).geometry).common_start sign j]
    exact lt_of_le_of_lt hXstart hXu
  · intro u hu hready
    have hNextStart : (P'.source.family.test q).path.start < u :=
      lt_of_le_of_lt ((B.narrowing q).geometry).path_start hu
    have hSmallest : (P.member q).test.path.smallestNode =
        (P'.source.family.test q).path.smallestNode := by
      apply Fin.ext
      have hG := (P.member q).test.path.smallest_last
      have hNext := (P'.source.family.test q).path.smallest_last
      omega
    obtain ⟨_, hReference, _, _, _, _⟩ := hsame
    have hReferenceValue :
        (P.member q).test.path.referenceLog (P.member q).test.path.smallestNode u
          = Real.exp u := by
      rw [hSmallest, hReference]
      exact (P'.source.family.test q).path.smallest_log u hNextStart
    have hforce := hExtra u hready
    rw [hReferenceValue] at hforce
    have hXu : X < u := by
      have hle : X + 1 ≤ u := Real.exp_le_exp.mp hforce
      linarith
    exact ⟨le_trans hXanchor hXu.le, hXready u hXu.le⟩

end Hilbert16.Separation
