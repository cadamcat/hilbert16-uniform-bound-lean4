import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.ProxyBarrierRegular
import Hilbert16.Separation.Pending.ProxyCutFrontier
import Hilbert16.ZeroTargets.MovedChildWindow
/-!
Zero subtrees: an admissible moved window for an isolated child.
Source: 03-separation.tex:106–112,461,799–817.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell} {c : ℝ}
  {earlier : EarlierChildrenUpgraded G c} {hp : p.val + 1 < m}

theorem exists_movedChildWindow (I : ChildIsolation G c earlier hp)
    (B₀ : CoupledProxyFamily I.next.coupled) (g₀ : CoupledProxyGrowth I.next.coupled B₀) :
    ∃ B a : ℝ, MovedChildWindow I B₀ g₀ B a := by
  let B : ℝ := max I.next.request.backstep
    (I.next.request.safeIntervalLength + I.next.test.geometry.constant * Real.log 4 + 1)
  have hbackstep : I.next.request.backstep ≤ B := le_max_left _ _
  have hwidth : I.next.request.safeIntervalLength +
      I.next.test.geometry.constant * Real.log 4 + 1 ≤ B := le_max_right _ _
  obtain ⟨Tfront, hfront⟩ :=
    Separation.eventually_proxy_cut_frontier_clean B₀ ()
  obtain ⟨Tregular, hregular⟩ :=
    Separation.eventually_proxy_barrier_regular B₀ ()
  obtain ⟨Tready, hready⟩ := Filter.eventually_atTop.mp
    (Separation.eventually_ready_coupledFarThreshold g₀.far ())
  let Tstarts : ℝ := max I.next.test.ordinary.start
    (max I.next.test.path.start
      (max I.next.test.geometry.commonStart
        (max (B₀.narrowing ()).geometry.commonStart
          (I.next.test.geometry.commonStart + g₀.backstep))))
  let T : ℝ := max Tfront (max Tregular (max Tready Tstarts))
  let a : ℝ := max (I.next.test.workingAnchor + B) (T + B + 1)
  have hfrontT : Tfront ≤ T := le_max_left _ _
  have hregularT : Tregular ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hreadyT : Tready ≤ T := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hstartsT : Tstarts ≤ T := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hTa : T + 1 ≤ a - B := by
    dsimp [a]
    have hle := le_max_right (I.next.test.workingAnchor + B) (T + B + 1)
    linarith
  have hTstrict : T < a - B := by linarith
  have hfront_start : Tfront ≤ a - B := hfrontT.trans hTstrict.le
  have hregular_start : Tregular ≤ a - B := hregularT.trans hTstrict.le
  have hready_start : Tready ≤ a - B - 1 := by linarith
  have hstarts_start : Tstarts ≤ a - B := hstartsT.trans hTstrict.le
  have hstarts_strict : Tstarts < a - B := lt_of_le_of_lt hstartsT hTstrict
  refine ⟨B, a, ?_⟩
  refine ⟨hbackstep, hwidth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [a]
    exact le_max_left _ _
  · exact (le_max_left _ _).trans hstarts_start
  · exact (le_trans (le_max_left _ _) (le_max_right _ _)).trans hstarts_start
  · intro sign j
    rw [I.next.test.geometry.common_start sign j]
    have hgeom : I.next.test.geometry.commonStart ≤ Tstarts := by
      dsimp [Tstarts]
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_max_right _ _))
    exact lt_of_le_of_lt hgeom hstarts_strict
  · have hnarrow : (B₀.narrowing ()).geometry.commonStart ≤ Tstarts := by
      dsimp [Tstarts]
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact lt_of_le_of_lt (hnarrow.trans hstartsT) hTstrict
  · have hgrowth : I.next.test.geometry.commonStart + g₀.backstep ≤ Tstarts := by
      dsimp [Tstarts]
      exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact hgrowth.trans hstarts_start
  · intro u hu
    apply hready u
    exact hready_start.trans hu
  · intro left hleft
    exact hregular left (hregular_start.trans hleft)
  · intro col hcol
    exact hfront col (hfront_start.trans hcol)

end Hilbert16.ZeroTargets
