import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Columns.Frontier
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Columns.Regularity
import Hilbert16.Separation.JoinEnvelope
/-!
# A finite window beyond the fixed coupling's thresholds

All starts are chosen for one fixed coupling on its original path.
Source: 03-separation.tex:106–112,799–817,1243–1256.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R Unit} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A later anchor with the same window start, and a search start inside the
window past every fixed threshold, with room for the safe search interval and
the reference reduction before the anchor. -/
theorem exists_moved_window (B₀ : CoupledProxyFamily G) (g₀ : CoupledProxyGrowth G B₀) :
    ∃ B a σ : ℝ, R.backstep ≤ B ∧
      (A.test ()).workingAnchor - R.backstep = a - B ∧
      (A.test ()).workingAnchor - R.backstep ≤ σ ∧
      σ + R.safeIntervalLength + (A.test ()).geometry.constant * Real.log 4 + 1 ≤ a ∧
      (A.test ()).workingAnchor ≤ a ∧
      (B₀.narrowing ()).geometry.commonStart < σ ∧
      (A.test ()).geometry.commonStart + g₀.backstep ≤ σ ∧
      (∀ u, σ ≤ u → g₀.far.threshold.Ready (A.test ()).path u) ∧
      (∀ left, σ ≤ left →
        DiffContOnCl ℂ (B₀.barrier ()) (B₀.domain () ∩ {w : ℂ | left < w.re})) ∧
      (∀ col, σ ≤ col → ∀ z ∈ frontier (B₀.domain () ∩ {w : ℂ | col < w.re}),
        z.re = col ∨ B₀.x () z = 0) := by
  obtain ⟨Tfront, hfront⟩ :=
    eventually_proxy_cut_frontier_clean B₀ ()
  obtain ⟨Tregular, hregular⟩ :=
    eventually_proxy_barrier_regular B₀ ()
  obtain ⟨Tready, hready⟩ := Filter.eventually_atTop.mp
    (Hilbert16.Separation.eventually_ready_coupledFarThreshold g₀.far ())
  let T : ℝ := max Tfront (max Tregular (max Tready
    (max ((A.test ()).workingAnchor - R.backstep)
      (max (B₀.narrowing ()).geometry.commonStart
        ((A.test ()).geometry.commonStart + g₀.backstep)))))
  have hTf : Tfront ≤ T := le_max_left _ _
  have hTr : Tregular ≤ T := le_max_of_le_right (le_max_left _ _)
  have hTy : Tready ≤ T := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hTc : (A.test ()).workingAnchor - R.backstep ≤ T :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hTn : (B₀.narrowing ()).geometry.commonStart ≤ T :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))
  have hTg : (A.test ()).geometry.commonStart + g₀.backstep ≤ T :=
    le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _))))
  let a : ℝ := max (A.test ()).workingAnchor
    (T + 1 + R.safeIntervalLength + (A.test ()).geometry.constant * Real.log 4 + 1)
  have haw : (A.test ()).workingAnchor ≤ a := le_max_left _ _
  have hafit : T + 1 + R.safeIntervalLength + (A.test ()).geometry.constant * Real.log 4 + 1 ≤ a :=
    le_max_right _ _
  refine ⟨a - ((A.test ()).workingAnchor - R.backstep), a, T + 1, ?_, by ring, by linarith,
    hafit, haw, by linarith, by linarith, ?_, ?_, ?_⟩
  · linarith
  · intro u hu
    exact hready u (by linarith)
  · intro left hleft
    exact hregular left (by linarith)
  · intro col hcol
    exact hfront col (by linarith)

end Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns
