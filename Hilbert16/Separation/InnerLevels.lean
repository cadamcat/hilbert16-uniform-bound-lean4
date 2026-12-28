import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.CoupledPieceGrowth
import Hilbert16.Separation.Pending.CoupledValueNearBand
import Hilbert16.Separation.Pending.OuterCoupledGrowth
/-!
# Inner levels of the coupled growth induction

The level-`q` good-contour domain and the prior, propagated and safe-column
growth statements at an inner level `q < p`. Each holds past a fixed width after the member's start at
the points where one threshold over the family's expressions is ready (its far position and clock
positions, read at the point). Source: 03-separation.tex:435–500; 04-calculus.tex:59–68.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The level-`q` good-contour domain: past the common start, below the good
contours of band `q` on both lateral sides of the real ray.
Source: 03-separation.tex:462–468. -/
def innerGoodDomain {P : FreePath F} (geometry : AngularGeometry P) (q : Fin m) : Set ℂ :=
  {z | geometry.commonStart < z.re ∧
    ∀ sign, signedHeight sign z < (geometry.room sign q).good z.re}

/-- The index following an inner level. -/
def innerNext (p q : Fin m) (hq : q < p) : Fin m :=
  ⟨q.val + 1, by have := p.isLt; have : q.val < p.val := hq; omega⟩

/-- The prior growth at an inner level: `O(Re Ẑ_q)` plus the entering path
constant past a backstep from the window start, and `O(Re Ẑ_q)` on columns that are safe for
the raw packets. Source: 03-separation.tex:91–112, 443–447, 450–458. -/
def InnerPriorGrowth (G : CoupledFamily A E p ell) (M : CoupledInnerProxies G)
    (q : Fin m) : Prop :=
  ∃ (K s : ℝ) (H : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    (∀ i z, z ∈ innerGoodDomain (A.test i).geometry q →
      (A.test i).workingAnchor - R.backstep + s ≤ z.re → H.Ready (A.test i).path z.re →
      logPlusNorm (fullCoupledValue G i z) ≤
        K * (M.scale i q z).re + K * (1 + (A.test i).path.enteringExceptional q)) ∧
    (∀ i u, (A.test i).workingAnchor - R.backstep + s ≤ u → H.Ready (A.test i).path u →
      SafeColumn (E i) G.bounds.threshold G.bounds.constant u →
      ∀ z ∈ innerGoodDomain (A.test i).geometry q, z.re = u →
        logPlusNorm (fullCoupledValue G i z) ≤ K * (M.scale i q z).re + K)

/-- The propagated growth at an inner level: `log⁺|G| ≤ C Re Ẑ_{q+1} + C D_q`
on the level-`q` good-contour domain past a backstep from the window start.
Source: 03-separation.tex:91–112, 450–481. -/
def InnerLevelGrowth (G : CoupledFamily A E p ell) (M : CoupledInnerProxies G)
    (q : Fin m) (hq : q < p) : Prop :=
  ∃ (K s : ℝ) (H : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    ∀ i z, z ∈ innerGoodDomain (A.test i).geometry q →
      (A.test i).workingAnchor - R.backstep + s ≤ z.re → H.Ready (A.test i).path z.re →
      logPlusNorm (fullCoupledValue G i z) ≤
        K * (M.scale i (innerNext p q hq) z).re + K * (A.test i).path.exceptional q

/-- The safe-column improvement at an inner level: on every column that is
safe for the raw packets, `log⁺|G| ≤ C Re Ẑ_{q+1}` on the level-`q`
good-contour domain past a backstep from the window start.
Source: 03-separation.tex:91–112, 483–497. -/
def InnerLevelSafe (G : CoupledFamily A E p ell) (M : CoupledInnerProxies G)
    (q : Fin m) (hq : q < p) : Prop :=
  ∃ (K s : ℝ) (H : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    ∀ i u, (A.test i).workingAnchor - R.backstep + s ≤ u → H.Ready (A.test i).path u →
      SafeColumn (E i) G.bounds.threshold G.bounds.constant u →
      ∀ z ∈ innerGoodDomain (A.test i).geometry q, z.re = u →
        logPlusNorm (fullCoupledValue G i z) ≤ K * (M.scale i (innerNext p q hq) z).re

/-- The prior growth at an inner level past a width at most `S` from the window start (`InnerPriorGrowth` with its
width bounded). Source: 03-separation.tex:91–112, 443–447, 450–458. -/
def InnerPriorGrowthWithin (G : CoupledFamily A E p ell) (M : CoupledInnerProxies G)
    (q : Fin m) (S : ℝ) : Prop :=
  ∃ (K s : ℝ) (H : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ s ≤ S ∧
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    (∀ i z, z ∈ innerGoodDomain (A.test i).geometry q →
      (A.test i).workingAnchor - R.backstep + s ≤ z.re → H.Ready (A.test i).path z.re →
      logPlusNorm (fullCoupledValue G i z) ≤
        K * (M.scale i q z).re + K * (1 + (A.test i).path.enteringExceptional q)) ∧
    (∀ i u, (A.test i).workingAnchor - R.backstep + s ≤ u → H.Ready (A.test i).path u →
      SafeColumn (E i) G.bounds.threshold G.bounds.constant u →
      ∀ z ∈ innerGoodDomain (A.test i).geometry q, z.re = u →
        logPlusNorm (fullCoupledValue G i z) ≤ K * (M.scale i q z).re + K)

/-- The propagated growth at an inner level past a width at most `S` from the window start (`InnerLevelGrowth` with
its width bounded). Source: 03-separation.tex:91–112, 450–481. -/
def InnerLevelGrowthWithin (G : CoupledFamily A E p ell) (M : CoupledInnerProxies G)
    (q : Fin m) (hq : q < p) (S : ℝ) : Prop :=
  ∃ (K s : ℝ) (H : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ s ≤ S ∧
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    ∀ i z, z ∈ innerGoodDomain (A.test i).geometry q →
      (A.test i).workingAnchor - R.backstep + s ≤ z.re → H.Ready (A.test i).path z.re →
      logPlusNorm (fullCoupledValue G i z) ≤
        K * (M.scale i (innerNext p q hq) z).re + K * (A.test i).path.exceptional q

/-- The safe-column improvement at an inner level past a width at most `S` from the window start (`InnerLevelSafe`
with its width bounded). Source: 03-separation.tex:91–112, 483–497. -/
def InnerLevelSafeWithin (G : CoupledFamily A E p ell) (M : CoupledInnerProxies G)
    (q : Fin m) (hq : q < p) (S : ℝ) : Prop :=
  ∃ (K s : ℝ) (H : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ s ≤ S ∧
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
    ∀ i u, (A.test i).workingAnchor - R.backstep + s ≤ u → H.Ready (A.test i).path u →
      SafeColumn (E i) G.bounds.threshold G.bounds.constant u →
      ∀ z ∈ innerGoodDomain (A.test i).geometry q, z.re = u →
        logPlusNorm (fullCoupledValue G i z) ≤ K * (M.scale i (innerNext p q hq) z).re

section Within

variable {G : CoupledFamily A E p ell} {M : CoupledInnerProxies G} {q : Fin m} {S : ℝ}

theorem InnerPriorGrowthWithin.prior (h : InnerPriorGrowthWithin G M q S) : InnerPriorGrowth G M q :=
  by obtain ⟨K, s, H, hK, hs, -, hH, h₁, h₂⟩ := h; exact ⟨K, s, H, hK, hs, hH, h₁, h₂⟩

theorem InnerPriorGrowth.within (h : InnerPriorGrowth G M q) : ∃ S, InnerPriorGrowthWithin G M q S :=
  by obtain ⟨K, s, H, hK, hs, hH, h₁, h₂⟩ := h; exact ⟨s, K, s, H, hK, hs, le_rfl, hH, h₁, h₂⟩

theorem InnerLevelGrowthWithin.growth {hq : q < p} (h : InnerLevelGrowthWithin G M q hq S) :
    InnerLevelGrowth G M q hq :=
  by obtain ⟨K, s, H, hK, hs, -, hH, h₁⟩ := h; exact ⟨K, s, H, hK, hs, hH, h₁⟩

theorem InnerLevelGrowth.within {hq : q < p} (h : InnerLevelGrowth G M q hq) :
    ∃ S, InnerLevelGrowthWithin G M q hq S :=
  by obtain ⟨K, s, H, hK, hs, hH, h₁⟩ := h; exact ⟨s, K, s, H, hK, hs, le_rfl, hH, h₁⟩

theorem InnerLevelSafeWithin.safe {hq : q < p} (h : InnerLevelSafeWithin G M q hq S) :
    InnerLevelSafe G M q hq :=
  by obtain ⟨K, s, H, hK, hs, -, hH, h₁⟩ := h; exact ⟨K, s, H, hK, hs, hH, h₁⟩

theorem InnerLevelSafe.within {hq : q < p} (h : InnerLevelSafe G M q hq) :
    ∃ S, InnerLevelSafeWithin G M q hq S :=
  by obtain ⟨K, s, H, hK, hs, hH, h₁⟩ := h; exact ⟨s, K, s, H, hK, hs, le_rfl, hH, h₁⟩

theorem InnerPriorGrowthWithin.mono {S' : ℝ} (h : InnerPriorGrowthWithin G M q S) (le : S ≤ S') :
    InnerPriorGrowthWithin G M q S' :=
  by obtain ⟨K, s, H, hK, hs, hS, hH, h₁, h₂⟩ := h; exact ⟨K, s, H, hK, hs, hS.trans le, hH, h₁, h₂⟩

theorem InnerLevelGrowthWithin.mono {hq : q < p} {S' : ℝ} (h : InnerLevelGrowthWithin G M q hq S) (le : S ≤ S') :
    InnerLevelGrowthWithin G M q hq S' :=
  by obtain ⟨K, s, H, hK, hs, hS, hH, h₁⟩ := h; exact ⟨K, s, H, hK, hs, hS.trans le, hH, h₁⟩

theorem InnerLevelSafeWithin.mono {hq : q < p} {S' : ℝ} (h : InnerLevelSafeWithin G M q hq S) (le : S ≤ S') :
    InnerLevelSafeWithin G M q hq S' :=
  by obtain ⟨K, s, H, hK, hs, hS, hH, h₁⟩ := h; exact ⟨K, s, H, hK, hs, hS.trans le, hH, h₁⟩

end Within

end Hilbert16.Separation
