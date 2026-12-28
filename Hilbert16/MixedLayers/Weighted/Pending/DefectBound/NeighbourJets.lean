import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.FiniteDecay
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.WeightJets
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Common neighbouring-bin estimates for a finite jet order -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

def neighbourDifference (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : Fin m) (α : Space j.val) (p : ℤ) (x : ComplexSpace (n + k)) : ℂ :=
  (X.pres ν hν (bandStage X.binNode j.val) p).extract j.val j.isLt.le α x -
    (X.pres ν hν (bandStage X.binNode j.val) (p + 1)).extract j.val j.isLt.le α x

def NeighbourInput (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : Fin m) (Kr : ℝ) (p : ℤ) (W δ : ℝ) (x : ComplexSpace (n + k)) : Prop :=
  1 ≤ W ∧ 0 < δ ∧ δ ≤ 1 ∧
    (j ≤ X.binNode → (X.poleRatio ν hν).Regular ((X.basePres ν hν).pointAt j.val x) ∧
      poleRatioSector (X.poleInverseRadius ν hν)
        ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val x)) ∧
      (X.poleLattices ν hν j.val).Separated
        ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val x)) δ) ∧
    complexOrdinaryPart x ∈ X.boxRoom ∧
    x ∈ (X.pres ν hν (bandStage X.binNode j.val) p).extractDomain j.val ∧
    x ∈ (X.pres ν hν (bandStage X.binNode j.val) (p + 1)).extractDomain j.val ∧
    binModulus X.baseExtension X.binNode x ∈ binRange p ∧
    (∀ t, ‖(X.basePres ν hν).shifted j.val t x‖ ≤ W) ∧
    (∀ l : Fin m, j.val ≤ l.val → ‖flagScales X.baseExtension x l‖ ≤ W) ∧
    ∀ node l, X.sourceMechanism j.val = some (node, some l) →
      (flagScales X.baseExtension x l).re ≤
        Kr * (Kr + (flagComplexClock X.baseExtension
          (A.clockExpression (otherMixedClock X.poleDominant))
          (X.baseData.clock (otherMixedClock X.poleDominant)) x).re)

/-- The bin threshold, pole-loss order, prefactor and positive precision are common
to all independent words of a prescribed finite length. -/
theorem neighbour_jets (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : Fin m) (α : Space j.val) (J : ℕ) (Kr : ℝ) (hKr : 0 < Kr)
    (hlead : X.lead < j) (hbin : j.val < X.binLimit) :
    ∃ (p₀ : ℤ) (Kc ac : ℝ) (N : ℕ), 0 ≤ Kc ∧ 0 < ac ∧
      ∀ (p : ℤ), p₀ ≤ p → ∀ W δ x,
        NeighbourInput X ν hν j Kr p W δ x →
        (∀ node cos, X.sourceMechanism j.val = some (node, cos) →
          0 ≤ mechanismCost X.baseExtension node cos x) →
        ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ J →
          ‖complexIndependentJet v (neighbourDifference X ν hν j α p) x‖ ≤
            match X.sourceMechanism j.val with
            | none => 0
            | some (node, cos) =>
              Kc * δ⁻¹ ^ N * W ^ N * Real.exp (-(ac * mechanismCost X.baseExtension node cos x)) := by
  classical
  choose pbase Kbase abase Nbase ha hb using
    fun v : List (ComplexDerivativeSlot (n + k)) =>
      X.neighbour_close ν hν j α v Kr hKr hlead hbin
  let vs := (wordsOfLengthAtMost (d := n + k) J).toList
  obtain ⟨ac, Kc, N, p₀, hac, hKc, hconstants⟩ :=
    finite_decay_constants vs abase Kbase Nbase pbase (fun v _ => ha v)
  refine ⟨p₀, Kc, ac, N, hKc, hac, ?_⟩
  intro p hp W δ x hinput hcost v hv
  have hvmem : v ∈ vs := by simp [vs, wordsOfLengthAtMost, hv]
  have hbase : pbase v ≤ p := (hconstants v hvmem).1.trans hp
  rcases hinput with ⟨hW, hδ, hδ1, hpole, hbox, hdom₁, hdom₂, hrange, hshift, hscale, hclock⟩
  have hraw := hb v p hbase W δ x hW hδ hδ1 hpole hbox hdom₁ hdom₂ hrange hshift hscale hclock
  change ‖complexIndependentJet v (neighbourDifference X ν hν j α p) x‖ ≤ _ at hraw
  cases hsrc : X.sourceMechanism j.val with
  | none => simpa only [hsrc] using hraw
  | some q =>
    rcases q with ⟨node, cos⟩
    have hdec := (hconstants v hvmem).2 W δ
      (mechanismCost X.baseExtension node cos x) hW hδ hδ1 (hcost node cos hsrc)
    simpa only [hsrc] using hraw.trans (by simpa only [hsrc] using hdec)

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
