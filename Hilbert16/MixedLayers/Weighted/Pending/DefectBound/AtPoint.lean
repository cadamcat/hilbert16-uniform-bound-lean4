import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.ChartInputs
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.Evaluation
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.LocalJetBound
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.NeighbourJets
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.PointwiseBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightedJetIdentity
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Weighted defects at an input in three active bins -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The two active neighbouring-bin bounds control every evaluated direction,
with only a fixed product-rule factor and the input-derivative budget. -/
theorem weighted_at_point (X : MixedWeightedChart word A) (array : PairedArray m n b)
    {Rw : PacketRequest m n k b} (T : PacketTest F n b Rw)
    (seed E' : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    (hE : ChartReevaluation (X.jet array) X.nodes_pos T seed E')
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : Rw.RequestedMainLabel sign ⟨j.castSucc, α⟩) (hp : X.LabelWeighted array sign j α)
    (hν : 0 ≤ X.charge α) (J : ℕ) (w : List (ComplexDerivativeSlot (n + k)))
    (hw : w.length + 1 ≤ J) (direction : DefectDirection (n + k))
    (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain)
    (admitted : z ∈ E'.domain sign ⟨j.castSucc, α⟩)
    (Kr : ℝ) (p₀ : ℤ) (W δ B Mw Md Pd : ℝ) (Nd : ℕ)
    (hW : 1 ≤ W) (hB : 0 ≤ B) (hMw : 0 ≤ Mw) (hMd : 0 ≤ Md) (hPd : 0 ≤ Pd)
    (hCorr : ∀ t : Fin (n + k), correctionProductConstant w t ≤ B)
    (hlarge : (2 : ℝ) ^ (p₀ + 2) ≤ binModulus X.extension X.binNode (T.input z))
    (hinput : ∀ q : ℤ,
      T.input z ∈ (X.pres (X.charge α) hν (bandStage X.binNode j.val) q).extractDomain j.val →
      T.input z ∈ (X.pres (X.charge α) hν (bandStage X.binNode j.val) (q + 1)).extractDomain j.val →
      binModulus X.baseExtension X.binNode (T.input z) ∈ binRange q →
      NeighbourInput X (X.charge α) hν j Kr q W δ (T.input z))
    (hclose : ∀ q : ℤ, p₀ ≤ q → NeighbourInput X (X.charge α) hν j Kr q W δ (T.input z) →
      ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ J →
        ‖complexIndependentJet v (neighbourDifference X (X.charge α) hν j α q) (T.input z)‖ ≤ Md)
    (hweight : ∀ q : ℤ, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ J →
      ‖complexIndependentJet v (fun y => (X.weight q y : ℂ)) (T.input z)‖ ≤ Mw)
    (hderiv : ∀ t : Fin (n + k), (∀ q : Fin k, t = Fin.natAdd n q → j ≤ F.freeNode q) →
      ‖deriv T.input z t‖ ≤ Pd * W ^ Nd) :
    ‖liftedDefect (E'.raw sign ⟨j.castSucc, α⟩) w direction z‖ ≤
      (1 + ((n + k : ℕ) : ℝ) * Pd) * (6 * B * Mw * Md) * W ^ Nd := by
  have hweighted := (X.weighted_jet_eq array hE hmem hp admitted).1 hν
  obtain ⟨p, hdom⟩ := Set.mem_iUnion.mp hweighted.1
  rcases hdom with ⟨hABC, hplus⟩
  rcases hABC with ⟨hAB, hmid⟩
  rcases hAB with ⟨hAnn, hminus⟩
  have hp₀ : p₀ ≤ p - 1 := far_bin_index hAnn.2 hlarge
  have hp₀' : p₀ ≤ p := by omega
  have hbaseMinus := raw_extractDomain_subset X (X.charge α) hν
    (bandStage X.binNode j.val) (p - 1) j.val hminus
  have hbaseMid := raw_extractDomain_subset X (X.charge α) hν
    (bandStage X.binNode j.val) p j.val hmid
  have hbasePlus := raw_extractDomain_subset X (X.charge α) hν
    (bandStage X.binNode j.val) (p + 1) j.val hplus
  have hinputMinus := hinput (p - 1) hbaseMinus (by simpa using hbaseMid)
    (binOpen_subset_binRange (p := p) (q := p - 1) (by omega) hAnn.2)
  have hinputMid := hinput p hbaseMid hbasePlus
    (binOpen_subset_binRange (p := p) (q := p) (by omega) hAnn.2)
  have hleft := hclose (p - 1) hp₀ hinputMinus
  have hright := hclose p hp₀' hinputMid
  have hbound (t : Fin (n + k)) :
      ‖inputDefect t (complexIndependentJet w
        (X.weightedValue (X.charge α) hν (bandStage X.binNode j.val) j.val j.isLt.le α))
          (T.input z)‖ ≤ 6 * B * Mw * Md := by
    have h := independent_of_neighbour_jets X (X.charge α) hν j α p (T.input z)
      hAnn hminus hmid hplus J w hw t Mw Md hMw hMd hweight hleft hright
    apply h.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hCorr t) (by norm_num : (0 : ℝ) ≤ 6)) hMw) hMd
  exact evaluated_defect_le X array T seed E' hE sign j α hmem hp hν w direction z hz admitted
    (6 * B * Mw * Md) Pd W Nd (by positivity) hPd hW hbound hderiv

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
