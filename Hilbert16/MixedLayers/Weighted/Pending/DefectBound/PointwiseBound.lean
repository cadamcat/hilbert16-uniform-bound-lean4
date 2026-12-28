import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.LocalJetBound
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.NeighbourJets
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.WeightedDifference
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueSmooth
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
/-! # Independent defects from neighbouring frozen extractions -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

theorem raw_neighbour_norm (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : Fin m) (α : Space j.val) (p : ℤ) (x : ComplexSpace (n + k))
    (h₀ : x ∈ (X.rawPres ν hν (bandStage X.binNode j.val) p).extractDomain j.val)
    (h₁ : x ∈ (X.rawPres ν hν (bandStage X.binNode j.val) (p + 1)).extractDomain j.val)
    (v : List (ComplexDerivativeSlot (n + k))) :
    ‖complexIndependentJet v (fun y =>
      (X.rawPres ν hν (bandStage X.binNode j.val) (p + 1)).extract j.val j.isLt.le α y -
        (X.rawPres ν hν (bandStage X.binNode j.val) p).extract j.val j.isLt.le α y) x‖ =
      ‖complexIndependentJet v (neighbourDifference X ν hν j α p) x‖ := by
  let P₀ := X.rawPres ν hν (bandStage X.binNode j.val) p
  let P₁ := X.rawPres ν hν (bandStage X.binNode j.val) (p + 1)
  let U := P₀.extractDomain j.val ∩ P₁.extractDomain j.val
  have hU : IsOpen U := (P₀.isOpen_extractDomain j.val).inter (P₁.isOpen_extractDomain j.val)
  have hx : x ∈ U := ⟨h₀, h₁⟩
  have ha₀ := (P₀.analyticOnNhd_extract j.val j.isLt.le α).mono
    (show U ⊆ P₀.extractDomain j.val from Set.inter_subset_left)
  have ha₁ := (P₁.analyticOnNhd_extract j.val j.isLt.le α).mono
    (show U ⊆ P₁.extractDomain j.val from Set.inter_subset_right)
  have hs₀ : ContDiffOn ℝ (⊤ : ℕ∞) (P₀.extract j.val j.isLt.le α) U :=
    (ha₀.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have hs₁ : ContDiffOn ℝ (⊤ : ℕ∞) (P₁.extract j.val j.isLt.le α) U :=
    (ha₁.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  calc
    _ = ‖complexIndependentJet v (fun y =>
        P₀.extract j.val j.isLt.le α y - P₁.extract j.val j.isLt.le α y) x‖ := by
      rw [jet_sub hU hs₁ hs₀ v hx, jet_sub hU hs₀ hs₁ v hx]
      exact norm_sub_rev _ _
    _ = ‖complexIndependentJet v (neighbourDifference X ν hν j α p) x‖ := by
      have heq : (fun y => P₀.extract j.val j.isLt.le α y -
          P₁.extract j.val j.isLt.le α y) = neighbourDifference X ν hν j α p := by
        funext y
        dsimp only [P₀, P₁, neighbourDifference]
        rw [raw_extract_eq, raw_extract_eq]
      rw [heq]

/-- A common bound for the two adjacent frozen differences, together with common
weight jets, controls every independent defect of the weighted extraction. -/
theorem independent_of_neighbour_jets (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : Fin m) (α : Space j.val) (p : ℤ) (x : ComplexSpace (n + k))
    (hx : x ∈ X.binAnnulus p)
    (hminus : x ∈ (X.rawPres ν hν (bandStage X.binNode j.val) (p - 1)).extractDomain j.val)
    (hmid : x ∈ (X.rawPres ν hν (bandStage X.binNode j.val) p).extractDomain j.val)
    (hplus : x ∈ (X.rawPres ν hν (bandStage X.binNode j.val) (p + 1)).extractDomain j.val)
    (J : ℕ) (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length + 1 ≤ J)
    (i : Fin (n + k)) (Mw Md : ℝ) (hMw : 0 ≤ Mw) (hMd : 0 ≤ Md)
    (hweight : ∀ q : ℤ, ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ J →
      ‖complexIndependentJet v (fun y => (X.weight q y : ℂ)) x‖ ≤ Mw)
    (hleft : ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ J →
      ‖complexIndependentJet v (neighbourDifference X ν hν j α (p - 1)) x‖ ≤ Md)
    (hright : ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ J →
      ‖complexIndependentJet v (neighbourDifference X ν hν j α p) x‖ ≤ Md) :
    ‖inputDefect i (complexIndependentJet w
        (X.weightedValue ν hν (bandStage X.binNode j.val) j.val j.isLt.le α)) x‖ ≤
      6 * correctionProductConstant w i * Mw * Md := by
  apply weighted_independent_defect X ν hν (bandStage X.binNode j.val) j α p x
    hx hminus hmid hplus w i Mw Md hMw hMd
    (fun q v hv => hweight q v (hv.trans hw))
  · intro v hv
    have heq := raw_neighbour_norm X ν hν j α (p - 1) x hminus
      (by simpa using hmid) v
    have heq' : ‖complexIndependentJet v (fun y =>
        (X.rawPres ν hν (bandStage X.binNode j.val) p).extract j.val j.isLt.le α y -
          (X.rawPres ν hν (bandStage X.binNode j.val) (p - 1)).extract j.val j.isLt.le α y) x‖ =
        ‖complexIndependentJet v (neighbourDifference X ν hν j α (p - 1)) x‖ := by
      simpa using heq
    exact heq'.le.trans (hleft v (hv.trans hw))
  · intro v hv
    exact (raw_neighbour_norm X ν hν j α p x hmid hplus v).le.trans
      (hright v (hv.trans hw))

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
