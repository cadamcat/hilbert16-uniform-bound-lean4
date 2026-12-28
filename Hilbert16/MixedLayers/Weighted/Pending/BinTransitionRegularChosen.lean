import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinTransitionJoint
import Hilbert16.MixedLayers.Weighted.Pending.ExtractTransitionRooms
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-!
# The bin transition with the degrees the plans reserve
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Joint analytic-domain and value bounds at the degrees reserved by the plan.
Source: `08-mixed.tex:646–675,1132–1155,1216–1224`. -/
theorem MixedWeightedChart.bin_transition_regular_chosen (X : MixedWeightedChart word A) (tr : TransitionRequest m)
    (hν : 0 ≤ X.charge tr.prefixValues) (hl : X.lead.val < tr.band.val) (hb : tr.band.val < X.binLimit) :
    ∃ (N : ℕ) (Cst ρ M C₀ ε₀ e₀ : ℝ), 0 ≤ Cst ∧ 0 ≤ M ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 < e₀ ∧
      (∀ q ∈ (X.basePres (X.charge tr.prefixValues) hν).droppedPairs tr.band.val tr.band.isLt tr.prefixValues (max 0 tr.budget + 1) N,
        (max 0 tr.budget + 1) ≤ (X.basePres (X.charge tr.prefixValues) hν).nodeExponent tr.band.val tr.band.isLt (q.1 + q.2)) ∧
      ∀ (p : ℤ) (terms : Finset ℝ), (∀ a ∈ terms, a < (max 0 tr.budget + 1)) →
        (∀ a, a < (max 0 tr.budget + 1) → (∃ β, (X.basePres (X.charge tr.prefixValues) hν).Matches (tr.band.val + 1) tr.band.isLt (Fin.snoc tr.prefixValues a) β) → a ∈ terms) →
        ∀ (x₀ : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
          x₀ ∈ (X.pres (X.charge tr.prefixValues) hν (bandStage X.binNode tr.band.val) p).extractDomain tr.band.val →
          complexOrdinaryPart x₀ ∈ X.boxRoom →
          (∀ l : Fin m, tr.band.val ≤ l.val → ‖flagScales X.baseExtension x₀ l‖ ≤ W) →
          (tr.band.val ≤ X.binNode.val → (X.poleRatio (X.charge tr.prefixValues) hν).Regular ((X.basePres (X.charge tr.prefixValues) hν).pointAt tr.band.val x₀) ∧
            poleRatioSector (X.poleInverseRadius (X.charge tr.prefixValues) hν)
              ((X.poleRatio (X.charge tr.prefixValues) hν).value ((X.basePres (X.charge tr.prefixValues) hν).pointAt tr.band.val x₀)) ∧
            (X.poleLattices (X.charge tr.prefixValues) hν tr.band.val).Separated
              ((X.poleRatio (X.charge tr.prefixValues) hν).value ((X.basePres (X.charge tr.prefixValues) hν).pointAt tr.band.val x₀)) delta ∧
            ‖(X.poleRatio (X.charge tr.prefixValues) hν).value ((X.basePres (X.charge tr.prefixValues) hν).pointAt tr.band.val x₀)‖ ≤ W ∧
            ∃ delta' : ℝ, 0 < delta' ∧
              (X.poleLattices (X.charge tr.prefixValues) hν tr.band.val).Separated
                ((X.poleRatio (X.charge tr.prefixValues) hν).value ((X.basePres (X.charge tr.prefixValues) hν).pointAt tr.band.val x₀)) delta' ∧
              X.detuning (X.charge tr.prefixValues) hν tr.band.val x₀ ≤ e₀ * delta') →
          (∀ t, ¬ (X.basePres (X.charge tr.prefixValues) hν).Early tr.band.val t → ‖(X.basePres (X.charge tr.prefixValues) hν).argument t x₀‖ ≤ e₀) →
          (∀ t, (X.basePres (X.charge tr.prefixValues) hν).Current tr.band.val t →
            ‖(X.basePres (X.charge tr.prefixValues) hν).argument t x₀‖ ≤ ρ * (delta / W) ^ (X.binDegrees tr).2 / 4) →
          (∀ t, ‖(X.basePres (X.charge tr.prefixValues) hν).shifted (tr.band.val + 1) t x₀‖ ≤ W) →
          ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m (X.binDegrees tr).2 C₀ ε₀ 0 W 0 delta),
          binModulus X.baseExtension X.binNode x ∈ binRange p →
          x ∈ (X.pres (X.charge tr.prefixValues) hν (bandStage X.binNode tr.band.val) p).extractDomain tr.band.val ∧
          x ∈ (X.pres (X.charge tr.prefixValues) hν (bandStage X.binNode tr.band.val) p).extractDomain (tr.band.val + 1) ∧
          ‖(X.pres (X.charge tr.prefixValues) hν (bandStage X.binNode tr.band.val) p).extract tr.band.val tr.band.isLt.le tr.prefixValues x -
              ∑ a ∈ terms, Complex.exp (-(a : ℂ) * flagScales X.baseExtension x ⟨tr.band.val, tr.band.isLt⟩) *
                (X.pres (X.charge tr.prefixValues) hν (bandStage X.binNode tr.band.val) p).extract (tr.band.val + 1) tr.band.isLt (Fin.snoc tr.prefixValues a) x‖ ≤
            Cst * M * delta⁻¹ ^ (X.binDegrees tr).2 * (W / (ρ * delta ^ (X.binDegrees tr).2)) ^ (X.binDegrees tr).1 *
              ∑ q ∈ (X.basePres (X.charge tr.prefixValues) hν).droppedPairs tr.band.val tr.band.isLt tr.prefixValues (max 0 tr.budget + 1) N,
                ‖Complex.exp (-((X.basePres (X.charge tr.prefixValues) hν).nodeExponent tr.band.val tr.band.isLt (q.1 + q.2) : ℂ) *
                  flagScales X.baseExtension x ⟨tr.band.val, tr.band.isLt⟩)‖ := by
  set hex := X.bin_transition_regular (X.charge tr.prefixValues) hν tr.band.val tr.band.isLt hl hb
    tr.prefixValues (max 0 tr.budget + 1)
  have hdeg : X.binDegrees tr = (hex.choose_spec.choose, hex.choose_spec.choose_spec.choose) := by
    unfold MixedWeightedChart.binDegrees
    rw [dif_pos (And.intro hν (And.intro hl hb))]
  refine ⟨hex.choose, ?_⟩
  rw [hdeg]
  exact hex.choose_spec.choose_spec.choose_spec


end Hilbert16.MixedLayers
