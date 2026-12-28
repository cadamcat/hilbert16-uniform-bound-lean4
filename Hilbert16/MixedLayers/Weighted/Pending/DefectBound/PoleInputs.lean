import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Pole margins for neighbouring-bin input bounds -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Every band has an admissible margin for the neighbouring-bin estimate.
Its logarithm is bounded on the full room by the current scale and entering allowance. -/
theorem pole_inputs (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (j : Fin m) (hlead : X.lead < j) (Rw : PacketRequest m n k b)
    (hW : 2 + X.extraWeight ≤ Rw.minimumSideWeight) (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ Ka : ℝ, 0 ≤ Ka ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b Rw,
        ChartControlledTest X.extension X.boxRoom M pw εm T → ChartTestRooms X.extension T →
        ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
            (j ≤ X.binNode → (X.poleRatio ν hν).Regular ((X.basePres ν hν).pointAt j.val (T.input z)) ∧
              poleRatioSector (X.poleInverseRadius ν hν)
                ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val (T.input z))) ∧
              (X.poleLattices ν hν j.val).Separated
                ((X.poleRatio ν hν).value ((X.basePres ν hν).pointAt j.val (T.input z))) δ) ∧
            Real.log δ⁻¹ ≤ Ka *
              ((((T.geometry.determination sign j).scale j z).re) + T.path.enteringExceptional j) := by
  by_cases hmer : j ≤ X.binNode
  · obtain ⟨Hreg, hHreg, hreg⟩ := X.pole_band ν hν j hlead hmer Rw hW M pw εm
    obtain ⟨Ka, Hangle, hKa, hHangle, hangle⟩ :=
      X.pole_angular ν hν j hlead hmer Rw hW M pw εm
    let H : RateThreshold m := ⟨Hreg.comparisons ++ Hangle.comparisons⟩
    refine ⟨Ka, hKa, H, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hHreg e he
      · exact hHangle e he
    intro T hcontrol hrooms sign z hz hready
    have hreadyReg : Hreg.Ready T.path z.re := fun e he =>
      hready e (List.mem_append_left _ he)
    have hreadyAngle : Hangle.Ready T.path z.re := fun e he =>
      hready e (List.mem_append_right _ he)
    obtain ⟨hregular, hsector⟩ := hreg T hcontrol sign z hz hreadyReg hrooms
    obtain ⟨δ, hδ, hδ1, hsep, hlog, hfringe⟩ := hangle T hcontrol sign z hz hreadyAngle hrooms
    refine ⟨δ, hδ, hδ1, fun _ => ⟨hregular, hsector, hsep⟩, ?_⟩
    nlinarith
  · refine ⟨0, le_rfl, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      simp at he
    intro T hcontrol hrooms sign z hz hready
    refine ⟨1, one_pos, le_rfl, ?_, ?_⟩
    · intro hj
      exact (hmer hj).elim
    · simp

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
