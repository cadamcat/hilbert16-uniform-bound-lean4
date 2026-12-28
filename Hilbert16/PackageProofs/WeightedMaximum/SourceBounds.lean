import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WeightedMaximum.DefectCalculus
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.PackageProofs.WeightedMaximum.WeightedDefect
/-!
# The actual weighted source amplitude

The finite original source budget and weighted height give one amplitude
for the actual zero-extended defect. Scale damping stays explicit, so no
sign condition or further readiness threshold is introduced here.
Source: 03-separation.tex:823–853.
-/

noncomputable section

namespace Hilbert16.PackageProofs.WeightedMaximum

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual defect has the common finite-source height amplitude with
its full scale damping. Source: 03-separation.tex:823–853. -/
theorem norm_weightedSource_le_height_with_damping (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (ratios : CoupledSourceRatios G B)
    (i : ι) (left H D : ℝ) (hH : 0 < H)
    (hbarrier : DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hwin : (A.test i).workingAnchor - R.backstep ≤ left)
    (z : ℂ) :
    ‖weightedSource B i left H D z‖ ≤
      ((G.sourceCount : ℝ) * G.commonBound) *
        Real.exp (sSup (sourceHeightSet B i left H G.sourcePrecision)) *
          Real.exp (-D * (B.scale i p z).re) := by
  classical
  let U := B.domain i ∩ {w : ℂ | left < w.re}
  let s := sSup (sourceHeightSet B i left H G.sourcePrecision)
  let termBound := G.commonBound * (Real.exp s * Real.exp (-D * (B.scale i p z).re))
  have htermBound : 0 ≤ termBound :=
    mul_nonneg G.commonBound_positive.le (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  by_cases hz : z ∈ U
  · obtain ⟨sign, hsign⟩ := hz.1
    have hterm (q : Fin (G.packet i sign).sourceCount) :
        ‖Complex.exp ((H : ℂ) * B.barrier i z - (D : ℂ) * B.scale i p z) *
          ((G.packet i sign).source q).value z‖ ≤ termBound := by
      by_cases hzero : ((G.packet i sign).source q).value z = 0
      · simpa only [hzero, mul_zero, norm_zero] using htermBound
      · have hcost := proxy_source_cost_positive B hsign hzero
        have hsource := norm_gauged_source_le_source_height B ratios left H D G.sourcePrecision
          hH G.sourcePrecision_positive le_rfl hsign hz.2 hzero
        have hspare : Real.exp (-(G.sourcePrecision / 2) *
            ((G.packet i sign).source q).cost z) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          exact mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (div_nonneg G.sourcePrecision_positive.le (by norm_num))) hcost.le
        calc
          _ ≤ G.commonBound * (Real.exp s *
              Real.exp (-(G.sourcePrecision / 2) * ((G.packet i sign).source q).cost z) *
                Real.exp (-D * (B.scale i p z).re)) := hsource
          _ ≤ G.commonBound * (Real.exp s * 1 * Real.exp (-D * (B.scale i p z).re)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hspare (Real.exp_nonneg _))
              (Real.exp_nonneg _)) G.commonBound_positive.le
          _ = termBound := by dsimp [termBound]; ring
    rw [weightedSource_eq_finite_sum Q B left H D hbarrier hwin hsign hz.2, Finset.mul_sum]
    calc
      _ ≤ ∑ q, ‖Complex.exp ((H : ℂ) * B.barrier i z - (D : ℂ) * B.scale i p z) *
          ((G.packet i sign).source q).value z‖ := norm_sum_le _ _
      _ ≤ ∑ _q : Fin (G.packet i sign).sourceCount, termBound :=
        Finset.sum_le_sum fun q _ => hterm q
      _ = ((G.packet i sign).sourceCount : ℝ) * termBound := by simp
      _ ≤ (G.sourceCount : ℝ) * termBound := mul_le_mul_of_nonneg_right
        (by exact_mod_cast G.source_count i sign) htermBound
      _ = _ := by dsimp [termBound, s]; ring
  · rw [weightedSource, indicator_of_notMem hz, norm_zero]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le) (Real.exp_nonneg _))
      (Real.exp_nonneg _)

end Hilbert16.PackageProofs.WeightedMaximum
