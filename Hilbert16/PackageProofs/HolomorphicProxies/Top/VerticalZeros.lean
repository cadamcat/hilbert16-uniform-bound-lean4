import Mathlib.Topology.Order.IntermediateValue
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.BarrierAnalytic
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
/-!
# Vertical zeros between good contours and sides

The full closed interval from a good contour to its original side lies
inside the original room. A positive corrected barrier at the good contour
and a negative corrected barrier at the side force an interior zero.
Source: 03-separation.tex:413–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Opposite strict endpoint signs force a zero in the open interval. -/
theorem exists_zero_mem_Ioo_of_pos_of_neg {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (ha : 0 < f a) (hb : f b < 0) :
    ∃ v ∈ Ioo a b, f v = 0 := by
  obtain ⟨v, hv, hfv⟩ := intermediate_value_Icc' hab.le hf ⟨hb.le, ha.le⟩
  have hav : a < v := by
    by_contra h
    have heq : v = a := le_antisymm (le_of_not_gt h) hv.1
    rw [heq] at hfv
    linarith
  have hvb : v < b := by
    by_contra h
    have heq : v = b := le_antisymm hv.2 (le_of_not_gt h)
    rw [heq] at hfv
    linarith
  exact ⟨v, ⟨hav, hvb⟩, hfv⟩

/-- The closed good-to-side segment retains the original extra room. -/
theorem atHeight_mem_band_of_good_le_side {sign : Bool} (room : BandRoom sign)
    {u v : ℝ} (hu : room.start < u) (hv : v ∈ Icc (room.good u) (room.side u)) :
    atHeight sign u v ∈ room.domain := by
  have hord := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  apply (atHeight_mem_band_iff room u v).mpr
  exact ⟨hu, by linarith [hord.1, hv.1], by linarith [hord.2.2, hv.2]⟩

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Analyticity of the actual first-band barrier gives a zero strictly
between the old good contour and old side when their signs are opposite. -/
theorem firstBand_vertical_zero (E : PacketEvaluation C T) {p : Fin m} (hp : p.val = 0)
    {sign : Bool} {u W K : ℝ} {bias : ℂ → ℂ}
    (hu : (T.geometry.room sign p).start < u) (hhalf : -1 < u)
    (hbias : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (hfloor : ∀ v ∈ Icc ((T.geometry.room sign p).good u) ((T.geometry.room sign p).side u),
      3 ≤ (firstBandLog T p p (atHeight sign u v)).re)
    (hsmall : ∀ v ∈ Icc ((T.geometry.room sign p).good u) ((T.geometry.room sign p).side u),
      ‖bias (atHeight sign u v)‖ ≤ 1)
    (hpositive : 0 < (firstBandBiasedBarrier T p bias W K
      (atHeight sign u ((T.geometry.room sign p).good u))).re)
    (hnegative : (firstBandBiasedBarrier T p bias W K
      (atHeight sign u ((T.geometry.room sign p).side u))).re < 0) :
    ∃ v ∈ Ioo ((T.geometry.room sign p).good u) ((T.geometry.room sign p).side u),
      (firstBandBiasedBarrier T p bias W K (atHeight sign u v)).re = 0 := by
  have hord := (T.geometry.room sign p).ordered u hu
  have hc := (T.geometry.room sign p).collar_positive u hu
  have hs := (T.geometry.room sign p).side_positive u hu
  have hgoodside : (T.geometry.room sign p).good u < (T.geometry.room sign p).side u := by
    linarith [hord.2.1]
  have hheight : Continuous (atHeight sign u) := by
    unfold atHeight
    fun_prop
  apply exists_zero_mem_Ioo_of_pos_of_neg hgoodside ?_ hpositive hnegative
  intro v hv
  have hz := atHeight_mem_band_of_good_le_side (T.geometry.room sign p) hu hv
  have hbiasAt := hbias (atHeight sign u v) (by
    change -1 < (atHeight sign u v).re
    rwa [atHeight_re])
  have hbarrier := firstBandBiasedBarrier_analyticAt E hp ⟨sign, hz⟩ hbiasAt
    (hfloor v hv) (hsmall v hv) W K
  exact (Complex.continuous_re.continuousAt.comp
    (hbarrier.continuousAt.comp hheight.continuousAt)).continuousWithinAt

end Hilbert16.PackageProofs.HolomorphicProxies
