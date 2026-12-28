import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.AffineMarginRoom
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ChartUniformScales
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ProductRoom
/-! # Simultaneous product rooms for affine clock chambers -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- Finitely many actual affine margins share one positive ordinary ball
and one open free room containing a tail of the same reference sequence.
The ordinary ball can be required to lie in any prescribed open ordinary
neighborhood of its limiting point.
Source: 02-flags.tex:197–259; 11-counting.tex:838–871. -/
theorem finite_affine_margin_product_room {m n k : ℕ} {ι : Type} [Fintype ι]
    {F : FlagSignature m k} {b : Space n} (C : RealFlagCoordinates F n b)
    (ordinaryRoom : Set (Space n)) (hroom : IsOpen ordinaryRoom) (hb : b ∈ ordinaryRoom)
    (f : ι → Space (n + k) → ℝ) (lower : ι → ℝ)
    (haffine : ∀ i, FlagAffine C (f i)) (hcontinuous : ∀ i, ContinuousOn (f i) C.domain)
    (hmargin : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ q in atTop, lower i + ε ≤ f i (C.reference q)) :
    ∃ radius : ℝ, 0 < radius ∧
      Metric.closedBall b radius ⊆ C.ordinaryDomain ∩ ordinaryRoom ∧
      ∃ U : Set (Space k), IsOpen U ∧ U ⊆ C.freeDomain ∧
        (∀ᶠ q in atTop, (fun j => C.reference q (Fin.castAdd k j)) ∈ Metric.ball b radius ∧
          (fun j => C.reference q (Fin.natAdd n j)) ∈ U) ∧
        ∀ t ∈ Metric.closedBall b radius, ∀ S ∈ U, ∀ i, lower i < f i (Fin.append t S) := by
  classical
  have hindividual : ∀ i, ∃ radius : ℝ, 0 < radius ∧
      Metric.closedBall b radius ⊆ C.ordinaryDomain ∧
      ∀ᶠ q in atTop, ∀ t ∈ Metric.closedBall b radius,
        lower i < f i (realFlagFixedFreePoint C q t) :=
    fun i => flagAffine_uniform_margin C (f i) (lower i) (haffine i) (hmargin i)
  choose radius hpositive hinside hstrict using hindividual
  let V := C.ordinaryDomain ∩ ordinaryRoom ∩ ⋂ i, Metric.ball b (radius i)
  have hV : IsOpen V := (C.ordinary_open.inter hroom).inter
    (isOpen_iInter_of_finite (fun i => Metric.isOpen_ball))
  have hbV : b ∈ V := ⟨⟨C.ordinary_contains, hb⟩,
    mem_iInter.mpr (fun i => Metric.mem_ball_self (hpositive i))⟩
  obtain ⟨r, hr, hball⟩ := exists_closedBall_in_open hV hbV
  have hsmall : ∀ i, Metric.closedBall b r ⊆ Metric.closedBall b (radius i) := by
    intro i t ht
    exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp (mem_iInter.mp (hball ht).2 i)).le
  have hO : Metric.closedBall b r ⊆ C.ordinaryDomain := fun t ht => (hball ht).1.1
  have hcommon : ∀ᶠ q in atTop, ∀ t ∈ Metric.closedBall b r,
      ∀ i, lower i < f i (realFlagFixedFreePoint C q t) := by
    filter_upwards [Filter.eventually_all.mpr hstrict] with q hq t ht i
    exact hq i t (hsmall i ht)
  obtain ⟨U, hopen, hsubset, hcovered, hconditions⟩ := finite_strict_product_room C
    (Metric.closedBall b r) (isCompact_closedBall b r) hO f lower hcontinuous hcommon
  refine ⟨r, hr, fun t ht => (hball ht).1, U, hopen, hsubset, ?_, hconditions⟩
  exact (C.ordinary_limit.eventually (Metric.ball_mem_nhds b hr)).and hcovered

end Hilbert16.RawPackets
