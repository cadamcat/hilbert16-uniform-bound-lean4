import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DerivativeControl
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ZeroGapBounds
/-!
# A common threshold for the good-to-zero gap

The actual good-contour lower bound and the same analytic bias give one
quadratic zero margin, uniformly before the member's cut is chosen.
Source: 02-flags.tex:585–590; 03-separation.tex:413–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Increase only the common readiness threshold. The original good
lower bound for the supplied bias gives a common strict gap at every
zero between the original good contour and side. -/
theorem exists_firstBand_zero_gap_threshold (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0)
    (base : CoupledFarThreshold G) (bias : ℂ → ℂ) (U : ℝ) (hU : 0 ≤ U)
    (hanalytic : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (hbounded : ∀ z : ℂ, U ≤ z.re → ‖bias z‖ ≤ 1)
    (hgood : ∀ i sign u, (A.test i).geometry.commonStart < u →
      base.threshold.Ready (A.test i).path u →
      (((A.test i).geometry.determination sign p).scale p
        (atHeight sign u (((A.test i).geometry.room sign p).good u))).re / 2 ≤
      (firstBandBiasedBarrier (A.test i) p bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower
        (atHeight sign u (((A.test i).geometry.room sign p).good u))).re) :
    ∃ (far : CoupledFarThreshold G) (D : ℝ), 4 ≤ D ∧ A.commonBound ≤ D ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign u, (A.test i).geometry.commonStart < u →
        far.threshold.Ready (A.test i).path u →
        let f := fun v : ℝ => (firstBandBiasedBarrier (A.test i) p bias
          (A.test i).geometry.sideWeight (A.test i).geometry.sidePower (atHeight sign u v)).re
        (∀ t ∈ Ico (((A.test i).geometry.room sign p).good u)
            (((A.test i).geometry.room sign p).side u),
          ∃ d : ℝ, d < 0 ∧ HasDerivAt f d t ∧ ‖d‖ ≤
            2 * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u) ∧
        ∀ v ∈ Ico (((A.test i).geometry.room sign p).good u)
            (((A.test i).geometry.room sign p).side u), f v = 0 →
          (A.test i).geometry.epsilon p / (D * ((A.test i).path.rate p u) ^ 2) <
            v - (((A.test i).geometry.room sign p).good u) := by
  obtain ⟨derFar, hderBase, hderivative⟩ :=
    exists_firstBand_vertical_derivative_threshold G Q hp base bias U hU hanalytic hbounded
  obtain ⟨far, hfarBase, herror⟩ :=
    exists_coupled_threshold_error_and_height derFar (by norm_num : (0 : ℝ) < 1)
  let D := max A.commonBound (8 * Real.exp 2)
  have hexp := Real.add_one_le_exp (2 : ℝ)
  have hD : 4 * Real.exp 2 < D := lt_of_lt_of_le (by nlinarith [Real.exp_pos (2 : ℝ)]) (le_max_right _ _)
  refine ⟨far, D, ?_, le_max_left _ _,
    fun i u h => hderBase i u (hfarBase i u h), ?_⟩
  · exact le_trans (by nlinarith : (4 : ℝ) ≤ 8 * Real.exp 2) (le_max_right _ _)
  intro i sign u hcommon hready f
  have hder := hderivative i sign u hcommon (hfarBase i u hready)
  refine ⟨hder, ?_⟩
  intro v hv hzero
  have hstart : ((A.test i).geometry.room sign p).start < u := by
    rwa [(A.test i).geometry.common_start]
  have herr := (herror i u hready hcommon).1
  have hraw := good_scale_re_lower (A.test i).geometry hstart herr
  have hval : Real.exp ((A.test i).path.referenceLog p u - 1) *
      (A.test i).geometry.epsilon p / (2 * (A.test i).path.rate p u) ≤
      f (((A.test i).geometry.room sign p).good u) := by
    have hg := hgood i sign u hcommon (hderBase i u (hfarBase i u hready))
    have heq : Real.exp ((A.test i).path.referenceLog p u - 1) *
        (A.test i).geometry.epsilon p / (2 * (A.test i).path.rate p u) =
        (Real.exp ((A.test i).path.referenceLog p u - 1) *
          (A.test i).geometry.epsilon p / (A.test i).path.rate p u) / 2 := by ring
    rw [heq]
    exact (div_le_div_of_nonneg_right hraw (by norm_num)).trans hg
  apply quadratic_zero_gap_of_value_bound hv.1 ((A.test i).geometry.epsilon_positive p)
    ((A.test i).geometry.rates_positive sign p u hstart) hD hval hzero
  intro t ht
  obtain ⟨d, _, hd, hb⟩ := hder t ⟨ht.1, ht.2.trans_lt hv.2⟩
  exact ⟨d, hd, hb⟩

end Hilbert16.PackageProofs.HolomorphicProxies
