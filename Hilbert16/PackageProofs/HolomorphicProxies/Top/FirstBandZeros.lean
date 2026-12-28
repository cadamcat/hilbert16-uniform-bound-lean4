import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandPositive
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
import Hilbert16.PackageProofs.HolomorphicProxies.Top.VerticalZeros
/-!
# First-band corrections with actual vertical zeros

The same common analytic correction retains all approximation and sign
estimates and has a zero strictly between each original good contour and
side on one permitted common threshold.
Source: 03-separation.tex:117–120,321–433,1376–1379.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The original family supplies common analytic corrected scales and
lifts, with absolute vanishing errors, opposite good/side signs, and an
interior zero on every actual ready vertical slice. -/
theorem exists_firstBand_corrections_with_vertical_zeros (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0) :
    ∃ (far : CoupledFarThreshold G) (bias : ℂ → ℂ) (error : VanishingModulus) (U : ℝ),
      0 ≤ U ∧ AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, U ≤ z.re → ‖bias z‖ ≤ 1) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      (∀ i sign z, z ∈ ((A.test i).geometry.room sign p).domain →
        far.threshold.Ready (A.test i).path z.re →
        17 ≤ (firstBandLog (A.test i) p p z).re ∧ |z.im| ≤ 1 ∧
        (∀ l,
          AnalyticAt ℂ (firstBandBiasedScale (A.test i) p bias l) z ∧
          AnalyticAt ℂ (firstBandBiasedLog (A.test i) p bias l) z ∧
          Complex.exp (firstBandBiasedLog (A.test i) p bias l z) =
            firstBandBiasedScale (A.test i) p bias l z ∧
          ‖firstBandBiasedScale (A.test i) p bias l z - firstBandScale (A.test i) p l z‖ ≤
            error.value z.re ∧
          ‖firstBandBiasedLog (A.test i) p bias l z - firstBandLog (A.test i) p l z‖ ≤
            error.value z.re) ∧
        (((A.test i).geometry.sideDefining sign p z).re = 0 →
          (firstBandBiasedBarrier (A.test i) p bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re < 0) ∧
        (0 ≤ signedHeight sign z →
          signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re →
          0 < (firstBandBiasedBarrier (A.test i) p bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re ∧
          (((A.test i).geometry.determination sign p).scale p z).re / 2 ≤
            (firstBandBiasedBarrier (A.test i) p bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower z).re)) ∧
      ∀ i sign u, (A.test i).geometry.commonStart < u →
        far.threshold.Ready (A.test i).path u →
        ∃ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
          (((A.test i).geometry.room sign p).side u),
          (firstBandBiasedBarrier (A.test i) p bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 := by
  obtain ⟨base, bias, error, U, hU, hanalytic, hlimit, hbias, hQ, hprops⟩ :=
    exists_firstBand_positive_corrections G Q hp
  obtain ⟨far, hbase, hfloor⟩ := exists_coupled_threshold_real_floor base U
  refine ⟨far, bias, error, U, hU, hanalytic, hlimit, hbias,
    fun i u h => hQ i u (hbase i u h),
    fun i sign z hz h => hprops i sign z hz (hbase i z.re h), ?_⟩
  intro i sign u hu hready
  have hstart : ((A.test i).geometry.room sign p).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hpath := (A.test i).geometry.path_start.trans_lt hu
  have hUu := hfloor i u hpath.le hready
  have hreadyBase := hbase i u hready
  have hpoint (v : ℝ)
      (hv : v ∈ Icc (((A.test i).geometry.room sign p).good u)
        (((A.test i).geometry.room sign p).side u)) :=
    hprops i sign (atHeight sign u v)
      (atHeight_mem_band_of_good_le_side ((A.test i).geometry.room sign p) hstart hv)
      (by simpa only [atHeight_re] using hreadyBase)
  have hord := ((A.test i).geometry.room sign p).ordered u hstart
  have hc := ((A.test i).geometry.room sign p).collar_positive u hstart
  have hs := ((A.test i).geometry.room sign p).side_positive u hstart
  have hgoodside : ((A.test i).geometry.room sign p).good u <
      ((A.test i).geometry.room sign p).side u := by linarith [hord.2.1]
  obtain ⟨_, _, _, _, hgood⟩ := hpoint (((A.test i).geometry.room sign p).good u)
    ⟨le_rfl, hgoodside.le⟩
  obtain ⟨_, _, _, hside, _⟩ := hpoint (((A.test i).geometry.room sign p).side u)
    ⟨hgoodside.le, le_rfl⟩
  apply firstBand_vertical_zero (E i) hp hstart (by linarith) hanalytic
  · intro v hv
    have h := (hpoint v hv).1
    linarith
  · intro v _
    exact hbias (atHeight sign u v) (by rw [atHeight_re]; exact hUu.le)
  · apply (hgood ?_ ?_).1
    · rw [signedHeight_atHeight]
      exact (((A.test i).geometry.room sign p).collar_small u hstart).1.le
    · simp only [signedHeight_atHeight, atHeight_re, le_refl]
  · exact hside ((A.test i).geometry.side_equation sign p u hstart)

end Hilbert16.PackageProofs.HolomorphicProxies
