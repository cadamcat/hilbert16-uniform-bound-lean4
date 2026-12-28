import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.BiasModulus
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
import Hilbert16.PackageProofs.HolomorphicProxies.Top.GoodBarrierThreshold
import Hilbert16.PackageProofs.HolomorphicProxies.Top.InwardCorrections
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
/-!
# Positive first-band corrections

One inward correction of the actual family retains a quantitative positive
barrier below the good contours and a negative barrier on the original sides.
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

/-- On one common permitted threshold the same analytic scales and lifted
logarithms have absolute vanishing errors, positive full barriers through the
good contours, and negative full barriers on the original side zeros. -/
theorem exists_firstBand_positive_corrections (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0) :
    ∃ (far : CoupledFarThreshold G) (bias : ℂ → ℂ) (error : VanishingModulus) (U : ℝ),
      0 ≤ U ∧ AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, U ≤ z.re → ‖bias z‖ ≤ 1) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign z, z ∈ ((A.test i).geometry.room sign p).domain →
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
              (A.test i).geometry.sidePower z).re) := by
  obtain ⟨bias, error, U, hU, hanalytic, hlimit, hbias, hprops⟩ :=
    exists_firstBand_inward_corrections G hp
  obtain ⟨base, hQ, hbounds⟩ :=
    exists_coupled_threshold_room_bounds Q.far U 17 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨far, hbase, hpositive⟩ :=
    exists_belowGood_barrier_positive_threshold base Q error Q.sideWeight
  refine ⟨far, bias, error, U, hU, hanalytic, hlimit, hbias,
    fun i u h => hQ i u (hbase i u h), ?_⟩
  intro i sign z hz hready
  obtain ⟨hUz, _, him, hlog⟩ := hbounds i sign p z hz (hbase i z.re hready)
  have hraw (l : Fin m) := firstBandLog_eqOn (E i) hp l sign hz
  have hfloor : 17 ≤ (firstBandLog (A.test i) p p z).re := by
    rw [hraw p]
    exact hlog p le_rfl
  obtain ⟨hfunctions, _, hstrip⟩ := hprops i z ⟨sign, hz⟩ hUz.le hfloor
  refine ⟨hfloor, him, hfunctions, (hstrip him).2.1 sign hz, ?_⟩
  intro hheight hgood
  have hscaleError (r : Fin m) (_hr : p ≤ r) :
      ‖firstBandBiasedScale (A.test i) p bias r z -
        ((A.test i).geometry.determination sign p).scale r z‖ ≤ error.value z.re := by
    rw [BandDetermination.scale, ← hraw r]
    exact (hfunctions r).2.2.2.1
  have hlogError : ‖firstBandBiasedLog (A.test i) p bias p z -
      ((A.test i).geometry.determination sign p).logarithm p z‖ ≤ error.value z.re := by
    rw [← hraw p]
    exact (hfunctions p).2.2.2.2
  exact hpositive i sign p z (fun r => firstBandBiasedScale (A.test i) p bias r z)
    (firstBandBiasedLog (A.test i) p bias p z)
    (A.test i).geometry.sideWeight (A.test i).geometry.sidePower le_rfl hz
    hheight hgood hready (A.test i).geometry.sideWeight_positive.le (Q.side_weight_bound i)
    (A.test i).geometry.sidePower_lower hscaleError hlogError

end Hilbert16.PackageProofs.HolomorphicProxies
