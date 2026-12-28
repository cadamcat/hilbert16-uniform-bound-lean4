import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.BarrierAnalytic
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ContinuousZeros
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DerivativeControl
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
import Hilbert16.PackageProofs.HolomorphicProxies.Top.RootClosure
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
import Hilbert16.PackageProofs.HolomorphicProxies.Top.VerticalZeros
/-!
# Continuous inward sides of the actual first-band barrier

The same analytic corrected barrier defines continuous unique zero sides.
Its region between those sides is positive and its entire closure remains
inside the original coupled domain and the earlier analytic cut.
Source: 03-separation.tex:117–120,413–433.
-/

noncomputable section

namespace Hilbert16.PackageProofs.HolomorphicProxies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The same analytic bias and actual vertical zeros give continuous
inward sides, with the full positive component and a retained closure. -/
theorem exists_firstBand_continuous_side_graphs (E : PacketEvaluation C T)
    {p : Fin m} (hp : p.val = 0) {bias : ℂ → ℂ} {U cut start : ℝ}
    (hU : 0 ≤ U) (hUcut : U ≤ cut)
    (hstart : T.geometry.commonStart < start) (hcut : cut < start)
    (hanalytic : AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re})
    (hbounded : ∀ z : ℂ, U ≤ z.re → ‖bias z‖ ≤ 1)
    (hfloor : ∀ sign z, z ∈ (T.geometry.room sign p).domain → cut < z.re →
      3 ≤ (firstBandLog T p p z).re)
    (hinner : ∀ sign z, z ∈ (T.geometry.room sign p).domain → cut < z.re →
      0 ≤ signedHeight sign z → signedHeight sign z ≤ (T.geometry.room sign p).good z.re →
      0 < (firstBandBiasedBarrier T p bias T.geometry.sideWeight T.geometry.sidePower z).re)
    (hzero : ∀ sign u, start ≤ u →
      ∃ v ∈ Ioo ((T.geometry.room sign p).good u) ((T.geometry.room sign p).side u),
        (firstBandBiasedBarrier T p bias T.geometry.sideWeight T.geometry.sidePower
          (atHeight sign u v)).re = 0)
    (hderivative : ∀ sign u, start ≤ u →
      ∀ t ∈ Ico ((T.geometry.room sign p).good u) ((T.geometry.room sign p).side u),
        ∃ d : ℝ, d < 0 ∧ HasDerivAt
          (fun v : ℝ => (firstBandBiasedBarrier T p bias T.geometry.sideWeight
            T.geometry.sidePower (atHeight sign u v)).re) d t) :
    ∃ side : Bool → ℝ → ℝ,
      (∀ sign, Continuous (side sign)) ∧
      (∀ sign u, start ≤ u →
        side sign u ∈ Ioo ((T.geometry.room sign p).good u) ((T.geometry.room sign p).side u) ∧
        (firstBandBiasedBarrier T p bias T.geometry.sideWeight T.geometry.sidePower
          (atHeight sign u (side sign u))).re = 0 ∧
        (∀ v ∈ Ioo ((T.geometry.room sign p).good u) ((T.geometry.room sign p).side u),
          (firstBandBiasedBarrier T p bias T.geometry.sideWeight T.geometry.sidePower
            (atHeight sign u v)).re = 0 ↔ v = side sign u) ∧
        (∀ v ∈ Ioo ((T.geometry.room sign p).good u) ((T.geometry.room sign p).side u),
          0 < (firstBandBiasedBarrier T p bias T.geometry.sideWeight T.geometry.sidePower
            (atHeight sign u v)).re ↔ v < side sign u)) ∧
      (closure {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} ⊆
        fullCoupledDomain T.geometry p ∩ {z : ℂ | cut < z.re}) ∧
      ∀ z : ℂ, start ≤ z.re → (∀ sign, signedHeight sign z < side sign z.re) →
        0 < (firstBandBiasedBarrier T p bias T.geometry.sideWeight T.geometry.sidePower z).re := by
  classical
  let barrier := firstBandBiasedBarrier T p bias T.geometry.sideWeight T.geometry.sidePower
  have hanti (sign : Bool) (u : ℝ) (hu : start ≤ u) :
      StrictAntiOn (fun v : ℝ => (barrier (atHeight sign u v)).re)
        (Ioo ((T.geometry.room sign p).good u) ((T.geometry.room sign p).side u)) :=
    (strictAntiOn_of_negative_slice_derivatives (hderivative sign u hu)).mono
      Ioo_subset_Ico_self
  have hparam (sign : Bool) (u : ℝ) (hu : start ≤ u) (v : ℝ)
      (hv : v ∈ Ioo ((T.geometry.room sign p).good u) ((T.geometry.room sign p).side u)) :
      ContinuousWithinAt (fun x : ℝ => (barrier (atHeight sign x v)).re) (Ici start) u := by
    have hroomStart : (T.geometry.room sign p).start < u := by
      rw [T.geometry.common_start]
      exact hstart.trans_le hu
    have hz := atHeight_mem_band_of_good_le_side (T.geometry.room sign p) hroomStart
      ⟨hv.1.le, hv.2.le⟩
    have hcutu : cut < (atHeight sign u v).re := by rw [atHeight_re]; exact hcut.trans_le hu
    have hUz : U ≤ (atHeight sign u v).re := hUcut.trans hcutu.le
    have hhalf : -1 < (atHeight sign u v).re := by linarith
    have hbarrier := firstBandBiasedBarrier_analyticAt E hp ⟨sign, hz⟩
      (hanalytic _ hhalf) (hfloor sign _ hz hcutu) (hbounded _ hUz)
      T.geometry.sideWeight T.geometry.sidePower
    have hheight : Continuous (fun x : ℝ => atHeight sign x v) := by
      unfold atHeight
      fun_prop
    have hpoint : ContinuousAt (fun z : ℂ => (barrier z).re) (atHeight sign u v) :=
      Complex.continuous_re.continuousAt.comp hbarrier.continuousAt
    exact (hpoint.comp (f := fun x : ℝ => atHeight sign x v) (x := u)
      hheight.continuousAt).continuousWithinAt
  have hgraphs := fun sign => exists_continuous_zero_graph
    (T.geometry.room sign p).continuous_good (T.geometry.room sign p).continuous_side
    (hparam sign) (hzero sign) (hanti sign)
  choose side hcontinuous hsides using hgraphs
  refine ⟨side, hcontinuous, hsides, ?_, ?_⟩
  · apply closure_subset_firstBand_forward_cut T.geometry hp side hcontinuous hstart hcut
    · exact fun sign u hu => (hsides sign u hu).1.2
    · exact fun z hz => ⟨hz.1.le, fun sign => (hz.2 sign).le⟩
  · intro z hre hz
    obtain ⟨sign, hheight⟩ : ∃ sign, 0 ≤ signedHeight sign z := by
      by_cases him : 0 ≤ z.im
      · exact ⟨true, by simpa [signedHeight, lateralSign] using him⟩
      · exact ⟨false, by simpa [signedHeight, lateralSign] using (lt_of_not_ge him).le⟩
    obtain ⟨hinterval, _, _, hsign⟩ := hsides sign z.re hre
    have holdSide := (hz sign).trans hinterval.2
    have hold := firstBand_mem_coupledDomain_of_nonneg_below_side T.geometry hp
      (hstart.trans_le hre) hheight holdSide
    have hroom := ((firstBand_coupledDomain_eq T.geometry sign hp).subset hold).1
    by_cases hgood : signedHeight sign z ≤ (T.geometry.room sign p).good z.re
    · exact hinner sign z hroom (hcut.trans_le hre) hheight hgood
    · have hv : signedHeight sign z ∈
          Ioo ((T.geometry.room sign p).good z.re) ((T.geometry.room sign p).side z.re) :=
        ⟨lt_of_not_ge hgood, holdSide⟩
      have hpositive := (hsign _ hv).mpr (hz sign)
      simpa only [atHeight_signedHeight] using hpositive

end Hilbert16.PackageProofs.HolomorphicProxies
