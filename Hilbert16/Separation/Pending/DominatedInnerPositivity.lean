import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.BiasDomination
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.InnerPositivity
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.DominatedOuterZeros
import Hilbert16.Separation.PositiveCorrections
import Hilbert16.Separation.ProxyComparisons
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
/-!
Inner positivity for a dominating bias.
Source: 03-separation.tex:321–433; 02-flags.tex:389–406.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/- Proof sketch (critical, mechanical). The proof of
exists_inward_coupled_corrections_with_inner_positivity (PositiveCorrections.lean:24–123)
verbatim, calling exists_inward_coupled_corrections_with_outer_zeros_dominated; return the extra
component through BiasDominates.mono along the threshold step of that proof. -/
/-- Inner positivity for a dominating bias. -/
theorem exists_inward_coupled_corrections_with_inner_positivity_dominated
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor D : ℝ), 0 ≤ cutFloor ∧ 0 < D ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → ‖bias z‖ ≤ 2 * (bias z).re) ∧
      (∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1) ∧
      BiasDominates Q far cutFloor bias ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        (∀ z ∈ U, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r → AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i ub bias r) U) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i ub bias r) U) ∧
        (∀ r z, p ≤ r → z ∈ U →
          Complex.exp (inwardBiasedCoupledLogarithm G i ub bias r z) =
            inwardBiasedCoupledRate G i ub bias r z) ∧
        (∀ r z, p ≤ r → z ∈ U →
          ‖inwardBiasedCoupledRate G i ub bias r z - fullCoupledRate G i r z‖ ≤
            error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ U →
          ‖inwardBiasedCoupledLogarithm G i ub bias r z - fullRawLog G i r z‖ ≤
            error.value z.re) ∧
        (∀ z ∈ U, 16 ≤ (inwardBiasedCoupledLogarithm G i ub bias p z).re) ∧
        (∀ z ∈ U,
          (∀ r, p ≤ r → ‖inwardBiasedCoupledRate G i ub bias r z‖ ≤
            D * (A.test i).path.scale p z.re) ∧
          ‖inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z‖ ≤ D * (A.test i).path.scale p z.re) ∧
        (∀ sign z,
          z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
          ub < z.re → 0 ≤ signedHeight sign z →
          signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re →
          0 < (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re) ∧
        ∀ u, (A.test i).geometry.commonStart < u → ub < u →
          Real.exp ((A.test i).path.referenceLog p u - 1) / 2 ≤
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (u : ℂ)).re ∧
          ∀ sign,
          let goodZ := atHeight sign u (((A.test i).geometry.room sign p).good u)
          0 < (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower goodZ).re ∧
          (((A.test i).geometry.determination sign p).scale p goodZ).re / 2 ≤
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower goodZ).re ∧
          let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
          ContinuousAt (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias) z ∧
          (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) ∧
          (∀ᶠ w in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p] z,
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower w).re < 0) ∧
          ∃ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
              (((A.test i).geometry.room sign p).side u),
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 ∧
            atHeight sign u v ∈ coupledInterior (A.test i).geometry sign p p ∧
            atHeight sign u v ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p := by
  obtain ⟨base, error, bias, cutFloor, hfloor, hQ, hbiasAnalytic, hbiasLimit,
      hbiasSector, hbiasSmall, hdom, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_outer_zeros_dominated G Q
  obtain ⟨comparison, D, hD, _, hcomparison⟩ :=
    exists_fullCoupled_comparison_threshold G Q error Q.sideWeight
  obtain ⟨far, hcombined, hpositive⟩ :=
    exists_fullCoupled_inner_barrier_positive_threshold
      (combineCoupledFarThreshold base comparison) Q error Q.sideWeight
  have hbase (i : ι) (u : ℝ) (h : far.threshold.Ready (A.test i).path u) :
      base.threshold.Ready (A.test i).path u :=
    (combineCoupledFarThreshold_ready (hcombined i u h)).1
  refine ⟨far, error, bias, cutFloor, D, hfloor, hD,
    fun i u h => hQ i u (hbase i u h),
    hbiasAnalytic, hbiasLimit, hbiasSector, hbiasSmall,
    hdom.mono (fun i u h => hbase i u h) le_rfl, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower, hpoint⟩ :=
    hcorrection i ub hub hanchor (fun u hu => hbase i u (hcutReady u hu))
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscale, hlog, hidentity,
    hscaleError, hlogError, hlogLower, ?_, ?_, hpoint⟩
  · intro z hz
    have hready := hcutReady z.re hz.2.le
    have hcomparisonReady := (combineCoupledFarThreshold_ready (hcombined i z.re hready)).2
    exact (hcomparison i (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z
      (fun r => inwardBiasedCoupledRate G i ub bias r z)
      (inwardBiasedCoupledLogarithm G i ub bias p z) hz.1 hcomparisonReady
      (A.test i).geometry.sideWeight_positive.le (Q.side_weight_bound i)
      (by linarith [(A.test i).geometry.sidePower_lower])
      (fun r hr => hscaleError r z hr hz) (hlogError p z (Or.inl le_rfl) hz)).2
  · intro sign z hz hcut hheight hgood
    have hU : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
        {z : ℂ | ub < z.re} := ⟨⟨sign, hz⟩, hcut⟩
    exact hpositive i sign z (fun r => inwardBiasedCoupledRate G i ub bias r z)
      (inwardBiasedCoupledLogarithm G i ub bias p z)
      (A.test i).geometry.sideWeight (A.test i).geometry.sidePower hz hheight hgood
      (hcutReady z.re hcut.le) (A.test i).geometry.sideWeight_positive.le
      (Q.side_weight_bound i) (A.test i).geometry.sidePower_lower
      (fun r hr => hscaleError r z hr hU) (hlogError p z (Or.inl le_rfl) hU)

end Hilbert16.Separation
