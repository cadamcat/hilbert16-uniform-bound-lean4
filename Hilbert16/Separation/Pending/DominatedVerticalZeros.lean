import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.BiasDomination
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.DominatedTerminalTraces
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RealBarrier
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
import Hilbert16.Separation.VerticalZeros
/-!
Vertical zeros for a dominating bias.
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
exists_inward_coupled_corrections_with_vertical_zeros (VerticalZeros.lean:112) verbatim. Call
exists_inward_coupled_corrections_with_negative_terminal_traces_dominated, destructure its extra
component hdom and return hdom.mono hbase le_rfl (or with the floor step used there) for the new
conjunct. -/
/-- Vertical zeros for a dominating bias. -/
theorem exists_inward_coupled_corrections_with_vertical_zeros_dominated
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (cutFloor : ℝ), 0 ≤ cutFloor ∧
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
        ∀ u, (A.test i).geometry.commonStart < u → ub < u →
          Real.exp ((A.test i).path.referenceLog p u - 1) / 2 ≤
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (u : ℂ)).re ∧
          ∀ sign,
          let z := atHeight sign u (((A.test i).geometry.room sign p).side u)
          ContinuousAt (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias) z ∧
          (terminalInwardBarrier G i sign ub (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias z).re ≤ -Real.exp (-u) ∧
          (∀ᶠ w in 𝓝[coupledDomain (rootClippedGeometry (A.test i).geometry) sign p] z,
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower w).re < 0) ∧
          ∃ v ∈ Ioo 0 (((A.test i).geometry.room sign p).side u),
            (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 := by
  obtain ⟨base, error, bias, cutFloor, hfloor, hQ, hbiasAnalytic, hbiasLimit,
      hbiasSector, hbiasSmall, hdom, hcorrection⟩ :=
    exists_inward_coupled_corrections_with_negative_terminal_traces_dominated G Q
  obtain ⟨far, hbase, hpositive⟩ :=
    exists_coupled_real_barrier_positive_threshold base Q error Q.sideWeight
  refine ⟨far, error, bias, cutFloor, hfloor, fun i u h => hQ i u (hbase i u h),
    hbiasAnalytic, hbiasLimit, hbiasSector, hbiasSmall, hdom.mono hbase le_rfl, ?_⟩
  intro i ub hub hanchor hcutReady
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower, hterminal⟩ :=
    hcorrection i ub hub hanchor (fun u hu => hbase i u (hcutReady u hu))
  refine ⟨fun z hz => hcutReady z.re hz.2.le, hscale, hlog, hidentity,
    hscaleError, hlogError, hlogLower, ?_⟩
  intro u hu hcut
  have hreal : (u : ℂ) ∈ fullCoupledDomain
      (rootClippedGeometry (A.test i).geometry) p ∩ {z : ℂ | ub < z.re} :=
    ⟨⟨true, real_mem_rootClipped_coupledDomain (A.test i).geometry true p hu⟩, hcut⟩
  have hbound := hpositive i u hu (hcutReady u hcut.le)
    (fun r => inwardBiasedCoupledRate G i ub bias r (u : ℂ))
    (inwardBiasedCoupledLogarithm G i ub bias p (u : ℂ))
    (A.test i).geometry.sideWeight (A.test i).geometry.sidePower
    (A.test i).geometry.sideWeight_positive.le (Q.side_weight_bound i)
    (by linarith [(A.test i).geometry.sidePower_lower])
    (fun r hr => by simpa only [Complex.ofReal_re] using hscaleError r (u : ℂ) hr hreal)
    (by simpa only [Complex.ofReal_re] using hlogError p (u : ℂ) (Or.inl le_rfl) hreal)
  change Real.exp ((A.test i).path.referenceLog p u - 1) / 2 ≤
    (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
      (A.test i).geometry.sidePower (u : ℂ)).re at hbound
  refine ⟨hbound, ?_⟩
  intro sign
  obtain ⟨hcontinuous, hnegative, hgerm⟩ := hterminal sign u hu hcut
  refine ⟨hcontinuous, hnegative, hgerm, ?_⟩
  exact exists_coupled_vertical_zero G hu hcut
    (continuousOn_inwardBiasedCoupledBarrier G hscale (hlog p (Or.inl le_rfl))
      (fun z hz => lt_of_lt_of_le (by norm_num) (hlogLower z hz)))
    ((by positivity : 0 < Real.exp ((A.test i).path.referenceLog p u - 1) / 2).trans_le hbound)
    hgerm

end Hilbert16.Separation
