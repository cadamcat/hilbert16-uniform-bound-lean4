import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.FinalDerivative
import Hilbert16.Separation.FinalZeroMargins
import Hilbert16.Separation.ForwardCuts
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.OuterDerivativeThreshold
import Hilbert16.Separation.Pending.ReadyCutsMargin
import Hilbert16.Separation.PositiveCorrections
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
import Hilbert16.Separation.VerticalZeros
import Hilbert16.Separation.ZeroGraphs
/-!
At the final retained level, actual corrected barriers have continuous
unique inward sides. Their positive domains retain eligible real windows,
and their full complex closures lie inside the original analytic cuts.
All numerical thresholds are chosen before individual cuts and sides.
Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual final correction family has continuous unique outer zero
sides and positive open domains. Its analytic functions and uniform
comparisons extend to the whole closure of each such domain, and every
eligible requested real window is retained. -/
theorem exists_final_coupled_positive_domains_with_margin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hlast : p.val + 1 = m) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (D cutFloor : ℝ), 0 < D ∧ 0 ≤ cutFloor ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, cutFloor ≤ z.re → ‖bias z‖ ≤ 1) ∧
      (∀ i u, (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.error.value u < 1 ∧ 18 ≤ (A.test i).path.referenceLog p u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ (cut start : ℝ) (side : Bool → ℝ → ℝ),
        0 ≤ cut ∧ cutFloor ≤ cut ∧ (A.test i).geometry.commonStart < start ∧ cut < start ∧
        (∀ u, cut ≤ u → far.threshold.Ready (A.test i).path u) ∧
        ((A.test i).BackstepEligible far.threshold →
          cut = (A.test i).workingAnchor - R.backstep ∧
          start < (A.test i).workingAnchor - R.backstep + 1) ∧
        (∀ sign, Continuous (side sign)) ∧
        (∀ sign u, start ≤ u →
          side sign u ∈ Ioo (((A.test i).geometry.room sign p).good u)
            (((A.test i).geometry.room sign p).side u) ∧
          (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u (side sign u))).re = 0 ∧
          (∀ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
              (((A.test i).geometry.room sign p).side u),
            (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 ↔ v = side sign u) ∧
          (∀ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
              (((A.test i).geometry.room sign p).side u),
            0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re ↔ v < side sign u)) ∧
        (∀ sign u, start ≤ u →
          (A.test i).geometry.epsilon p /
              (8 * Real.exp 2 * ((A.test i).path.rate p u) ^ 2) ≤
            side sign u - ((A.test i).geometry.room sign p).good u) ∧
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | cut < z.re}
        let V := {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}
        IsOpen V ∧
        (∀ u : ℝ, start < u → (u : ℂ) ∈ V) ∧
        (∀ a : ℝ, (A.test i).geometry.commonStart ≤ a →
          (∀ v, a - 1 ≤ v → far.threshold.Ready (A.test i).path v) →
          ∀ u : ℝ, a + 1 ≤ u → (u : ℂ) ∈ V) ∧
        (∀ z ∈ V, 0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower z).re) ∧
        (∀ z : ℂ, start ≤ z.re → (∀ sign, signedHeight sign z < side sign z.re) →
          0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re) ∧
        closure V ⊆ U ∧
        (∀ z ∈ closure V, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r →
          AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i cut bias r) (closure V)) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i cut bias r) (closure V)) ∧
        (∀ r z, p ≤ r → z ∈ closure V →
          Complex.exp (inwardBiasedCoupledLogarithm G i cut bias r z) =
            inwardBiasedCoupledRate G i cut bias r z) ∧
        (∀ r z, p ≤ r → z ∈ closure V →
          ‖inwardBiasedCoupledRate G i cut bias r z - fullCoupledRate G i r z‖ ≤ error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ closure V →
          ‖inwardBiasedCoupledLogarithm G i cut bias r z - fullRawLog G i r z‖ ≤ error.value z.re) ∧
        (∀ z ∈ closure V, 16 ≤ (inwardBiasedCoupledLogarithm G i cut bias p z).re) ∧
        (∀ z ∈ closure V,
          (∀ r, p ≤ r → ‖inwardBiasedCoupledRate G i cut bias r z‖ ≤
            D * (A.test i).path.scale p z.re) ∧
          ‖inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z‖ ≤ D * (A.test i).path.scale p z.re) := by
  classical
  obtain ⟨base, error, bias, cutFloor, D, hfloor, hD, hQ, hbiasAnalytic, hbiasLimit,
      _, hbiasSmall, hfamily⟩ := exists_inward_coupled_corrections_with_inner_positivity G Q
  obtain ⟨derivativeFar, hbase, hderivative⟩ :=
    exists_coupled_outer_derivative_threshold base Q (cutFloor + 1)
  obtain ⟨far, hderivativeFar, hcuts⟩ := exists_coupled_ready_cuts_margin_window derivativeFar cutFloor
  have hnumeric (i : ι) (u : ℝ) (hpath : (A.test i).geometry.commonStart < u)
      (hready : far.threshold.Ready (A.test i).path u) :
      (A.test i).geometry.error.value u < 1 ∧ 18 ≤ (A.test i).path.referenceLog p u := by
    obtain ⟨_, herror, hreference, _⟩ := hderivative i u hpath (hderivativeFar i u hready)
    exact ⟨herror, hreference⟩
  refine ⟨far, error, bias, D, cutFloor, hD, hfloor, hbiasAnalytic, hbiasLimit, hbiasSmall,
    hnumeric, fun i u h => hQ i u (hbase i u (hderivativeFar i u h)), ?_⟩
  intro i
  obtain ⟨cut₀, start, hcutFloor₀, hgapCut₀, hready₀, hforward₀, hwindow⟩ := hcuts i
  let cut := max cut₀ ((A.test i).workingAnchor - R.backstep)
  have hcutFloor : cutFloor ≤ cut := hcutFloor₀.trans (le_max_left _ _)
  have hcutAnchor : (A.test i).workingAnchor - R.backstep ≤ cut := le_max_right _ _
  have hgapCut : max (A.test i).geometry.commonStart cut + 1 / 2 ≤ start := by
    dsimp only [cut]
    rw [← (A.test i).geometry_backstep, max_comm cut₀, ← max_assoc, max_self]
    exact hgapCut₀
  have hready : ∀ u, cut ≤ u → far.threshold.Ready (A.test i).path u :=
    fun u hu => hready₀ u ((le_max_left _ _).trans hu)
  have hforward : (A.test i).BackstepEligible far.threshold →
      cut = (A.test i).workingAnchor - R.backstep ∧
      start < (A.test i).workingAnchor - R.backstep + 1 := by
    intro hel
    obtain ⟨hc, hs⟩ := hforward₀ hel
    exact ⟨max_eq_right (by linarith), hs⟩
  have hstart : (A.test i).geometry.commonStart < start := by
    linarith [le_max_left (A.test i).geometry.commonStart cut]
  have hcutStart : cut < start := by
    linarith [le_max_right (A.test i).geometry.commonStart cut]
  have hp : p = (A.test i).path.smallestNode := by
    apply Fin.ext
    have hsmallest := (A.test i).path.smallest_last
    omega
  obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower,
      hbounds, hinner, hpoint⟩ := hfamily i cut hcutFloor hcutAnchor
    (fun u hu => hbase i u (hderivativeFar i u (hready u hu)))
  have hcontinuous := continuousOn_inwardBiasedCoupledBarrier
    (W := (A.test i).geometry.sideWeight) (K := (A.test i).geometry.sidePower) G hscale
    (hlog p (Or.inl le_rfl)) (fun z hz => lt_of_lt_of_le (by norm_num) (hlogLower z hz))
  have hzero (sign : Bool) (u : ℝ) (hu : start ≤ u) :
      ∃ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
          (((A.test i).geometry.room sign p).side u),
        (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 := by
    obtain ⟨_, _, _, _, _, v, hv, hzero, _, _⟩ :=
      (hpoint u (hstart.trans_le hu) (hcutStart.trans_le hu)).2 sign
    exact ⟨v, hv, hzero⟩
  have hanti (sign : Bool) (u : ℝ) (hu : start ≤ u) : StrictAntiOn
      (fun v => (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower (atHeight sign u v)).re)
      (Ioo (((A.test i).geometry.room sign p).good u)
        (((A.test i).geometry.room sign p).side u)) := by
    have hcommon : (A.test i).geometry.commonStart < u := hstart.trans_le hu
    obtain ⟨hlate, herror, hreference, hrate⟩ := hderivative i u hcommon
      (hderivativeFar i u (hready u (hcutStart.trans_le hu).le))
    exact inwardBiasedCoupledBarrier_smallest_strictAntiOn Q hp hfloor
      hbiasAnalytic hbiasSmall (by rwa [(A.test i).geometry.common_start]) hlate
      herror hreference hrate (by linarith [(A.test i).geometry.sidePower_lower])
      (A.test i).geometry.sidePower_upper
  obtain ⟨side, hsideContinuous, hside, hclosure, hpositive⟩ :=
    exists_coupled_outer_graphs_of_strictAnti G Q hstart hcutStart hcontinuous hinner hzero hanti
  have hmargin (sign : Bool) (u : ℝ) (hu : start ≤ u) :
      (A.test i).geometry.epsilon p /
          (8 * Real.exp 2 * ((A.test i).path.rate p u) ^ 2) ≤
        side sign u - ((A.test i).geometry.room sign p).good u := by
    have hcommon : (A.test i).geometry.commonStart < u := hstart.trans_le hu
    obtain ⟨hlate, herror, hreference, _⟩ := hderivative i u hcommon
      (hderivativeFar i u (hready u (hcutStart.trans_le hu).le))
    exact inwardBiasedCoupledBarrier_smallest_zero_gap_lower Q hp hfloor
      hbiasAnalytic hbiasSmall (by rwa [(A.test i).geometry.common_start]) hlate
      herror.le hreference (by linarith [(A.test i).geometry.sidePower_lower])
      (A.test i).geometry.sidePower_upper (hside sign u hu).1
      ((hpoint u hcommon (hcutStart.trans_le hu)).2 sign).2.1
      (hside sign u hu).2.1
  refine ⟨cut, start, side, hfloor.trans hcutFloor, hcutFloor, hstart, hcutStart, hready,
    hforward, hsideContinuous, hside, hmargin, ?_⟩
  let V := {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}
  have hreal (u : ℝ) (hu : start < u) : (u : ℂ) ∈ V := by
    refine ⟨hu, ?_⟩
    intro sign
    simp only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero]
    have hroom : ((A.test i).geometry.room sign p).start < u := by
      rw [(A.test i).geometry.common_start]
      exact hstart.trans hu
    exact (((A.test i).geometry.room sign p).collar_small u hroom).1.trans
      (hside sign u hu.le).1.1
  have hopen : IsOpen V := by
    have heq : V = {z : ℂ | start < z.re} ∩ ⋂ sign,
        {z : ℂ | signedHeight sign z < side sign z.re} := by
      ext z
      simp only [V, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [heq]
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_iInter_of_finite fun sign => isOpen_lt
        (continuous_const.mul Complex.continuous_im)
        ((hsideContinuous sign).comp Complex.continuous_re))
  refine ⟨hopen, hreal, ?_, fun z hz => hpositive z hz.1.le hz.2, hpositive, hclosure, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a ha hr u hu => hreal u ((hwindow a ha hr).trans_le hu)
  · intro z hz
    exact hready z.re (hclosure hz).2.le
  · intro r hr
    exact (hscale r hr).mono hclosure
  · intro r hr
    exact (hlog r hr).mono hclosure
  · intro r z hr hz
    exact hidentity r z hr (hclosure hz)
  · intro r z hr hz
    exact hscaleError r z hr (hclosure hz)
  · intro r z hr hz
    exact hlogError r z hr (hclosure hz)
  · intro z hz
    exact hlogLower z (hclosure hz)
  · intro z hz
    exact hbounds z (hclosure hz)

/-- The actual final correction family has continuous unique outer zero
sides, positive domains with analytic closures, and eligible real windows. -/
theorem exists_final_coupled_positive_domains (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hlast : p.val + 1 = m) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus)
      (bias : ℂ → ℂ) (D : ℝ), 0 < D ∧
      AnalyticOnNhd ℂ bias {z : ℂ | -1 < z.re} ∧
      Tendsto bias (comap Complex.re atTop) (𝓝 0) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ (cut start : ℝ) (side : Bool → ℝ → ℝ),
        0 ≤ cut ∧ (A.test i).geometry.commonStart < start ∧ cut < start ∧
        (∀ u, cut ≤ u → far.threshold.Ready (A.test i).path u) ∧
        ((A.test i).BackstepEligible far.threshold →
          cut = (A.test i).workingAnchor - R.backstep ∧
          start < (A.test i).workingAnchor - R.backstep + 1) ∧
        (∀ sign, Continuous (side sign)) ∧
        (∀ sign u, start ≤ u →
          side sign u ∈ Ioo (((A.test i).geometry.room sign p).good u)
            (((A.test i).geometry.room sign p).side u) ∧
          (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u (side sign u))).re = 0 ∧
          (∀ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
              (((A.test i).geometry.room sign p).side u),
            (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 ↔ v = side sign u) ∧
          (∀ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
              (((A.test i).geometry.room sign p).side u),
            0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
              (A.test i).geometry.sidePower (atHeight sign u v)).re ↔ v < side sign u)) ∧
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | cut < z.re}
        let V := {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}
        IsOpen V ∧
        (∀ u : ℝ, start < u → (u : ℂ) ∈ V) ∧
        (∀ a : ℝ, (A.test i).geometry.commonStart ≤ a →
          (∀ v, a - 1 ≤ v → far.threshold.Ready (A.test i).path v) →
          ∀ u : ℝ, a + 1 ≤ u → (u : ℂ) ∈ V) ∧
        (∀ z ∈ V, 0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower z).re) ∧
        (∀ z : ℂ, start ≤ z.re → (∀ sign, signedHeight sign z < side sign z.re) →
          0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re) ∧
        closure V ⊆ U ∧
        (∀ z ∈ closure V, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r →
          AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i cut bias r) (closure V)) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i cut bias r) (closure V)) ∧
        (∀ r z, p ≤ r → z ∈ closure V →
          Complex.exp (inwardBiasedCoupledLogarithm G i cut bias r z) =
            inwardBiasedCoupledRate G i cut bias r z) ∧
        (∀ r z, p ≤ r → z ∈ closure V →
          ‖inwardBiasedCoupledRate G i cut bias r z - fullCoupledRate G i r z‖ ≤ error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ closure V →
          ‖inwardBiasedCoupledLogarithm G i cut bias r z - fullRawLog G i r z‖ ≤ error.value z.re) ∧
        (∀ z ∈ closure V, 16 ≤ (inwardBiasedCoupledLogarithm G i cut bias p z).re) ∧
        (∀ z ∈ closure V,
          (∀ r, p ≤ r → ‖inwardBiasedCoupledRate G i cut bias r z‖ ≤
            D * (A.test i).path.scale p z.re) ∧
          ‖inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z‖ ≤ D * (A.test i).path.scale p z.re) := by
  obtain ⟨far, error, bias, D, cutFloor, hD, _, hbiasAnalytic, hbiasLimit, _, _, hQ, hfamily⟩ :=
    exists_final_coupled_positive_domains_with_margin G Q hlast
  refine ⟨far, error, bias, D, hD, hbiasAnalytic, hbiasLimit, hQ, ?_⟩
  intro i
  obtain ⟨cut, start, side, hcut, _, hstart, hcutStart, hready, hforward,
    hcontinuous, hside, _, hrest⟩ := hfamily i
  exact ⟨cut, start, side, hcut, hstart, hcutStart, hready, hforward, hcontinuous, hside, hrest⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_final_coupled_positive_domains

#print axioms Hilbert16.Separation.exists_final_coupled_positive_domains_with_margin
