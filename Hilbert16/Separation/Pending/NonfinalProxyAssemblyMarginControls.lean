import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.InwardDefining
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.NarrowedDomains
import Hilbert16.Separation.Pending.InwardSideNarrowingControls
import Hilbert16.Separation.Pending.NonfinalProxyAssembly
import Hilbert16.Separation.Pending.NonfinalProxyAssemblyMargin
import Hilbert16.Separation.Pending.ReadyCutsBounded
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TransverseZeroGraphs
import Hilbert16.Separation.VerticalZeros
/-!
# The positive-depth proxy assembly with member narrowing controls

`exists_coupled_proxy_family_of_vertical_barrier_deriv_margin` (same hypotheses) returning the proxy
family together with the controls of its narrowings: the raw error of the hypotheses, the constant
`max commonBound (max (4D) (4D·commonBound/ε_p))` with the gap constant `D = 2 M e²`, and the buffer
power `max bufferPower (polylogPower + 1)` of the quantitative control.
Source: 03-separation.tex:321–433,483–494,1336–1427 (1358–1360).
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The positive-depth proxy assembly returns member narrowing controls with one raw error, one
constant and one buffer power. Source: 03-separation.tex:321–433,483–494. -/
theorem exists_coupled_proxy_family_of_vertical_barrier_deriv_margin_controls
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
    (hpos : 0 < p.val)
    (base : CoupledFarThreshold G) (error rawError : VanishingModulus)
    (bias : ℂ → ℂ) (cutFloor D M : ℝ) (_hfloor : 0 ≤ cutFloor) (hD : 0 < D) (hM : 0 < M)
    (_hQ : ∀ i u, base.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u)
    (hnumeric : ∀ i u, (A.test i).geometry.commonStart < u → base.threshold.Ready (A.test i).path u →
      (A.test i).geometry.error.value u ≤ 1 ∧ 18 ≤ (A.test i).path.referenceLog p u)
    (hcorrection : ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
      (∀ u, ub ≤ u → base.threshold.Ready (A.test i).path u) →
      let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
        {z : ℂ | ub < z.re}
      (∀ z ∈ U, base.threshold.Ready (A.test i).path z.re) ∧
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
      (∀ u, (A.test i).geometry.commonStart < u → ub < u →
        ∀ sign,
        let goodZ := atHeight sign u (((A.test i).geometry.room sign p).good u)
        (((A.test i).geometry.determination sign p).scale p goodZ).re / 2 ≤
          (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower goodZ).re ∧
        ∃ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
            (((A.test i).geometry.room sign p).side u),
          (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u v)).re = 0) ∧
      ∀ sign z, z ∈ ((A.test i).geometry.room sign p).domain →
        z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p → ub < z.re →
        ‖inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z -
          ((A.test i).geometry.determination sign p).barrier p
            (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z‖ ≤
          rawError.value z.re)
    (derivativeFar : CoupledFarThreshold G)
    (hbase : ∀ i u, derivativeFar.threshold.Ready (A.test i).path u →
      base.threshold.Ready (A.test i).path u)
    (hvertical : ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
      (∀ u, ub ≤ u → derivativeFar.threshold.Ready (A.test i).path u) →
      ∀ sign u, max (A.test i).geometry.commonStart ub + 1 / 2 ≤ u →
      ∀ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
        (((A.test i).geometry.room sign p).side u),
      (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 →
      (∃ d : ℝ, d < 0 ∧ HasDerivAt
        (fun t : ℝ => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u t)).re) d v) ∧
      ∀ t ∈ Icc (((A.test i).geometry.room sign p).good u) v,
        HasDerivAt
          (fun s => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u s)).re)
          (deriv (fun s => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u s)).re) t) t ∧
        ‖deriv (fun s => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u s)).re) t‖ ≤
          M * Real.exp ((A.test i).path.referenceLog p u + 1) * (A.test i).path.rate p u) :
    ∃ B : CoupledProxyFamily G, (∀ i, NarrowingControlledBy (B.narrowing i) rawError
      (max A.commonBound (max (4 * (2 * M * Real.exp 2))
        (4 * (2 * M * Real.exp 2) * A.commonBound / Q.epsilon p)))
      (max Q.bufferPower (Q.polylogPower + 1))) ∧
      ∃ K T : ℝ, ∀ i,
        (B.narrowing i).geometry.commonStart ≤ max ((A.test i).workingAnchor + K) T := by
  classical
  obtain ⟨far, K, T, hfarBase, hcuts⟩ :=
    exists_coupled_ready_cuts_bounded_window Q derivativeFar cutFloor
  have hreadyBase (i : ι) (u : ℝ) (h : far.threshold.Ready (A.test i).path u) :
      base.threshold.Ready (A.test i).path u :=
    hbase i u (hfarBase i u h)
  have hfamily (i : ι) :
      ∃ (cut start : ℝ) (side : Bool → ℝ → ℝ) (N : AngularNarrowing (A.test i).geometry p),
        let V := {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}
        (A.test i).geometry.commonStart < start ∧ cut < start ∧
        ((A.test i).BackstepEligible far.threshold →
          cut = (A.test i).workingAnchor - R.backstep ∧
          start < (A.test i).workingAnchor - R.backstep + 1) ∧
        start ≤ max ((A.test i).workingAnchor + K) T ∧
        (∀ sign u, start ≤ u →
          side sign u ∈ Ioo (((A.test i).geometry.room sign p).good u)
            (((A.test i).geometry.room sign p).side u)) ∧
        N.geometry.commonStart = start ∧
        (∀ sign j, ((N.geometry.room sign j).domain ⊆
          (rootClippedRoom (A.test i).geometry sign j).domain ∩ {z : ℂ | start < z.re})) ∧
        (∀ sign, (N.geometry.room sign p).side = side sign) ∧
        N.geometry.sideWeight = (A.test i).geometry.sideWeight ∧
        N.geometry.sidePower = (A.test i).geometry.sidePower ∧
        fullCoupledDomain N.geometry p = V ∧
        IsOpen (fullCoupledDomain N.geometry p) ∧
        (∀ sign, EqOn (N.geometry.sideDefining sign p)
          (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower)
          (closure (fullCoupledDomain N.geometry p))) ∧
        (∀ a : ℝ, (A.test i).geometry.commonStart ≤ a →
          (∀ v, a - 1 ≤ v → far.threshold.Ready (A.test i).path v) →
          ∀ u : ℝ, a + 1 ≤ u → (u : ℂ) ∈ V) ∧
        (∀ z ∈ V, 0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower z).re) ∧
        (∀ z : ℂ, start ≤ z.re → (∀ sign, signedHeight sign z < side sign z.re) →
          0 < (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re) ∧
        (∀ sign, Continuous (side sign)) ∧
        closure V ⊆ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | cut < z.re} ∧
        (∀ z ∈ closure V, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r →
          AnalyticOnNhd ℂ (inwardBiasedCoupledRate G i cut bias r) (closure V)) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (inwardBiasedCoupledLogarithm G i cut bias r) (closure V)) ∧
        (∀ r z, p ≤ r → z ∈ closure V →
          Complex.exp (inwardBiasedCoupledLogarithm G i cut bias r z) =
            inwardBiasedCoupledRate G i cut bias r z) ∧
        (∀ r z, p ≤ r → z ∈ closure V →
          ‖inwardBiasedCoupledRate G i cut bias r z - fullCoupledRate G i r z‖ ≤
            error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ closure V →
          ‖inwardBiasedCoupledLogarithm G i cut bias r z - fullRawLog G i r z‖ ≤
            error.value z.re) ∧
        (∀ z ∈ closure V,
          (∀ r, p ≤ r → ‖inwardBiasedCoupledRate G i cut bias r z‖ ≤
            D * (A.test i).path.scale p z.re) ∧
          ‖inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z‖ ≤ D * (A.test i).path.scale p z.re) ∧
        NarrowingControlledBy N rawError
          (max A.commonBound (max (4 * (2 * M * Real.exp 2))
            (4 * (2 * M * Real.exp 2) * A.commonBound / Q.epsilon p)))
          (max Q.bufferPower (Q.polylogPower + 1)) := by
    obtain ⟨cut₀, start, hcutFloor₀, hmargin₀, hstartBound, hready₀, hforward₀, hwindow⟩ := hcuts i
    let cut := max cut₀ ((A.test i).workingAnchor - R.backstep)
    have hcutFloor : cutFloor ≤ cut := hcutFloor₀.trans (le_max_left _ _)
    have hcutAnchor : (A.test i).workingAnchor - R.backstep ≤ cut := le_max_right _ _
    have hmargin : max (A.test i).geometry.commonStart cut + 1 / 2 ≤ start := by
      dsimp only [cut]
      rw [← (A.test i).geometry_backstep, max_comm cut₀, ← max_assoc, max_self]
      exact hmargin₀
    have hready : ∀ u, cut ≤ u → far.threshold.Ready (A.test i).path u :=
      fun u hu => hready₀ u ((le_max_left _ _).trans hu)
    have hforward : (A.test i).BackstepEligible far.threshold →
        cut = (A.test i).workingAnchor - R.backstep ∧
        start < (A.test i).workingAnchor - R.backstep + 1 := by
      intro hel
      obtain ⟨hc, hs⟩ := hforward₀ hel
      exact ⟨max_eq_right (by linarith), hs⟩
    have hstart : (A.test i).geometry.commonStart < start := by
      have : (A.test i).geometry.commonStart ≤ max (A.test i).geometry.commonStart cut := le_max_left _ _
      linarith
    have hcutStart : cut < start := by
      have : cut ≤ max (A.test i).geometry.commonStart cut := le_max_right _ _
      linarith
    obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower,
        hbounds, hinner, hpoint, hrawBand⟩ := hcorrection i cut hcutFloor hcutAnchor
      (fun u hu => hreadyBase i u (hready u hu))
    have hcontinuous := continuousOn_inwardBiasedCoupledBarrier
      (W := (A.test i).geometry.sideWeight) (K := (A.test i).geometry.sidePower) G hscale
      (hlog p (Or.inl le_rfl)) (fun z hz => lt_of_lt_of_le (by norm_num) (hlogLower z hz))
    have hzero (sign : Bool) (u : ℝ) (hu : start ≤ u) :
        ∃ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
            (((A.test i).geometry.room sign p).side u),
          (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 :=
      (hpoint u (hstart.trans_le hu) (hcutStart.trans_le hu) sign).2
    have htransverse (sign : Bool) (u : ℝ) (hu : start ≤ u) (v : ℝ)
        (hv : v ∈ Ioo (((A.test i).geometry.room sign p).good u)
          (((A.test i).geometry.room sign p).side u))
        (hroot : (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u v)).re = 0) :
        ∃ d : ℝ, d < 0 ∧ HasDerivAt
          (fun t : ℝ => (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u t)).re) d v :=
      (hvertical i cut hcutFloor hcutAnchor (fun w hw => hfarBase i w (hready w hw))
        sign u (hmargin.trans hu) v hv hroot).1
    obtain ⟨side, hsideContinuous, hside, hclosure, hpositive⟩ :=
      exists_coupled_outer_graphs_of_transverse_zeros G Q hstart hcutStart
        hcontinuous hinner hzero htransverse
    have hgap (sign : Bool) (u : ℝ) (hu : start < u) :
        (A.test i).geometry.epsilon p /
            ((2 * M * Real.exp 2) * ((A.test i).path.rate p u) ^ 2) ≤
          side sign u - ((A.test i).geometry.room sign p).good u := by
      have hcommon : (A.test i).geometry.commonStart < u := hstart.trans hu
      have hroom : ((A.test i).geometry.room sign p).start < u := by
        rwa [(A.test i).geometry.common_start]
      have hpath := (A.test i).geometry.path_start.trans_lt hcommon
      have hcutU : cut < u := hcutStart.trans hu
      have herror := (hnumeric i u hcommon (hreadyBase i u (hready u hcutU.le))).1
      have hsideSpec := hside sign u hu.le
      have hderiv := (hvertical i cut hcutFloor hcutAnchor (fun w hw => hfarBase i w (hready w hw))
        sign u (hmargin.trans hu.le) (side sign u) hsideSpec.1 hsideSpec.2.1).2
      exact inwardBiasedCoupledBarrier_zero_gap_lower_of_vertical_deriv_le hM hroom herror
        hsideSpec.1 (hpoint u hcommon hcutU sign).1 hsideSpec.2.1 hderiv
    obtain ⟨N, hNstart, hNdomains, hNside, _, hNweight, hNpower, hNerror, hNbuffer,
        hNdomainEq, hNopen, hNdefining, hNconstant, hNpolylog⟩ :=
      exists_inward_side_narrowing_controls (A.test i).geometry start hstart.le side hsideContinuous
        (fun sign u hu => (hside sign u hu).1)
        (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower)
        rawError (2 * M * Real.exp 2) (by positivity)
        (fun sign u hu => (hside sign u hu.le).2.1) hgap (fun z hz => hpositive z hz.1.le hz.2)
        (fun sign z hz hlate hd => hrawBand sign z
          (rootClippedRoom_domain_subset (A.test i).geometry sign p hz) hd (hcutStart.trans hlate))
    have hNcontrols : NarrowingControlledBy N rawError
        (max A.commonBound (max (4 * (2 * M * Real.exp 2))
          (4 * (2 * M * Real.exp 2) * A.commonBound / Q.epsilon p)))
        (max Q.bufferPower (Q.polylogPower + 1)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u
        exact le_of_eq (hNerror u)
      · have hratio :
            4 * (2 * M * Real.exp 2) * (A.test i).geometry.constant /
                (A.test i).geometry.epsilon p ≤
              4 * (2 * M * Real.exp 2) * A.commonBound / Q.epsilon p := by
          rw [Q.epsilon_fixed i p]
          apply div_le_div_of_nonneg_right ?_ (Q.epsilon_positive p).le
          exact mul_le_mul_of_nonneg_left (A.geometry_bound i) (by positivity)
        exact hNconstant.trans <| max_le_max (A.geometry_bound i)
          (max_le_max le_rfl hratio)
      · exact le_of_eq hNpolylog
      · rw [hNbuffer]
        exact max_le_max (Q.buffer_bound i) (Nat.succ_le_succ (Q.polylog_bound i))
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
    refine ⟨cut, start, side, N, hstart, hcutStart, hforward, hstartBound hpos,
      fun sign u hu => (hside sign u hu).1, hNstart, hNdomains, hNside,
      hNweight, hNpower, hNdomainEq, hNopen, hNdefining,
      fun a ha hr u hu => hreal u ((hwindow a ha hr).trans_le hu),
      fun z hz => hpositive z hz.1.le hz.2, hpositive, hsideContinuous, hclosure,
      fun z hz => hready z.re (hclosure hz).2.le,
      fun r hr => (hscale r hr).mono hclosure,
      fun r hr => (hlog r hr).mono hclosure,
      fun r z hr hz => hidentity r z hr (hclosure hz),
      fun r z hr hz => hscaleError r z hr (hclosure hz),
      fun r z hr hz => hlogError r z hr (hclosure hz),
      fun z hz => hbounds z (hclosure hz), hNcontrols⟩
  choose cut start side N hstart hcutStart hforward hstartBound hside hNstart hNdomains hNside
    hNweight hNpower hdomain hopen hNdefining heligible hpositive hpositiveStart hcontinuous hclosure
    hgraphReady hscale hlog hidentity hscaleError hlogError hbounds hNcontrols using hfamily
  have hdomains (i : ι) (sign : Bool) (j : Fin m) :
      ((N i).geometry.room sign j).domain ⊆ (rootClippedRoom (A.test i).geometry sign j).domain :=
    fun z hz => (hNdomains i sign j hz).1
  have hclipped (i : ι) (sign : Bool) :
      coupledDomain (N i).geometry sign p ⊆
        coupledDomain (rootClippedGeometry (A.test i).geometry) sign p :=
    angularNarrowing_coupled_subset_rootClipped (N i) (hdomains i) sign
  have hclosureOriginal (i : ι) : closure (fullCoupledDomain (N i).geometry p) ⊆
      fullCoupledDomain (A.test i).geometry p := by
    intro z hz
    rw [hdomain i] at hz
    obtain ⟨sign, hsign⟩ := (hclosure i hz).1
    exact ⟨sign, (rootClippedNarrowing (A.test i).geometry p).coupled_subset sign hsign⟩
  have hNready (i : ι) (z : ℂ) (hz : z ∈ fullCoupledDomain (N i).geometry p) :
      far.threshold.Ready (A.test i).path z.re := by
    rw [hdomain i] at hz
    exact hgraphReady i z (subset_closure hz)
  refine ⟨{
    far := far
    narrowing := N
    domain_open := hopen
    ready := hNready
    full_forward := fun i a ha hr u hu => by
      rw [hdomain i]
      exact heligible i a ha hr u hu
    sideWeight := Q.sideWeight
    side_weight_bound := fun i => by
      rw [hNweight i]
      exact Q.side_weight_bound i
    value := fullCoupledValue G
    value_continuous := fun i z hz =>
      (contDiffOn_fullCoupledValue Q i z (hclosureOriginal i hz.1)
        ⟨hz.2.1, far.packet_ready i z.re hz.2.2⟩).continuousAt.continuousWithinAt
    value_smooth := fun i z hz =>
      (contDiffOn_fullCoupledValue Q i z (hclosureOriginal i (subset_closure hz.1))
        ⟨hz.2.le, far.packet_ready i z.re (hNready i z hz.1)⟩).contDiffWithinAt
    value_on := fun i sign z hz => fullCoupledValue_eqOn Q i sign ((N i).coupled_subset sign hz)
    rawRate := fullCoupledRate G
    rate_on := fun i sign l hl z hz =>
      fullCoupledRate_eqOn Q i sign l hl ((N i).coupled_subset sign hz)
    rawLog := fullRawLog G
    raw_log_piece := fun i sign j l z hj hz hmem =>
      fullRawLog_on_piece G hj hz (hclipped i sign hmem) l
    raw_log_join := fun i sign j hj l z hz hmem =>
      fullRawLog_on_collar G hj hz (hclipped i sign hmem) l
    scale := fun i => inwardBiasedCoupledRate G i (cut i) bias
    logarithm := fun i => inwardBiasedCoupledLogarithm G i (cut i) bias
    scale_holomorphic := fun i l hl => by
      simpa only [hdomain i] using hscale i l hl
    logarithm_holomorphic := fun i l hl => by
      simpa only [hdomain i] using hlog i l hl
    lifted_identity := fun i l z hl hz => by
      rw [hdomain i] at hz
      exact hidentity i l z hl (subset_closure hz)
    error := error
    scale_approximation := fun i l z hl hz => by
      rw [hdomain i] at hz
      exact hscaleError i l z hl (subset_closure hz)
    logarithm_approximation := fun i l z hl hz => by
      rw [hdomain i] at hz
      exact hlogError i l z hl (subset_closure hz)
    comparison := D
    comparison_positive := hD
    scale_real_bound := fun i z hz => by
      rw [hdomain i] at hz
      exact (Complex.re_le_norm _).trans ((hbounds i z hz).1 p le_rfl)
    barrier_bound := fun i z hz => by
      change (inwardBiasedCoupledBarrier G i (cut i) bias (N i).geometry.sideWeight
        (N i).geometry.sidePower z).re ≤ D * (A.test i).path.scale p z.re
      rw [hNweight i, hNpower i]
      rw [hdomain i] at hz
      exact (Complex.re_le_norm _).trans (hbounds i z hz).2
    side_defining := fun i sign z hz => by
      change (N i).geometry.sideDefining sign p z =
        inwardBiasedCoupledBarrier G i (cut i) bias (N i).geometry.sideWeight
          (N i).geometry.sidePower z
      rw [hNweight i, hNpower i]
      have hsubset : coupledDomain (N i).geometry sign p ⊆
          fullCoupledDomain (N i).geometry p := fun w hw => ⟨sign, hw⟩
      exact hNdefining i sign (closure_mono hsubset hz)
    positive := fun i z hz => by
      change 0 < (inwardBiasedCoupledBarrier G i (cut i) bias (N i).geometry.sideWeight
        (N i).geometry.sidePower z).re
      rw [hNweight i, hNpower i]
      rw [hdomain i] at hz
      exact hpositive i z hz
    side_fringe := fun i z hz hzero => by
      change (inwardBiasedCoupledBarrier G i (cut i) bias (N i).geometry.sideWeight
        (N i).geometry.sidePower z).re = 0 at hzero
      rw [hNweight i, hNpower i] at hzero
      rw [(hopen i).frontier_eq, hdomain i] at hz
      obtain ⟨hzc, hzV⟩ := hz
      have hclosed : IsClosed {w : ℂ | start i ≤ w.re ∧
          ∀ sign, signedHeight sign w ≤ side i sign w.re} := by
        have heq : {w : ℂ | start i ≤ w.re ∧ ∀ sign, signedHeight sign w ≤ side i sign w.re} =
            {w : ℂ | start i ≤ w.re} ∩ ⋂ sign, {w : ℂ | signedHeight sign w ≤ side i sign w.re} := by
          ext w
          simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
        rw [heq]
        exact (isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_iInter fun sign => isClosed_le
            (continuous_const.mul Complex.continuous_im)
            ((hcontinuous i sign).comp Complex.continuous_re))
      obtain ⟨hre, hle⟩ := closure_minimal
        (fun w (hw : w ∈ {w : ℂ | start i < w.re ∧ ∀ sign, signedHeight sign w < side i sign w.re}) =>
          (⟨hw.1.le, fun sign => (hw.2 sign).le⟩ : start i ≤ w.re ∧
            ∀ sign, signedHeight sign w ≤ side i sign w.re))
        hclosed hzc
      by_cases hall : ∀ sign, signedHeight sign z < side i sign z.re
      · exact absurd hzero (hpositiveStart i z hre hall).ne'
      simp only [not_forall, not_lt] at hall
      obtain ⟨sign, hge⟩ := hall
      have hs := hside i sign z.re hre
      have hcommon : (A.test i).geometry.commonStart < z.re := (hstart i).trans_le hre
      have hroomStart : ((A.test i).geometry.room sign p).start < z.re := by
        rw [(A.test i).geometry.common_start]
        exact hcommon
      have hordered := ((A.test i).geometry.room sign p).ordered z.re hroomStart
      have hcollar := ((A.test i).geometry.room sign p).collar_positive z.re hroomStart
      have hwidth := ((A.test i).geometry.room sign p).side_positive z.re hroomStart
      have hgood := (((A.test i).geometry.room sign p).collar_small z.re hroomStart).1
      have hlow := hle sign
      refine ⟨sign, mem_coupledDomain_of_nonneg_below_outer_side _ sign p hcommon
        (by linarith [hs.1]) (by linarith [hs.2]), ⟨hroomStart, ?_, ?_⟩, ?_, ?_⟩
      · linarith [hs.1, hordered.1]
      · linarith [hs.2, hordered.2.2]
      · linarith [hs.1]
      · linarith [hs.2] }, ?_⟩
  refine ⟨?_, max K 1, T, ?_⟩
  · intro i
    exact hNcontrols i
  · intro i
    change (N i).geometry.commonStart ≤ max ((A.test i).workingAnchor + max K 1) T
    rw [hNstart i]
    exact (hstartBound i).trans (max_le_max (add_le_add le_rfl (le_max_left _ _)) le_rfl)

end Hilbert16.Separation
