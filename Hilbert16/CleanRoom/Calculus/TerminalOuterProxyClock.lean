import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalNonfinalDerivativeClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterBandClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterCutsClock
import Hilbert16.CleanRoom.Calculus.TerminalOuterShapeClock
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.BiasDomination
import Hilbert16.Separation.FinalDerivative
import Hilbert16.Separation.FinalTerminal
import Hilbert16.Separation.FinalZeroMargins
import Hilbert16.Separation.FirstLeafFamiliesPackage
import Hilbert16.Separation.InwardBandPositivity
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.InwardDefining
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.NarrowedDomains
import Hilbert16.Separation.Pending.FinalSideNarrowingControls
import Hilbert16.Separation.Pending.InwardSideNarrowingControls
import Hilbert16.Separation.Pending.NonfinalProxyAssembly
import Hilbert16.Separation.Pending.ProxyNarrowingControlsOfMembers
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
import Hilbert16.Separation.TransverseZeroGraphs
import Hilbert16.Separation.VerticalZeros
import Hilbert16.Separation.ZeroGraphs
/-! # The coupled holomorphic proxy on a bounded clock

At either kind of outer band the holomorphic proxy is built on a cut
that retains the clock allowance and has the displayed comparison factor.
Source: `03-separation.tex:91–112,372–433,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

set_option maxHeartbeats 4000000 in
theorem exists_coupled_proxy_family_of_vertical_barrier_deriv_margin_controls_explicit_clockWithin    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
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
    (derivativeFar : CoupledFarThreshold G) {vClock : ℝ} (derivativeClock : ClockValuesAtMost derivativeFar.threshold vClock)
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
    ∃ B : CoupledProxyFamily G, B.comparison = D ∧ ClockValuesAtMost B.far.threshold vClock ∧ (∀ i, NarrowingControlledBy (B.narrowing i) rawError
      (max A.commonBound (max (4 * (2 * M * Real.exp 2))
        (4 * (2 * M * Real.exp 2) * A.commonBound / Q.epsilon p)))
      (max Q.bufferPower (Q.polylogPower + 1))) ∧
      ∃ K : ℝ, ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K := by
  classical
  obtain ⟨far, K₀, T, farClock, hfarBase, hcuts⟩ :=
    exists_coupled_ready_cuts_bounded_window_clockWithin Q derivativeFar cutFloor derivativeClock
  -- the working anchors are positive, so one allowance after them also passes the far position
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max K₀ T := ⟨_, rfl⟩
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
        start ≤ (A.test i).workingAnchor + K ∧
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
    obtain ⟨cut₀, start, hcutFloor₀, hmargin₀, hstartBound₀, hready₀, hforward₀, hwindow⟩ := hcuts i
    have hstartBound : 0 < p.val → start ≤ (A.test i).workingAnchor + K := fun hp => by
      have hW := (A.test i).commonStart_lt_workingAnchor
      have h0 := (A.test i).geometry.commonStart_nonneg_of_smallest
      refine (hstartBound₀ hp).trans (max_le ?_ ?_) <;> rw [hK]
      · linarith [le_max_left K₀ T]
      · linarith [le_max_right K₀ T]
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
  refine ⟨rfl, farClock, ?_, max K 1, ?_⟩
  · intro i
    exact hNcontrols i
  · intro i
    change (N i).geometry.commonStart ≤ (A.test i).workingAnchor + max K 1
    rw [hNstart i]
    exact (hstartBound i).trans (add_le_add le_rfl (le_max_left _ _))

set_option maxHeartbeats 4000000 in
theorem exists_final_coupled_proxy_family_controls_explicit_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hlast : p.val + 1 = m)
    {vClock : ℝ} (clock : ClockValuesAtMost Q.far.threshold vClock) (absorbWeight : Bool := false) :
    ∃ (B : CoupledProxyFamily G) (rawError : VanishingModulus),
      B.comparison = outerComparisonFactor m Q.sideWeight absorbWeight ∧ ClockValuesAtMost B.far.threshold vClock ∧ (∀ i,
      NarrowingControlledBy (B.narrowing i) rawError
        (max A.commonBound (max (4 * (8 * Real.exp 2)) (4 * (8 * Real.exp 2) / Q.epsilon p)))
        (Q.bufferPower + 1)) ∧
      (0 < p.val → ∃ K : ℝ, ∀ i,
        (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K) := by
  classical
  obtain ⟨base, error, bias, cutFloor, D, hfloor, hDeq, hD, baseClock, hQ, hbiasAnalytic, hbiasLimit,
      _, hbiasSmall, hcorrection⟩ := exists_inward_coupled_corrections_with_inner_positivity_explicit_clockWithin G Q clock absorbWeight
  obtain ⟨rawError, hraw⟩ := exists_final_terminal_raw_error G Q hlast hbiasLimit hbiasSmall
  obtain ⟨derivativeFar, derivativeClock, hbase0, hderivative⟩ :=
    exists_coupled_outer_derivative_threshold_clockWithin base Q (cutFloor + 1) baseClock
  obtain ⟨far, K₀, T, farClock, hfarDerivative, hcuts⟩ :=
    exists_coupled_ready_cuts_bounded_window_clockWithin Q derivativeFar cutFloor derivativeClock
  -- the working anchors are positive, so one allowance after them also passes the far position
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max K₀ T := ⟨_, rfl⟩
  have hQFinal (i : ι) (u : ℝ) (hready : far.threshold.Ready (A.test i).path u) :
      Q.far.threshold.Ready (A.test i).path u :=
    hQ i u (hbase0 i u (hfarDerivative i u hready))
  have hnumeric (i : ι) (u : ℝ) (hcommon : (A.test i).geometry.commonStart < u)
      (hready : far.threshold.Ready (A.test i).path u) :
      (A.test i).geometry.error.value u < 1 ∧ 18 ≤ (A.test i).path.referenceLog p u := by
    obtain ⟨_, herror, hreference, _⟩ := hderivative i u hcommon (hfarDerivative i u hready)
    exact ⟨herror, hreference⟩
  have hfamily (i : ι) :
      ∃ (cut start : ℝ) (side : Bool → ℝ → ℝ)
        (N : AngularNarrowing (A.test i).geometry p),
        0 ≤ cut ∧ cutFloor ≤ cut ∧ (A.test i).geometry.commonStart < start ∧ cut < start ∧
        (0 < p.val → start ≤ (A.test i).workingAnchor + max K 1) ∧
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
        (N.geometry.commonStart = start ∧
          (∀ sign j, (N.geometry.room sign j).domain =
            (rootClippedRoom (A.test i).geometry sign j).domain ∩ {z : ℂ | start < z.re}) ∧
          (∀ sign, (N.geometry.room sign p).side = side sign) ∧
          (∀ sign, N.geometry.sideDefining sign p = fun z =>
            scalePowerBarrier (Complex.exp (Complex.exp z) - bias z)
              (subtractiveLogLift (Complex.exp z) (bias z)) (A.test i).geometry.sidePower) ∧
          N.geometry.sideWeight = (A.test i).geometry.sideWeight ∧
          N.geometry.sidePower = (A.test i).geometry.sidePower ∧
          (∀ u, N.geometry.error.value u = (A.test i).geometry.error.value u + rawError.value u) ∧
          N.geometry.constant ≤ max (A.test i).geometry.constant
            (max (4 * (8 * Real.exp 2))
              (4 * (8 * Real.exp 2) / (A.test i).geometry.epsilon p)) ∧
          N.geometry.polylogPower = (A.test i).geometry.polylogPower ∧
          N.geometry.bufferPower = (A.test i).geometry.bufferPower + 1 ∧
          NarrowingControlledBy N rawError
            (max (A.test i).geometry.constant
              (max (4 * (8 * Real.exp 2))
                (4 * (8 * Real.exp 2) / (A.test i).geometry.epsilon p)))
            ((A.test i).geometry.bufferPower + 1)) ∧
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | cut < z.re}
        let V := {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}
        IsOpen V ∧
        (∀ u : ℝ, start < u → (u : ℂ) ∈ V) ∧
        (∀ a : ℝ, (A.test i).geometry.commonStart ≤ a →
          (∀ v, a - 1 ≤ v → far.threshold.Ready (A.test i).path v) →
          ∀ u : ℝ, a + 1 ≤ u → (u : ℂ) ∈ V) ∧
        (∀ z ∈ V, 0 < (inwardBiasedCoupledBarrier G i cut bias
          (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z).re) ∧
        (∀ z : ℂ, start ≤ z.re → (∀ sign, signedHeight sign z < side sign z.re) →
          0 < (inwardBiasedCoupledBarrier G i cut bias
            (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z).re) ∧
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
    obtain ⟨cut₀, start, hcutFloor₀, hgap₀, hstartBound₀, hready₀, hforward₀, hwindow⟩ := hcuts i
    have hstartBound : 0 < p.val → start ≤ (A.test i).workingAnchor + K := fun hp => by
      have hW := (A.test i).commonStart_lt_workingAnchor
      have h0 := (A.test i).geometry.commonStart_nonneg_of_smallest
      refine (hstartBound₀ hp).trans (max_le ?_ ?_) <;> rw [hK]
      · linarith [le_max_left K₀ T]
      · linarith [le_max_right K₀ T]
    let cut := max cut₀ ((A.test i).workingAnchor - R.backstep)
    have hcutFloor : cutFloor ≤ cut := hcutFloor₀.trans (le_max_left _ _)
    have hcutAnchor : (A.test i).workingAnchor - R.backstep ≤ cut := le_max_right _ _
    have hgap : max (A.test i).geometry.commonStart cut + 1 / 2 ≤ start := by
      dsimp only [cut]
      rw [← (A.test i).geometry_backstep, max_comm cut₀, ← max_assoc, max_self]
      exact hgap₀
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
    have hcutNonneg : 0 ≤ cut := hfloor.trans hcutFloor
    have hpSmall : p = (A.test i).path.smallestNode := by
      apply Fin.ext
      have hsmallest := (A.test i).path.smallest_last
      omega
    obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower,
        hbounds, hinner, hpoint⟩ := hcorrection i cut hcutFloor hcutAnchor
      (fun u hu => hbase0 i u (hfarDerivative i u (hready u hu)))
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
      have hpath := (A.test i).geometry.path_start.trans_lt hcommon
      obtain ⟨hlate, herror, hreference, hrate⟩ := hderivative i u hcommon
        (hfarDerivative i u (hready u (hcutStart.trans_le hu).le))
      exact inwardBiasedCoupledBarrier_smallest_strictAntiOn Q hpSmall hfloor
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
      have hpath := (A.test i).geometry.path_start.trans_lt hcommon
      obtain ⟨hlate, herror, hreference, _⟩ := hderivative i u hcommon
        (hfarDerivative i u (hready u (hcutStart.trans_le hu).le))
      exact inwardBiasedCoupledBarrier_smallest_zero_gap_lower Q hpSmall hfloor
        hbiasAnalytic hbiasSmall (by rwa [(A.test i).geometry.common_start]) hlate
        herror.le hreference (by linarith [(A.test i).geometry.sidePower_lower])
        (A.test i).geometry.sidePower_upper (hside sign u hu).1
        ((hpoint u hcommon (hcutStart.trans_le hu)).2 sign).2.1
        (hside sign u hu).2.1
    have hzeroSide (sign : Bool) (u : ℝ) (hu : start < u) :
        (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u (side sign u))).re = 0 :=
      (hside sign u hu.le).2.1
    have hrawSide (sign : Bool) (z : ℂ) (hlate : start < z.re)
        (hz : z ∈ ((A.test i).geometry.room sign p).domain) :
        ‖terminalInwardBarrier G i sign cut (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias z -
          ((A.test i).geometry.determination sign p).barrier p
            (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z‖ ≤ rawError.value z.re := by
      have hpath : (A.test i).path.start < z.re :=
        (A.test i).geometry.path_start.trans_lt (hstart.trans hlate)
      have hcutLate : cut ≤ z.re := (hcutStart.trans hlate).le
      have hnum := hnumeric i z.re (hstart.trans hlate) (hready z.re hcutLate)
      exact hraw i sign cut (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z
        (hcutFloor.trans hcutLate) hz hnum.1.le hnum.2
        (A.test i).geometry.sidePower_lower (A.test i).geometry.sidePower_upper
    obtain ⟨N, hNstart, hNdomains, hNside, hNdefining, hNweight, hNpower, hNerror,
        hNconstant, hNpolylog, hNbuffer⟩ :=
      exists_final_side_narrowing_controls Q hlast i cut start bias rawError hstart side
        hsideContinuous (fun sign u hu => (hside sign u hu).1)
        (fun sign u hu => (hside sign u hu.le).2.1)
        (fun sign u hu => hmargin sign u hu.le) hrawSide
        (fun z hz => hpositive z hz.1.le hz.2)
    have hNcontrolled : NarrowingControlledBy N rawError
        (max (A.test i).geometry.constant
          (max (4 * (8 * Real.exp 2))
            (4 * (8 * Real.exp 2) / (A.test i).geometry.epsilon p)))
        ((A.test i).geometry.bufferPower + 1) := by
      refine ⟨fun u => le_of_eq (hNerror u), hNconstant, le_of_eq hNpolylog, ?_⟩
      rw [hNbuffer]
    have hdomains (sign : Bool) (j : Fin m) :
        (N.geometry.room sign j).domain ⊆ (rootClippedRoom (A.test i).geometry sign j).domain :=
      fun z hz => ((hNdomains sign j).subset hz).1
    have hclipped : coupledDomain N.geometry true p ⊆
        coupledDomain (rootClippedGeometry (A.test i).geometry) true p :=
      angularNarrowing_coupled_subset_rootClipped N hdomains true
    have hdomain : fullCoupledDomain N.geometry p =
        {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} :=
      fullCoupledDomain_eq_inward_graph N hstart.le hNstart hdomains side hNside
        (fun sign u hu => (hside sign u hu.le).1.1)
    have hV := hclosure
    have hreal (u : ℝ) (hu : start < u) :
        (u : ℂ) ∈ {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} := by
      refine ⟨hu, ?_⟩
      intro sign
      simp only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero]
      have hroom : ((A.test i).geometry.room sign p).start < u := by
        rw [(A.test i).geometry.common_start]
        exact hstart.trans hu
      exact (((A.test i).geometry.room sign p).collar_small u hroom).1.trans
        (hside sign u hu.le).1.1
    have hopen : IsOpen {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} := by
      have heq : {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} =
          {z : ℂ | start < z.re} ∩ ⋂ sign,
            {z : ℂ | signedHeight sign z < side sign z.re} := by
        ext z
        simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
      rw [heq]
      exact (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_iInter_of_finite fun sign => isOpen_lt
          (continuous_const.mul Complex.continuous_im)
          ((hsideContinuous sign).comp Complex.continuous_re))
    let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
      {z : ℂ | cut < z.re}
    let V := {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}
    have hgraphReady (z : ℂ) (hz : z ∈ closure V) : far.threshold.Ready (A.test i).path z.re := by
      exact hready z.re (hclosure hz).2.le
    refine ⟨cut, start, side, N, hcutNonneg, hcutFloor, hstart, hcutStart,
      fun hp => (hstartBound hp).trans (add_le_add le_rfl (le_max_left K 1)),
      hready, hforward, hsideContinuous, hside, hmargin,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨hNstart, hNdomains, hNside, hNdefining, hNweight, hNpower, hNerror,
        hNconstant, hNpolylog, hNbuffer, hNcontrolled⟩
    · exact hopen
    · intro u hu
      exact hreal u hu
    · exact fun a ha hr u hu => hreal u ((hwindow a ha hr).trans_le hu)
    · intro z hz
      exact hpositive z hz.1.le hz.2
    · exact hpositive
    · exact hclosure
    · exact hgraphReady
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
  choose cut start side N hcutNonneg hcutFloor hstart hcutStart hstartBound hready hforward
    hcontinuous hside hgap hNfields hgraph using hfamily
  choose hNstart hNdomains hNside hNdefining hNweight hNpower hNerror hNconstant
    hNpolylog hNbuffer hNcontrolled using hNfields
  choose hopen hreal heligible hpositive hpositiveStart hclosure hgraphReady hscale hlog hidentity
    hscaleError hlogError hlogLower hbounds using hgraph
  have hdomains (i : ι) (sign : Bool) (j : Fin m) :
      ((N i).geometry.room sign j).domain ⊆ (rootClippedRoom (A.test i).geometry sign j).domain :=
    fun z hz => ((hNdomains i sign j).subset hz).1
  have hclipped (i : ι) (sign : Bool) :
      coupledDomain (N i).geometry sign p ⊆
        coupledDomain (rootClippedGeometry (A.test i).geometry) sign p :=
    angularNarrowing_coupled_subset_rootClipped (N i) (hdomains i) sign
  have hdomain (i : ι) : fullCoupledDomain (N i).geometry p =
      {z : ℂ | start i < z.re ∧ ∀ sign, signedHeight sign z < side i sign z.re} :=
    fullCoupledDomain_eq_inward_graph (N i) (hstart i).le (hNstart i) (hdomains i)
      (side i) (hNside i) (fun sign u hu => (hside i sign u hu.le).1.1)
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
    domain_open := fun i => by simpa only [hdomain i] using hopen i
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
      rw [hNdefining i sign, hNweight i, hNpower i]
      have hsubset : coupledDomain (N i).geometry sign p ⊆
          fullCoupledDomain (N i).geometry p := fun w hw => ⟨sign, hw⟩
      have hfull : z ∈ closure (fullCoupledDomain (N i).geometry p) :=
        closure_mono hsubset hz
      rw [hdomain i] at hfull
      have hpSmall : p = (A.test i).path.smallestNode := by
        apply Fin.ext
        have h := (A.test i).path.smallest_last
        omega
      exact (inwardBiasedCoupledBarrier_smallest_eq_exp_model Q hpSmall (cut i)
        (A.test i).geometry.sideWeight (A.test i).geometry.sidePower bias
        (hclosure i hfull).1).symm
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
      rw [hdomain i, (hopen i).frontier_eq] at hz
      obtain ⟨hzc, hzV⟩ := hz
      have hclosed : IsClosed {w : ℂ | start i ≤ w.re ∧
          ∀ sign, signedHeight sign w ≤ side i sign w.re} := by
        have heq : {w : ℂ | start i ≤ w.re ∧ ∀ sign, signedHeight sign w ≤ side i sign w.re} =
            {w : ℂ | start i ≤ w.re} ∩ ⋂ sign,
              {w : ℂ | signedHeight sign w ≤ side i sign w.re} := by
          ext w
          simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
        rw [heq]
        exact (isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_iInter fun sign => isClosed_le
            (continuous_const.mul Complex.continuous_im)
            ((hcontinuous i sign).comp Complex.continuous_re))
      obtain ⟨hre, hle⟩ := closure_minimal
        (fun w (hw : w ∈ {z : ℂ | start i < z.re ∧
          ∀ sign, signedHeight sign z < side i sign z.re}) =>
          (⟨hw.1.le, fun sign => (hw.2 sign).le⟩ : start i ≤ w.re ∧
            ∀ sign, signedHeight sign w ≤ side i sign w.re))
        hclosed hzc
      by_cases hall : ∀ sign, signedHeight sign z < side i sign z.re
      · exact absurd hzero (hpositiveStart i z hre hall).ne'
      simp only [not_forall, not_lt] at hall
      obtain ⟨sign, hge⟩ := hall
      have heq : signedHeight sign z = side i sign z.re := le_antisymm (hle sign) hge
      have hs := (hside i sign z.re hre).1
      have hcommon : (A.test i).geometry.commonStart < z.re := (hstart i).trans_le hre
      have hroomStart : ((A.test i).geometry.room sign p).start < z.re := by
        rw [(A.test i).geometry.common_start]
        exact hcommon
      have hgood := (((A.test i).geometry.room sign p).collar_small z.re hroomStart).1
      have hordered := ((A.test i).geometry.room sign p).ordered z.re hroomStart
      have hcollar := ((A.test i).geometry.room sign p).collar_positive z.re hroomStart
      have hwidth := ((A.test i).geometry.room sign p).side_positive z.re hroomStart
      refine ⟨sign, mem_coupledDomain_of_nonneg_below_outer_side _ sign p hcommon
        (by linarith [hs.1]) (by linarith [hs.2]), ⟨hroomStart, ?_, ?_⟩, ?_, ?_⟩
      · linarith [hs.1, hordered.1]
      · linarith [hs.2, hordered.2.2]
      · linarith [hs.1]
      · linarith [hs.2] }, rawError, hDeq, farClock, ?_, ?_⟩
  · intro i
    rcases hNcontrolled i with ⟨herror, hconstant, hpolylog, hbuffer⟩
    have hconstantGlobal :
        max (A.test i).geometry.constant
            (max (4 * (8 * Real.exp 2))
              (4 * (8 * Real.exp 2) / (A.test i).geometry.epsilon p)) ≤
          max A.commonBound
            (max (4 * (8 * Real.exp 2)) (4 * (8 * Real.exp 2) / Q.epsilon p)) := by
      rw [Q.epsilon_fixed i p]
      exact max_le_max (A.geometry_bound i) le_rfl
    have hbufferGlobal : (A.test i).geometry.bufferPower + 1 ≤ Q.bufferPower + 1 :=
      Nat.succ_le_succ (Q.buffer_bound i)
    exact ⟨herror, hconstant.trans hconstantGlobal, hpolylog, hbuffer.trans hbufferGlobal⟩
  · intro hp
    refine ⟨max K 1, ?_⟩
    intro i
    rw [hNstart i]
    exact hstartBound i hp

theorem exists_controlled_coupled_proxy_family_explicit_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G) (hpos : 0 < p.val)
    {vClock : ℝ} (clock : ClockValuesAtMost Q.far.threshold vClock) (absorbWeight : Bool := false) :
    ∃ B : CoupledProxyFamily G, ClockValuesAtMost B.far.threshold vClock ∧ ProxyNarrowingControls B ∧
      (∃ K : ℝ, ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K) ∧
      B.comparison = outerComparisonFactor m Q.sideWeight absorbWeight := by
  by_cases hlast : p.val + 1 = m
  · obtain ⟨B, rawError, hcmp, farClock, hB, hK⟩ := exists_final_coupled_proxy_family_controls_explicit_clockWithin G Q hlast clock absorbWeight
    exact ⟨B, farClock, proxyNarrowingControls_of_members Q B rawError _ _ hB, hK hpos, hcmp⟩
  · have hnonfinal : p.val + 1 < m := by have := p.isLt; omega
    obtain ⟨base, error, rawError, bias, cutFloor, D, hfloor, hDeq, hD, baseClock, hQ, hnumeric,
        hbiasAnalytic, _, hbiasSmall, hbiasSector, hdominate, hcorrection⟩ :=
      exists_inward_coupled_corrections_with_outer_band_control_dominated_explicit_clockWithin G Q clock absorbWeight
    obtain ⟨derivativeFar, M, hM, derivativeClock, hbase, hvertical⟩ :=
      exists_nonfinal_inwardBiasedCoupledBarrier_vertical_deriv_control_clockWithin G Q S hnonfinal
        base bias cutFloor clock baseClock hfloor hbiasAnalytic hbiasSector hbiasSmall hdominate error
        (fun i ub hub hanchor hready => by
          obtain ⟨_, hscale, hlog, hidentity, _, hlogError, hlogLower, _⟩ :=
            hcorrection i ub hub hanchor hready
          exact ⟨hscale, hlog p (Or.inl le_rfl), fun z hz => hidentity p z le_rfl hz,
            fun z hz => hlogError p z (Or.inl le_rfl) hz, hlogLower⟩)
    obtain ⟨B, hcmp, farClock, hB, hK⟩ := exists_coupled_proxy_family_of_vertical_barrier_deriv_margin_controls_explicit_clockWithin G Q
      hpos base error rawError bias cutFloor D M hfloor hD hM hQ hnumeric hcorrection derivativeFar derivativeClock hbase hvertical
    exact ⟨B, farClock, proxyNarrowingControls_of_members Q B rawError _ _ hB, hK, hcmp.trans hDeq⟩

set_option maxHeartbeats 4000000 in
theorem exists_coupled_proxy_family_of_vertical_barrier_deriv_margin_controls_explicit_clockWithin_withSides    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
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
    (derivativeFar : CoupledFarThreshold G) {vClock : ℝ} (derivativeClock : ClockValuesAtMost derivativeFar.threshold vClock)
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
    ∃ B : CoupledProxyFamily G, B.comparison = D ∧ ClockValuesAtMost B.far.threshold vClock ∧ (∀ i, NarrowingControlledBy (B.narrowing i) rawError
      (max A.commonBound (max (4 * (2 * M * Real.exp 2))
        (4 * (2 * M * Real.exp 2) * A.commonBound / Q.epsilon p)))
      (max Q.bufferPower (Q.polylogPower + 1))) ∧
      (∀ i, (B.narrowing i).geometry.sideWeight = (A.test i).geometry.sideWeight ∧
        (B.narrowing i).geometry.sidePower = (A.test i).geometry.sidePower) ∧ ∃ K : ℝ, ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K := by
  classical
  obtain ⟨far, K₀, T, farClock, hfarBase, hcuts⟩ :=
    exists_coupled_ready_cuts_bounded_window_clockWithin Q derivativeFar cutFloor derivativeClock
  -- the working anchors are positive, so one allowance after them also passes the far position
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max K₀ T := ⟨_, rfl⟩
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
        start ≤ (A.test i).workingAnchor + K ∧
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
    obtain ⟨cut₀, start, hcutFloor₀, hmargin₀, hstartBound₀, hready₀, hforward₀, hwindow⟩ := hcuts i
    have hstartBound : 0 < p.val → start ≤ (A.test i).workingAnchor + K := fun hp => by
      have hW := (A.test i).commonStart_lt_workingAnchor
      have h0 := (A.test i).geometry.commonStart_nonneg_of_smallest
      refine (hstartBound₀ hp).trans (max_le ?_ ?_) <;> rw [hK]
      · linarith [le_max_left K₀ T]
      · linarith [le_max_right K₀ T]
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
  refine ⟨rfl, farClock, ?_, (fun i => ⟨hNweight i, hNpower i⟩), max K 1, ?_⟩
  · intro i
    exact hNcontrols i
  · intro i
    change (N i).geometry.commonStart ≤ (A.test i).workingAnchor + max K 1
    rw [hNstart i]
    exact (hstartBound i).trans (add_le_add le_rfl (le_max_left _ _))

set_option maxHeartbeats 4000000 in
theorem exists_final_coupled_proxy_family_controls_explicit_clockWithin_withSidesAtComparison (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hlast : p.val + 1 = m)
    {vClock : ℝ} (clock : ClockValuesAtMost Q.far.threshold vClock) (absorbWeight : Bool) :
    ∃ (B : CoupledProxyFamily G) (rawError : VanishingModulus),
      B.comparison = outerComparisonFactor m Q.sideWeight absorbWeight ∧ ClockValuesAtMost B.far.threshold vClock ∧ (∀ i,
      NarrowingControlledBy (B.narrowing i) rawError
        (max A.commonBound (max (4 * (8 * Real.exp 2)) (4 * (8 * Real.exp 2) / Q.epsilon p)))
        (Q.bufferPower + 1)) ∧
      (∀ i, (B.narrowing i).geometry.sideWeight = (A.test i).geometry.sideWeight ∧
        (B.narrowing i).geometry.sidePower = (A.test i).geometry.sidePower) ∧ (0 < p.val → ∃ K : ℝ, ∀ i,
        (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K) := by
  classical
  obtain ⟨base, error, bias, cutFloor, D, hfloor, hDeq, hD, baseClock, hQ, hbiasAnalytic, hbiasLimit,
      _, hbiasSmall, hcorrection⟩ := exists_inward_coupled_corrections_with_inner_positivity_explicit_clockWithin G Q clock absorbWeight
  obtain ⟨rawError, hraw⟩ := exists_final_terminal_raw_error G Q hlast hbiasLimit hbiasSmall
  obtain ⟨derivativeFar, derivativeClock, hbase0, hderivative⟩ :=
    exists_coupled_outer_derivative_threshold_clockWithin base Q (cutFloor + 1) baseClock
  obtain ⟨far, K₀, T, farClock, hfarDerivative, hcuts⟩ :=
    exists_coupled_ready_cuts_bounded_window_clockWithin Q derivativeFar cutFloor derivativeClock
  -- the working anchors are positive, so one allowance after them also passes the far position
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max K₀ T := ⟨_, rfl⟩
  have hQFinal (i : ι) (u : ℝ) (hready : far.threshold.Ready (A.test i).path u) :
      Q.far.threshold.Ready (A.test i).path u :=
    hQ i u (hbase0 i u (hfarDerivative i u hready))
  have hnumeric (i : ι) (u : ℝ) (hcommon : (A.test i).geometry.commonStart < u)
      (hready : far.threshold.Ready (A.test i).path u) :
      (A.test i).geometry.error.value u < 1 ∧ 18 ≤ (A.test i).path.referenceLog p u := by
    obtain ⟨_, herror, hreference, _⟩ := hderivative i u hcommon (hfarDerivative i u hready)
    exact ⟨herror, hreference⟩
  have hfamily (i : ι) :
      ∃ (cut start : ℝ) (side : Bool → ℝ → ℝ)
        (N : AngularNarrowing (A.test i).geometry p),
        0 ≤ cut ∧ cutFloor ≤ cut ∧ (A.test i).geometry.commonStart < start ∧ cut < start ∧
        (0 < p.val → start ≤ (A.test i).workingAnchor + max K 1) ∧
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
        (N.geometry.commonStart = start ∧
          (∀ sign j, (N.geometry.room sign j).domain =
            (rootClippedRoom (A.test i).geometry sign j).domain ∩ {z : ℂ | start < z.re}) ∧
          (∀ sign, (N.geometry.room sign p).side = side sign) ∧
          (∀ sign, N.geometry.sideDefining sign p = fun z =>
            scalePowerBarrier (Complex.exp (Complex.exp z) - bias z)
              (subtractiveLogLift (Complex.exp z) (bias z)) (A.test i).geometry.sidePower) ∧
          N.geometry.sideWeight = (A.test i).geometry.sideWeight ∧
          N.geometry.sidePower = (A.test i).geometry.sidePower ∧
          (∀ u, N.geometry.error.value u = (A.test i).geometry.error.value u + rawError.value u) ∧
          N.geometry.constant ≤ max (A.test i).geometry.constant
            (max (4 * (8 * Real.exp 2))
              (4 * (8 * Real.exp 2) / (A.test i).geometry.epsilon p)) ∧
          N.geometry.polylogPower = (A.test i).geometry.polylogPower ∧
          N.geometry.bufferPower = (A.test i).geometry.bufferPower + 1 ∧
          NarrowingControlledBy N rawError
            (max (A.test i).geometry.constant
              (max (4 * (8 * Real.exp 2))
                (4 * (8 * Real.exp 2) / (A.test i).geometry.epsilon p)))
            ((A.test i).geometry.bufferPower + 1)) ∧
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | cut < z.re}
        let V := {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}
        IsOpen V ∧
        (∀ u : ℝ, start < u → (u : ℂ) ∈ V) ∧
        (∀ a : ℝ, (A.test i).geometry.commonStart ≤ a →
          (∀ v, a - 1 ≤ v → far.threshold.Ready (A.test i).path v) →
          ∀ u : ℝ, a + 1 ≤ u → (u : ℂ) ∈ V) ∧
        (∀ z ∈ V, 0 < (inwardBiasedCoupledBarrier G i cut bias
          (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z).re) ∧
        (∀ z : ℂ, start ≤ z.re → (∀ sign, signedHeight sign z < side sign z.re) →
          0 < (inwardBiasedCoupledBarrier G i cut bias
            (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z).re) ∧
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
    obtain ⟨cut₀, start, hcutFloor₀, hgap₀, hstartBound₀, hready₀, hforward₀, hwindow⟩ := hcuts i
    have hstartBound : 0 < p.val → start ≤ (A.test i).workingAnchor + K := fun hp => by
      have hW := (A.test i).commonStart_lt_workingAnchor
      have h0 := (A.test i).geometry.commonStart_nonneg_of_smallest
      refine (hstartBound₀ hp).trans (max_le ?_ ?_) <;> rw [hK]
      · linarith [le_max_left K₀ T]
      · linarith [le_max_right K₀ T]
    let cut := max cut₀ ((A.test i).workingAnchor - R.backstep)
    have hcutFloor : cutFloor ≤ cut := hcutFloor₀.trans (le_max_left _ _)
    have hcutAnchor : (A.test i).workingAnchor - R.backstep ≤ cut := le_max_right _ _
    have hgap : max (A.test i).geometry.commonStart cut + 1 / 2 ≤ start := by
      dsimp only [cut]
      rw [← (A.test i).geometry_backstep, max_comm cut₀, ← max_assoc, max_self]
      exact hgap₀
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
    have hcutNonneg : 0 ≤ cut := hfloor.trans hcutFloor
    have hpSmall : p = (A.test i).path.smallestNode := by
      apply Fin.ext
      have hsmallest := (A.test i).path.smallest_last
      omega
    obtain ⟨_, hscale, hlog, hidentity, hscaleError, hlogError, hlogLower,
        hbounds, hinner, hpoint⟩ := hcorrection i cut hcutFloor hcutAnchor
      (fun u hu => hbase0 i u (hfarDerivative i u (hready u hu)))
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
      have hpath := (A.test i).geometry.path_start.trans_lt hcommon
      obtain ⟨hlate, herror, hreference, hrate⟩ := hderivative i u hcommon
        (hfarDerivative i u (hready u (hcutStart.trans_le hu).le))
      exact inwardBiasedCoupledBarrier_smallest_strictAntiOn Q hpSmall hfloor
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
      have hpath := (A.test i).geometry.path_start.trans_lt hcommon
      obtain ⟨hlate, herror, hreference, _⟩ := hderivative i u hcommon
        (hfarDerivative i u (hready u (hcutStart.trans_le hu).le))
      exact inwardBiasedCoupledBarrier_smallest_zero_gap_lower Q hpSmall hfloor
        hbiasAnalytic hbiasSmall (by rwa [(A.test i).geometry.common_start]) hlate
        herror.le hreference (by linarith [(A.test i).geometry.sidePower_lower])
        (A.test i).geometry.sidePower_upper (hside sign u hu).1
        ((hpoint u hcommon (hcutStart.trans_le hu)).2 sign).2.1
        (hside sign u hu).2.1
    have hzeroSide (sign : Bool) (u : ℝ) (hu : start < u) :
        (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u (side sign u))).re = 0 :=
      (hside sign u hu.le).2.1
    have hrawSide (sign : Bool) (z : ℂ) (hlate : start < z.re)
        (hz : z ∈ ((A.test i).geometry.room sign p).domain) :
        ‖terminalInwardBarrier G i sign cut (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower bias z -
          ((A.test i).geometry.determination sign p).barrier p
            (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z‖ ≤ rawError.value z.re := by
      have hpath : (A.test i).path.start < z.re :=
        (A.test i).geometry.path_start.trans_lt (hstart.trans hlate)
      have hcutLate : cut ≤ z.re := (hcutStart.trans hlate).le
      have hnum := hnumeric i z.re (hstart.trans hlate) (hready z.re hcutLate)
      exact hraw i sign cut (A.test i).geometry.sideWeight (A.test i).geometry.sidePower z
        (hcutFloor.trans hcutLate) hz hnum.1.le hnum.2
        (A.test i).geometry.sidePower_lower (A.test i).geometry.sidePower_upper
    obtain ⟨N, hNstart, hNdomains, hNside, hNdefining, hNweight, hNpower, hNerror,
        hNconstant, hNpolylog, hNbuffer⟩ :=
      exists_final_side_narrowing_controls Q hlast i cut start bias rawError hstart side
        hsideContinuous (fun sign u hu => (hside sign u hu).1)
        (fun sign u hu => (hside sign u hu.le).2.1)
        (fun sign u hu => hmargin sign u hu.le) hrawSide
        (fun z hz => hpositive z hz.1.le hz.2)
    have hNcontrolled : NarrowingControlledBy N rawError
        (max (A.test i).geometry.constant
          (max (4 * (8 * Real.exp 2))
            (4 * (8 * Real.exp 2) / (A.test i).geometry.epsilon p)))
        ((A.test i).geometry.bufferPower + 1) := by
      refine ⟨fun u => le_of_eq (hNerror u), hNconstant, le_of_eq hNpolylog, ?_⟩
      rw [hNbuffer]
    have hdomains (sign : Bool) (j : Fin m) :
        (N.geometry.room sign j).domain ⊆ (rootClippedRoom (A.test i).geometry sign j).domain :=
      fun z hz => ((hNdomains sign j).subset hz).1
    have hclipped : coupledDomain N.geometry true p ⊆
        coupledDomain (rootClippedGeometry (A.test i).geometry) true p :=
      angularNarrowing_coupled_subset_rootClipped N hdomains true
    have hdomain : fullCoupledDomain N.geometry p =
        {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} :=
      fullCoupledDomain_eq_inward_graph N hstart.le hNstart hdomains side hNside
        (fun sign u hu => (hside sign u hu.le).1.1)
    have hV := hclosure
    have hreal (u : ℝ) (hu : start < u) :
        (u : ℂ) ∈ {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} := by
      refine ⟨hu, ?_⟩
      intro sign
      simp only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero]
      have hroom : ((A.test i).geometry.room sign p).start < u := by
        rw [(A.test i).geometry.common_start]
        exact hstart.trans hu
      exact (((A.test i).geometry.room sign p).collar_small u hroom).1.trans
        (hside sign u hu.le).1.1
    have hopen : IsOpen {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} := by
      have heq : {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} =
          {z : ℂ | start < z.re} ∩ ⋂ sign,
            {z : ℂ | signedHeight sign z < side sign z.re} := by
        ext z
        simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
      rw [heq]
      exact (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_iInter_of_finite fun sign => isOpen_lt
          (continuous_const.mul Complex.continuous_im)
          ((hsideContinuous sign).comp Complex.continuous_re))
    let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
      {z : ℂ | cut < z.re}
    let V := {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}
    have hgraphReady (z : ℂ) (hz : z ∈ closure V) : far.threshold.Ready (A.test i).path z.re := by
      exact hready z.re (hclosure hz).2.le
    refine ⟨cut, start, side, N, hcutNonneg, hcutFloor, hstart, hcutStart,
      fun hp => (hstartBound hp).trans (add_le_add le_rfl (le_max_left K 1)),
      hready, hforward, hsideContinuous, hside, hmargin,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨hNstart, hNdomains, hNside, hNdefining, hNweight, hNpower, hNerror,
        hNconstant, hNpolylog, hNbuffer, hNcontrolled⟩
    · exact hopen
    · intro u hu
      exact hreal u hu
    · exact fun a ha hr u hu => hreal u ((hwindow a ha hr).trans_le hu)
    · intro z hz
      exact hpositive z hz.1.le hz.2
    · exact hpositive
    · exact hclosure
    · exact hgraphReady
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
  choose cut start side N hcutNonneg hcutFloor hstart hcutStart hstartBound hready hforward
    hcontinuous hside hgap hNfields hgraph using hfamily
  choose hNstart hNdomains hNside hNdefining hNweight hNpower hNerror hNconstant
    hNpolylog hNbuffer hNcontrolled using hNfields
  choose hopen hreal heligible hpositive hpositiveStart hclosure hgraphReady hscale hlog hidentity
    hscaleError hlogError hlogLower hbounds using hgraph
  have hdomains (i : ι) (sign : Bool) (j : Fin m) :
      ((N i).geometry.room sign j).domain ⊆ (rootClippedRoom (A.test i).geometry sign j).domain :=
    fun z hz => ((hNdomains i sign j).subset hz).1
  have hclipped (i : ι) (sign : Bool) :
      coupledDomain (N i).geometry sign p ⊆
        coupledDomain (rootClippedGeometry (A.test i).geometry) sign p :=
    angularNarrowing_coupled_subset_rootClipped (N i) (hdomains i) sign
  have hdomain (i : ι) : fullCoupledDomain (N i).geometry p =
      {z : ℂ | start i < z.re ∧ ∀ sign, signedHeight sign z < side i sign z.re} :=
    fullCoupledDomain_eq_inward_graph (N i) (hstart i).le (hNstart i) (hdomains i)
      (side i) (hNside i) (fun sign u hu => (hside i sign u hu.le).1.1)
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
    domain_open := fun i => by simpa only [hdomain i] using hopen i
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
      rw [hNdefining i sign, hNweight i, hNpower i]
      have hsubset : coupledDomain (N i).geometry sign p ⊆
          fullCoupledDomain (N i).geometry p := fun w hw => ⟨sign, hw⟩
      have hfull : z ∈ closure (fullCoupledDomain (N i).geometry p) :=
        closure_mono hsubset hz
      rw [hdomain i] at hfull
      have hpSmall : p = (A.test i).path.smallestNode := by
        apply Fin.ext
        have h := (A.test i).path.smallest_last
        omega
      exact (inwardBiasedCoupledBarrier_smallest_eq_exp_model Q hpSmall (cut i)
        (A.test i).geometry.sideWeight (A.test i).geometry.sidePower bias
        (hclosure i hfull).1).symm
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
      rw [hdomain i, (hopen i).frontier_eq] at hz
      obtain ⟨hzc, hzV⟩ := hz
      have hclosed : IsClosed {w : ℂ | start i ≤ w.re ∧
          ∀ sign, signedHeight sign w ≤ side i sign w.re} := by
        have heq : {w : ℂ | start i ≤ w.re ∧ ∀ sign, signedHeight sign w ≤ side i sign w.re} =
            {w : ℂ | start i ≤ w.re} ∩ ⋂ sign,
              {w : ℂ | signedHeight sign w ≤ side i sign w.re} := by
          ext w
          simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
        rw [heq]
        exact (isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_iInter fun sign => isClosed_le
            (continuous_const.mul Complex.continuous_im)
            ((hcontinuous i sign).comp Complex.continuous_re))
      obtain ⟨hre, hle⟩ := closure_minimal
        (fun w (hw : w ∈ {z : ℂ | start i < z.re ∧
          ∀ sign, signedHeight sign z < side i sign z.re}) =>
          (⟨hw.1.le, fun sign => (hw.2 sign).le⟩ : start i ≤ w.re ∧
            ∀ sign, signedHeight sign w ≤ side i sign w.re))
        hclosed hzc
      by_cases hall : ∀ sign, signedHeight sign z < side i sign z.re
      · exact absurd hzero (hpositiveStart i z hre hall).ne'
      simp only [not_forall, not_lt] at hall
      obtain ⟨sign, hge⟩ := hall
      have heq : signedHeight sign z = side i sign z.re := le_antisymm (hle sign) hge
      have hs := (hside i sign z.re hre).1
      have hcommon : (A.test i).geometry.commonStart < z.re := (hstart i).trans_le hre
      have hroomStart : ((A.test i).geometry.room sign p).start < z.re := by
        rw [(A.test i).geometry.common_start]
        exact hcommon
      have hgood := (((A.test i).geometry.room sign p).collar_small z.re hroomStart).1
      have hordered := ((A.test i).geometry.room sign p).ordered z.re hroomStart
      have hcollar := ((A.test i).geometry.room sign p).collar_positive z.re hroomStart
      have hwidth := ((A.test i).geometry.room sign p).side_positive z.re hroomStart
      refine ⟨sign, mem_coupledDomain_of_nonneg_below_outer_side _ sign p hcommon
        (by linarith [hs.1]) (by linarith [hs.2]), ⟨hroomStart, ?_, ?_⟩, ?_, ?_⟩
      · linarith [hs.1, hordered.1]
      · linarith [hs.2, hordered.2.2]
      · linarith [hs.1]
      · linarith [hs.2] }, rawError, hDeq, farClock, ?_, (fun i => ⟨hNweight i, hNpower i⟩), ?_⟩
  · intro i
    rcases hNcontrolled i with ⟨herror, hconstant, hpolylog, hbuffer⟩
    have hconstantGlobal :
        max (A.test i).geometry.constant
            (max (4 * (8 * Real.exp 2))
              (4 * (8 * Real.exp 2) / (A.test i).geometry.epsilon p)) ≤
          max A.commonBound
            (max (4 * (8 * Real.exp 2)) (4 * (8 * Real.exp 2) / Q.epsilon p)) := by
      rw [Q.epsilon_fixed i p]
      exact max_le_max (A.geometry_bound i) le_rfl
    have hbufferGlobal : (A.test i).geometry.bufferPower + 1 ≤ Q.bufferPower + 1 :=
      Nat.succ_le_succ (Q.buffer_bound i)
    exact ⟨herror, hconstant.trans hconstantGlobal, hpolylog, hbuffer.trans hbufferGlobal⟩
  · intro hp
    refine ⟨max K 1, ?_⟩
    intro i
    rw [hNstart i]
    exact hstartBound i hp

set_option maxHeartbeats 4000000 in
theorem exists_final_coupled_proxy_family_controls_explicit_clockWithin_withSides (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hlast : p.val + 1 = m)
    {vClock : ℝ} (clock : ClockValuesAtMost Q.far.threshold vClock) :
    ∃ (B : CoupledProxyFamily G) (rawError : VanishingModulus),
      B.comparison = (2 + |Q.sideWeight| * (m : ℝ)) * (Real.exp 1 + 1) ∧ ClockValuesAtMost B.far.threshold vClock ∧ (∀ i,
      NarrowingControlledBy (B.narrowing i) rawError
        (max A.commonBound (max (4 * (8 * Real.exp 2)) (4 * (8 * Real.exp 2) / Q.epsilon p)))
        (Q.bufferPower + 1)) ∧
      (∀ i, (B.narrowing i).geometry.sideWeight = (A.test i).geometry.sideWeight ∧
        (B.narrowing i).geometry.sidePower = (A.test i).geometry.sidePower) ∧ (0 < p.val → ∃ K : ℝ, ∀ i,
        (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K) :=
  exists_final_coupled_proxy_family_controls_explicit_clockWithin_withSidesAtComparison G Q hlast clock false

theorem exists_controlled_coupled_proxy_family_explicit_clockWithin_withSidesAtComparison (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G) (hpos : 0 < p.val)
    {vClock : ℝ} (clock : ClockValuesAtMost Q.far.threshold vClock) (absorbWeight : Bool) :
    ∃ B : CoupledProxyFamily G, ClockValuesAtMost B.far.threshold vClock ∧ ProxyNarrowingControls B ∧
      (∃ K : ℝ, ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K) ∧
      B.comparison = outerComparisonFactor m Q.sideWeight absorbWeight ∧
      (∀ i, (B.narrowing i).geometry.sideWeight = (A.test i).geometry.sideWeight ∧
        (B.narrowing i).geometry.sidePower = (A.test i).geometry.sidePower) := by
  by_cases hlast : p.val + 1 = m
  · obtain ⟨B, rawError, hcmp, farClock, hB, sides, hK⟩ := exists_final_coupled_proxy_family_controls_explicit_clockWithin_withSidesAtComparison G Q hlast clock absorbWeight
    exact ⟨B, farClock, proxyNarrowingControls_of_members Q B rawError _ _ hB, hK hpos, hcmp, sides⟩
  · have hnonfinal : p.val + 1 < m := by have := p.isLt; omega
    obtain ⟨base, error, rawError, bias, cutFloor, D, hfloor, hDeq, hD, baseClock, hQ, hnumeric,
        hbiasAnalytic, _, hbiasSmall, hbiasSector, hdominate, hcorrection⟩ :=
      exists_inward_coupled_corrections_with_outer_band_control_dominated_explicit_clockWithin G Q clock absorbWeight
    obtain ⟨derivativeFar, M, hM, derivativeClock, hbase, hvertical⟩ :=
      exists_nonfinal_inwardBiasedCoupledBarrier_vertical_deriv_control_clockWithin G Q S hnonfinal
        base bias cutFloor clock baseClock hfloor hbiasAnalytic hbiasSector hbiasSmall hdominate error
        (fun i ub hub hanchor hready => by
          obtain ⟨_, hscale, hlog, hidentity, _, hlogError, hlogLower, _⟩ :=
            hcorrection i ub hub hanchor hready
          exact ⟨hscale, hlog p (Or.inl le_rfl), fun z hz => hidentity p z le_rfl hz,
            fun z hz => hlogError p z (Or.inl le_rfl) hz, hlogLower⟩)
    obtain ⟨B, hcmp, farClock, hB, sides, hK⟩ := exists_coupled_proxy_family_of_vertical_barrier_deriv_margin_controls_explicit_clockWithin_withSides G Q
      hpos base error rawError bias cutFloor D M hfloor hD hM hQ hnumeric hcorrection derivativeFar derivativeClock hbase hvertical
    exact ⟨B, farClock, proxyNarrowingControls_of_members Q B rawError _ _ hB, hK, hcmp.trans hDeq, sides⟩

theorem exists_controlled_coupled_proxy_family_explicit_clockWithin_withSides (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G) (hpos : 0 < p.val)
    {vClock : ℝ} (clock : ClockValuesAtMost Q.far.threshold vClock) :
    ∃ B : CoupledProxyFamily G, ClockValuesAtMost B.far.threshold vClock ∧ ProxyNarrowingControls B ∧
      (∃ K : ℝ, ∀ i, (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K) ∧
      B.comparison = (2 + |Q.sideWeight| * (m : ℝ)) * (Real.exp 1 + 1) ∧
      (∀ i, (B.narrowing i).geometry.sideWeight = (A.test i).geometry.sideWeight ∧
        (B.narrowing i).geometry.sidePower = (A.test i).geometry.sidePower) :=
  exists_controlled_coupled_proxy_family_explicit_clockWithin_withSidesAtComparison G Q S hpos clock false

#print axioms exists_coupled_proxy_family_of_vertical_barrier_deriv_margin_controls_explicit_clockWithin_withSides
#print axioms exists_final_coupled_proxy_family_controls_explicit_clockWithin_withSides
#print axioms exists_controlled_coupled_proxy_family_explicit_clockWithin_withSides

#print axioms exists_coupled_proxy_family_of_vertical_barrier_deriv_margin_controls_explicit_clockWithin
#print axioms exists_final_coupled_proxy_family_controls_explicit_clockWithin
#print axioms exists_controlled_coupled_proxy_family_explicit_clockWithin

end Hilbert16.CleanRoom
