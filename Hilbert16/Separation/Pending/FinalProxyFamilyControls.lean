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
import Hilbert16.Separation.FinalDerivative
import Hilbert16.Separation.FinalProxyFamily
import Hilbert16.Separation.FinalTerminal
import Hilbert16.Separation.FinalZeroMargins
import Hilbert16.Separation.InwardBandPositivity
import Hilbert16.Separation.InwardBias
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.NarrowedDomains
import Hilbert16.Separation.OuterDerivativeThreshold
import Hilbert16.Separation.Pending.FinalSideNarrowingControls
import Hilbert16.Separation.Pending.ReadyCutsBounded
import Hilbert16.Separation.PositiveCorrections
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TerminalBarrier
import Hilbert16.Separation.VerticalZeros
import Hilbert16.Separation.ZeroGraphs
/-!
# The final proxy family with member narrowing controls

`exists_final_coupled_proxy_family` returning the proxy family together with the controls of its
narrowings: one raw error (the common raw-error modulus of the final side narrowings), the final width
constant `max commonBound (max (4D) (4D/ε_p))` with `D = 8 e²`, and the buffer power
`bufferPower + 1` of the quantitative control.
Source: 03-separation.tex:321–433,1336–1427 (1358–1360).
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- At the final retained index the proxy family has member narrowing controls with one raw error,
the final width constant and one buffer power. Source: 03-separation.tex:321–433. -/
theorem exists_final_coupled_proxy_family_controls (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hlast : p.val + 1 = m) :
    ∃ (B : CoupledProxyFamily G) (rawError : VanishingModulus), (∀ i,
      NarrowingControlledBy (B.narrowing i) rawError
        (max A.commonBound (max (4 * (8 * Real.exp 2)) (4 * (8 * Real.exp 2) / Q.epsilon p)))
        (Q.bufferPower + 1)) ∧
      (0 < p.val → ∃ K T : ℝ, ∀ i,
        (B.narrowing i).geometry.commonStart ≤ max ((A.test i).workingAnchor + K) T) := by
  classical
  obtain ⟨base, error, bias, cutFloor, D, hfloor, hD, hQ, hbiasAnalytic, hbiasLimit,
      _, hbiasSmall, hcorrection⟩ := exists_inward_coupled_corrections_with_inner_positivity G Q
  obtain ⟨rawError, hraw⟩ := exists_final_terminal_raw_error G Q hlast hbiasLimit hbiasSmall
  obtain ⟨derivativeFar, hbase0, hderivative⟩ :=
    exists_coupled_outer_derivative_threshold base Q (cutFloor + 1)
  obtain ⟨far, K, T, hfarDerivative, hcuts⟩ :=
    exists_coupled_ready_cuts_bounded_window Q derivativeFar cutFloor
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
        (0 < p.val → start ≤ max ((A.test i).workingAnchor + max K 1) T) ∧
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
    obtain ⟨cut₀, start, hcutFloor₀, hgap₀, hstartBound, hready₀, hforward₀, hwindow⟩ := hcuts i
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
      fun hp => (hstartBound hp).trans (max_le_max (add_le_add le_rfl (le_max_left K 1)) le_rfl),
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
      · linarith [hs.2] }, rawError, ?_, ?_⟩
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
    refine ⟨max K 1, T, ?_⟩
    intro i
    rw [hNstart i]
    exact hstartBound i hp

end Hilbert16.Separation
