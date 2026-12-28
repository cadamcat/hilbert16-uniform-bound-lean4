import Hilbert16.Blueprint.Controls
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
import Hilbert16.Separation.AngularControls
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.InwardDefining
import Hilbert16.Separation.InwardNarrowing
import Hilbert16.Separation.InwardReplacementRooms
import Hilbert16.Separation.InwardRoomWidths
import Hilbert16.Separation.InwardRooms
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.NarrowedDomains
import Hilbert16.Separation.Pending.InwardSideNarrowingControls
import Hilbert16.Separation.Pending.NonfinalProxyAssembly
import Hilbert16.Separation.Pending.ReadyCutsMargin
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.TailNarrowing
import Hilbert16.Separation.TransverseZeroGraphs
import Hilbert16.Separation.VerticalZeros
/-!
# The nonfinal proxy assembly with member narrowing controls

`exists_coupled_proxy_family_of_vertical_barrier_deriv` (same hypotheses) returning the proxy family
together with the controls of its narrowings: the raw error of the hypotheses, the constant
`max commonBound (max (4D) (4D·commonBound/ε_p))` with the gap constant `D = 2 M e²`, and the buffer
power `max bufferPower (polylogPower + 1)` of the quantitative control.
Source: 03-separation.tex:321–433,1336–1427 (1358–1360),1376–1379.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

private theorem exists_inward_side_narrowing_controls_local
    {P : FreePath F} (geometry : AngularGeometry P)
    (start : ℝ) (hstart : geometry.commonStart ≤ start)
    (side : Bool → ℝ → ℝ) (hcontinuous : ∀ sign, Continuous (side sign))
    (hside : ∀ sign u, start ≤ u →
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u))
    (barrier : ℂ → ℂ) (rawError : VanishingModulus) (D : ℝ) (hD : 0 < D)
    (hzero : ∀ sign u, start < u → (barrier (atHeight sign u (side sign u))).re = 0)
    (hgap : ∀ sign u, start < u →
      geometry.epsilon p / (D * (P.rate p u) ^ 2) ≤
        side sign u - (geometry.room sign p).good u)
    (hpositive : ∀ z ∈ {w : ℂ | start < w.re ∧
      ∀ sign, signedHeight sign w < side sign w.re}, 0 < (barrier z).re)
    (hraw : ∀ sign z, z ∈ (rootClippedRoom geometry sign p).domain → start < z.re →
      z ∈ coupledDomain (rootClippedGeometry geometry) sign p →
      ‖barrier z - (geometry.determination sign p).barrier p
        geometry.sideWeight geometry.sidePower z‖ ≤ rawError.value z.re) :
    ∃ N : AngularNarrowing geometry p,
      N.geometry.commonStart = start ∧
      (∀ sign j, (N.geometry.room sign j).domain ⊆
        (rootClippedRoom geometry sign j).domain ∩ {z : ℂ | start < z.re}) ∧
      (∀ sign, (N.geometry.room sign p).side = side sign) ∧
      (∀ sign, N.geometry.sideDefining sign p =
        inwardBarrierExtension geometry p start side barrier sign) ∧
      N.geometry.sideWeight = geometry.sideWeight ∧
      N.geometry.sidePower = geometry.sidePower ∧
      (∀ u, N.geometry.error.value u = geometry.error.value u + rawError.value u) ∧
      N.geometry.bufferPower = max geometry.bufferPower (geometry.polylogPower + 1) ∧
      fullCoupledDomain N.geometry p =
        {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} ∧
      IsOpen (fullCoupledDomain N.geometry p) ∧
      (∀ sign, EqOn (N.geometry.sideDefining sign p) barrier
        (closure (fullCoupledDomain N.geometry p))) ∧
      N.geometry.constant ≤
        max geometry.constant (max (4 * D) (4 * D * geometry.constant / geometry.epsilon p)) ∧
      N.geometry.polylogPower = geometry.polylogPower := by
  classical
  let clipped := rootClippedGeometry geometry
  let base := tailAngularGeometry clipped start hstart
  let constant := max clipped.constant
    (max (4 * D) (4 * D * clipped.constant / clipped.epsilon p))
  have hconstant : clipped.constant ≤ constant := le_max_left _ _
  have hconstantPos := clipped.constant_positive.trans_le hconstant
  have hDC : 4 * D ≤ constant := (le_max_left _ _).trans (le_max_right _ _)
  have hDCepsilon : 4 * D * clipped.constant ≤ constant * clipped.epsilon p := by
    apply (div_le_iff₀ (clipped.epsilon_positive p)).mp
    exact (le_max_right _ _).trans (le_max_right _ _)
  let rooms := fun sign => inwardRoom (clipped.room sign p) start (side sign)
    (by rw [clipped.common_start]; exact hstart) (hcontinuous sign)
    (fun u hu => hside sign u hu.le)
  have hwidth (sign : Bool) (u : ℝ) (hu : start < u) :
      clipped.epsilon p / (constant * (P.rate p u) ^ 2) ≤ (rooms sign).collarWidth u ∧
      1 / (constant * P.rate p u * (1 + P.referenceLog p u) ^
        max clipped.bufferPower (clipped.polylogPower + 1)) ≤ (rooms sign).sideWidth u := by
    have hcommon := hstart.trans_lt hu
    have hroom : (clipped.room sign p).start < u := by rwa [clipped.common_start]
    have hroomStart : (clipped.room sign p).start ≤ start := by rwa [clipped.common_start]
    have hrate := clipped.rates_positive sign p u hroom
    refine ⟨inwardRoom_collar_lower (hstart := hroomStart) (hcontinuous := hcontinuous sign)
      (hside := fun u hu => hside sign u hu.le) (clipped.epsilon_positive p).le hrate
      clipped.constant_positive hD hconstant hDC (clipped.collar_width_lower sign p u hroom)
      (hgap sign u hu), ?_⟩
    exact inwardRoom_side_lower_of_rate_le_power
      (hstart := hroomStart) (hcontinuous := hcontinuous sign)
      (hside := fun u hu => hside sign u hu.le) hrate
      (by linarith only [clipped.reference_positive sign p p u hroom])
      clipped.constant_positive hD hconstant hDCepsilon
      (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      (rate_le_reference_power clipped p hcommon)
      (clipped.side_width_lower sign p u hroom) (hgap sign u hu)
  let error : VanishingModulus :=
    { value := fun u => geometry.error.value u + rawError.value u
      nonnegative := fun u => add_nonneg (geometry.error.nonnegative u) (rawError.nonnegative u)
      tends_zero := by simpa only [add_zero] using geometry.error.tends_zero.add rawError.tends_zero }
  let prepared := enlargeAngularControls base constant hconstant
    (max geometry.bufferPower (geometry.polylogPower + 1)) (le_max_left _ _)
    error (fun u => le_add_of_nonneg_right (rawError.nonnegative u))
  have hrooms (sign : Bool) (j : Fin m) {z : ℂ}
      (hz : z ∈ (prepared.room sign j).domain) :
      z ∈ (rootClippedRoom geometry sign j).domain ∩ {w : ℂ | start < w.re} := by
    refine ⟨⟨?_, hz.2⟩, hz.1⟩
    change (geometry.room sign j).start < z.re
    rw [geometry.common_start]
    exact hstart.trans_lt hz.1
  obtain ⟨hdefZero, hdefApproximation, hdefPositive, hdefClosure⟩ :=
    inwardBarrierExtension_defining_data geometry p hstart side hcontinuous hside
      barrier rawError hzero hpositive hraw
  let data : InwardSideData prepared p :=
    { side := side
      continuous_side := hcontinuous
      between := fun sign u hu => hside sign u hu.le
      defining := inwardBarrierExtension geometry p start side barrier
      zero := hdefZero
      approximation := fun sign z hz =>
        hdefApproximation sign z (hrooms sign p hz).1 (hrooms sign p hz).2
      positive := fun sign z hz hbelow =>
        hdefPositive sign z (hrooms sign p hz).1 (hrooms sign p hz).2 hbelow
      collar_lower := fun sign u hu => (hwidth sign u hu).1
      side_width_lower := fun sign u hu => (hwidth sign u hu).2 }
  let narrow := inwardSideNarrowing data
  let N : AngularNarrowing geometry p :=
    { geometry := narrow.geometry
      domains := fun sign j z hz =>
        (rootClippedTailNarrowing geometry p start hstart).domains sign j
          (narrow.domains sign j hz)
      logarithms := fun _ _ => rfl
      backgrounds := fun _ _ => rfl
      weight := le_rfl
      power := le_rfl
      inner_epsilon := fun _ _ => rfl
      inner_joins := fun _ _ _ _ _ _ => rfl
      inner_rooms := fun _ _ _ hj _ _ => ⟨if_neg (ne_of_lt hj), if_neg (ne_of_lt hj)⟩
      coupled_subset := fun sign z hz =>
        (rootClippedTailNarrowing geometry p start hstart).coupled_subset sign
          (narrow.coupled_subset sign hz) }
  have hdomains (sign : Bool) (j : Fin m) : (N.geometry.room sign j).domain ⊆
      (rootClippedRoom geometry sign j).domain ∩ {z : ℂ | start < z.re} :=
    fun z hz => hrooms sign j (narrow.domains sign j hz)
  have hNside (sign : Bool) : (N.geometry.room sign p).side = side sign := by
    funext u
    change (if p = p then side sign u else _) = side sign u
    simp only [ite_true]
  have hNdefining (sign : Bool) : N.geometry.sideDefining sign p =
      inwardBarrierExtension geometry p start side barrier sign := by
    change (if p = p then inwardBarrierExtension geometry p start side barrier sign else _) = _
    simp only [ite_true]
  have hgraph := fullCoupledDomain_eq_inward_graph N hstart rfl
    (fun sign j z hz => (hdomains sign j hz).1) side hNside
    (fun sign u hu => (hside sign u hu.le).1)
  have hopen : IsOpen {z : ℂ | start < z.re ∧
      ∀ sign, signedHeight sign z < side sign z.re} := by
    have heq : {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} =
        {z : ℂ | start < z.re} ∩ ⋂ sign : Bool, {z : ℂ | signedHeight sign z < side sign z.re} := by
      ext z
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [heq]
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_iInter_of_finite fun sign => isOpen_lt
        (show Continuous (signedHeight sign) from continuous_const.mul Complex.continuous_im)
        ((hcontinuous sign).comp Complex.continuous_re))
  refine ⟨N, rfl, hdomains, hNside, hNdefining, rfl, rfl, fun _ => rfl, rfl,
    hgraph, ?_, ?_, ?_, ?_⟩
  · rw [hgraph]
    exact hopen
  · intro sign
    rw [hNdefining sign, hgraph]
    exact hdefClosure sign
  · change constant ≤ max geometry.constant
      (max (4 * D) (4 * D * geometry.constant / geometry.epsilon p))
    rfl
  · rfl

/-- The nonfinal proxy assembly returns member narrowing controls with one raw error, one constant
and one buffer power. Source: 03-separation.tex:321–433,1376–1379. -/
theorem exists_coupled_proxy_family_of_vertical_barrier_deriv_controls
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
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
    (hvertical : ∀ i (ub : ℝ), cutFloor ≤ ub →
      (∀ u, ub ≤ u → derivativeFar.threshold.Ready (A.test i).path u) →
      ∀ sign u, (A.test i).geometry.commonStart < u → ub < u →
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
    ∃ B : CoupledProxyFamily G, ∀ i, NarrowingControlledBy (B.narrowing i) rawError
      (max A.commonBound (max (4 * (2 * M * Real.exp 2))
        (4 * (2 * M * Real.exp 2) * A.commonBound / Q.epsilon p)))
      (max Q.bufferPower (Q.polylogPower + 1)) := by
  classical
  let K : ℝ := max A.commonBound (max (4 * (2 * M * Real.exp 2))
    (4 * (2 * M * Real.exp 2) * A.commonBound / Q.epsilon p))
  let Nb : ℕ := max Q.bufferPower (Q.polylogPower + 1)
  obtain ⟨far, hderivativeFar, hcuts⟩ := exists_coupled_ready_cuts_margin_window derivativeFar cutFloor
  have hreadyBase (i : ι) (u : ℝ) (h : far.threshold.Ready (A.test i).path u) :
      base.threshold.Ready (A.test i).path u :=
    hbase i u (hderivativeFar i u h)
  have hfamily (i : ι) :
      ∃ (cut start : ℝ) (side : Bool → ℝ → ℝ) (N : AngularNarrowing (A.test i).geometry p),
        let V := {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}
        (A.test i).geometry.commonStart < start ∧ cut < start ∧
        ((A.test i).BackstepEligible far.threshold →
          cut = (A.test i).workingAnchor - R.backstep ∧
          start < (A.test i).workingAnchor - R.backstep + 1) ∧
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
        NarrowingControlledBy N rawError K Nb := by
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
      (hvertical i cut hcutFloor (fun w hw => hderivativeFar i w (hready w hw))
        sign u (hstart.trans_le hu) (hcutStart.trans_le hu) v hv hroot).1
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
      have hderiv := (hvertical i cut hcutFloor (fun w hw => hderivativeFar i w (hready w hw))
        sign u hcommon hcutU (side sign u) hsideSpec.1 hsideSpec.2.1).2
      exact inwardBiasedCoupledBarrier_zero_gap_lower_of_vertical_deriv_le hM hroom herror
        hsideSpec.1 (hpoint u hcommon hcutU sign).1 hsideSpec.2.1 hderiv
    obtain ⟨N, hNstart, hNdomains, hNside, _, hNweight, hNpower, hNerror, hNbuffer,
        hNdomainEq, hNopen, hNdefining, hNconstant, hNpolylog⟩ :=
      exists_inward_side_narrowing_controls_local (A.test i).geometry start hstart.le side hsideContinuous
        (fun sign u hu => (hside sign u hu).1)
        (inwardBiasedCoupledBarrier G i cut bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower)
        rawError (2 * M * Real.exp 2) (by positivity)
        (fun sign u hu => (hside sign u hu.le).2.1) hgap (fun z hz => hpositive z hz.1.le hz.2)
        (fun sign z hz hlate hd => hrawBand sign z
          (rootClippedRoom_domain_subset (A.test i).geometry sign p hz) hd (hcutStart.trans hlate))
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
    have hNconstantBound : N.geometry.constant ≤ K := by
      apply hNconstant.trans
      change max (A.test i).geometry.constant
          (max (4 * (2 * M * Real.exp 2))
            (4 * (2 * M * Real.exp 2) * (A.test i).geometry.constant /
              (A.test i).geometry.epsilon p)) ≤ K
      apply max_le_max (A.geometry_bound i)
      apply max_le_max le_rfl
      rw [Q.epsilon_fixed i p]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (A.geometry_bound i) (by positivity))
        (Q.epsilon_positive p).le
    have hNcontrolled : NarrowingControlledBy N rawError K Nb := by
      refine ⟨?_, hNconstantBound, ?_, ?_⟩
      · intro u
        rw [hNerror u]
      · rw [hNpolylog]
      · rw [hNbuffer]
        exact max_le_max (Q.buffer_bound i) (Nat.succ_le_succ (Q.polylog_bound i))
    refine ⟨cut, start, side, N, hstart, hcutStart, hforward,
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
      fun z hz => hbounds z (hclosure hz), hNcontrolled⟩
  choose cut start side N hstart hcutStart hforward hside hNstart hNdomains hNside
    hNweight hNpower hdomain hopen hNdefining heligible hpositive hpositiveStart hcontinuous hclosure
    hgraphReady hscale hlog hidentity hscaleError hlogError hbounds hcontrols using hfamily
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
  intro i
  exact hcontrols i

end Hilbert16.Separation
