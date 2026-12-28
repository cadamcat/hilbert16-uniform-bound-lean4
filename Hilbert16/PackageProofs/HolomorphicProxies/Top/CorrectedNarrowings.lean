import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.AngularControls
import Hilbert16.PackageProofs.HolomorphicProxies.Top.BarrierApproximation
import Hilbert16.PackageProofs.HolomorphicProxies.Top.DefiningExtension
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandBias
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandFunctions
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandGraphs
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandZeros
import Hilbert16.PackageProofs.HolomorphicProxies.Top.GraphDomain
import Hilbert16.PackageProofs.HolomorphicProxies.Top.InwardRoomWidths
import Hilbert16.PackageProofs.HolomorphicProxies.Top.InwardRooms
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ProxyComparisonControl
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ReadyCuts
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ReplacementGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ReplacementRooms
import Hilbert16.PackageProofs.HolomorphicProxies.Top.RootClipping
import Hilbert16.PackageProofs.HolomorphicProxies.Top.RootClosure
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
import Hilbert16.PackageProofs.HolomorphicProxies.Top.TailGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ZeroGapThreshold
/-!
# Corrected first-band narrowings with their full closure data

The original family supplies the same bias, continuous zero sides, native
angular narrowing, and common comparisons. All analytic identities and
absolute errors hold on the whole retained closure.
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

/-- Produce native inward narrowings and all analytic, boundary, and
forward-ray data from the original controlled first-band family. -/
theorem exists_firstBand_corrected_narrowings (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0) :
    ∃ (far : CoupledFarThreshold G) (bias : ℂ → ℂ) (error : VanishingModulus) (comparison : ℝ),
      0 < comparison ∧ ∀ i, ∃ N : AngularNarrowing (A.test i).geometry p,
        IsOpen (fullCoupledDomain N.geometry p) ∧
        (∀ z ∈ fullCoupledDomain N.geometry p, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ a, (A.test i).geometry.commonStart ≤ a →
          (∀ u, a - 1 ≤ u → far.threshold.Ready (A.test i).path u) →
          ∀ u, a + 1 ≤ u → (u : ℂ) ∈ fullCoupledDomain N.geometry p) ∧
        N.geometry.sideWeight = (A.test i).geometry.sideWeight ∧
        N.geometry.sidePower = (A.test i).geometry.sidePower ∧
        (closure (fullCoupledDomain N.geometry p) ⊆ fullCoupledDomain (A.test i).geometry p) ∧
        (∀ z ∈ closure (fullCoupledDomain N.geometry p), ∀ l,
          AnalyticAt ℂ (firstBandBiasedScale (A.test i) p bias l) z ∧
          AnalyticAt ℂ (firstBandBiasedLog (A.test i) p bias l) z ∧
          Complex.exp (firstBandBiasedLog (A.test i) p bias l z) =
            firstBandBiasedScale (A.test i) p bias l z ∧
          ‖firstBandBiasedScale (A.test i) p bias l z - firstBandScale (A.test i) p l z‖ ≤
            error.value z.re ∧
          ‖firstBandBiasedLog (A.test i) p bias l z - firstBandLog (A.test i) p l z‖ ≤
            error.value z.re) ∧
        (∀ sign, EqOn (N.geometry.sideDefining sign p)
          (firstBandBiasedBarrier (A.test i) p bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower) (closure (coupledDomain N.geometry sign p))) ∧
        (∀ z ∈ fullCoupledDomain N.geometry p,
          0 < (firstBandBiasedBarrier (A.test i) p bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re) ∧
        (∀ z ∈ frontier (fullCoupledDomain N.geometry p),
          (firstBandBiasedBarrier (A.test i) p bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re = 0 →
          ∃ sign, z ∈ coupledDomain (A.test i).geometry sign p ∧
            z ∈ ((A.test i).geometry.room sign p).fringe) ∧
        (∀ z ∈ closure (fullCoupledDomain N.geometry p),
          (firstBandBiasedScale (A.test i) p bias p z).re ≤
            comparison * (A.test i).path.scale p z.re ∧
          (firstBandBiasedBarrier (A.test i) p bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower z).re ≤ comparison * (A.test i).path.scale p z.re) := by
  obtain ⟨base, bias, error, U, hU, hanalytic, _, hbounded, _, hprops, hzeros⟩ :=
    exists_firstBand_corrections_with_vertical_zeros G Q hp
  have hgood (i : ι) (sign : Bool) (u : ℝ) (hu : (A.test i).geometry.commonStart < u)
      (hready : base.threshold.Ready (A.test i).path u) := by
    have hstart : ((A.test i).geometry.room sign p).start < u := by
      rwa [(A.test i).geometry.common_start]
    have hg := (hprops i sign (atHeight sign u (((A.test i).geometry.room sign p).good u))
      (good_height_mem_band ((A.test i).geometry.room sign p) hstart)
      (by simpa only [atHeight_re] using hready)).2.2.2.2
    apply (hg ?_ ?_).2
    · rw [signedHeight_atHeight]
      exact (((A.test i).geometry.room sign p).collar_small u hstart).1.le
    · simp only [signedHeight_atHeight, atHeight_re, le_refl]
  obtain ⟨gapFar, D, hD, hcommonD, hgapBase, hcontrol⟩ :=
    exists_firstBand_zero_gap_threshold G Q hp base bias U hU hanalytic hbounded hgood
  obtain ⟨comparisonFar, comparison, hcomparison, hcomparisonBase, hcomparisons⟩ :=
    exists_firstBand_proxy_comparison_threshold G Q hp gapFar bias U hbounded
  obtain ⟨far, hfarBase, hcuts⟩ := exists_coupled_ready_cuts_window comparisonFar U
  have hfarGap (i : ι) (u : ℝ) (h : far.threshold.Ready (A.test i).path u) :=
    hcomparisonBase i u (hfarBase i u h)
  refine ⟨far, bias, error, comparison, hcomparison, ?_⟩
  intro i
  obtain ⟨cut, start, hUcut, hstart, hcut, hcutReady, -, hwindow⟩ := hcuts i
  have hready (u : ℝ) (hu : cut ≤ u) := hgapBase i u (hfarGap i u (hcutReady u hu))
  have hfloor (sign : Bool) (z : ℂ)
      (hz : z ∈ ((A.test i).geometry.room sign p).domain) (hcz : cut < z.re) :
      3 ≤ (firstBandLog (A.test i) p p z).re := by
    have h := (hprops i sign z hz (hready z.re hcz.le)).1
    linarith
  have hinner (sign : Bool) (z : ℂ)
      (hz : z ∈ ((A.test i).geometry.room sign p).domain) (hcz : cut < z.re)
      (hheight : 0 ≤ signedHeight sign z)
      (hg : signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re) :=
    ((hprops i sign z hz (hready z.re hcz.le)).2.2.2.2 hheight hg).1
  have hzero (sign : Bool) (u : ℝ) (hu : start ≤ u) :=
    hzeros i sign u (hstart.trans_le hu) (hready u (hcut.trans_le hu).le)
  have hderivative (sign : Bool) (u : ℝ) (hu : start ≤ u) :=
    (hcontrol i sign u (hstart.trans_le hu) (hfarGap i u
      (hcutReady u (hcut.trans_le hu).le))).1
  obtain ⟨side, hcontinuous, hsides, hclosure, hpositive⟩ :=
    exists_firstBand_continuous_side_graphs (E i) hp hU hUcut hstart hcut
      hanalytic hbounded hfloor hinner hzero (fun sign u hu t ht => by
        obtain ⟨d, hnegative, hd, _⟩ := hderivative sign u hu t ht
        exact ⟨d, hnegative, hd⟩)
  let geometry := (A.test i).geometry
  let clipped := rootClippedGeometry geometry
  have hDpos : 0 < D := by linarith
  have hgap (sign : Bool) (u : ℝ) (hu : start < u) :
      clipped.epsilon p / (D * ((A.test i).path.rate p u) ^ 2) ≤
        side sign u - (clipped.room sign p).good u := by
    obtain ⟨hv, hz, _, _⟩ := hsides sign u hu.le
    exact ((hcontrol i sign u (hstart.trans hu) (hfarGap i u
      (hcutReady u (hcut.trans hu).le))).2 _ ⟨hv.1.le, hv.2⟩ hz).le
  obtain ⟨constant, hconstantPos, hconstant, hwidth⟩ :=
    exists_inwardRoom_width_bounds (p := p) clipped start hstart.le side hcontinuous
      (fun sign u hu => (hsides sign u hu.le).1) D hDpos hgap
  let totalError : VanishingModulus :=
    { value := fun u => geometry.error.value u + 2 * error.value u
      nonnegative := fun u => add_nonneg (geometry.error.nonnegative u)
        (mul_nonneg (by norm_num) (error.nonnegative u))
      tends_zero := by simpa only [mul_zero, add_zero] using
        geometry.error.tends_zero.add (error.tends_zero.const_mul 2) }
  let baseN := rootClippedTailNarrowing geometry p start hstart.le
  let prepared := enlargeAngularControls baseN.geometry constant hconstant
    (max geometry.bufferPower (geometry.polylogPower + 1)) (le_max_left _ _)
    totalError (fun u => le_add_of_nonneg_right (mul_nonneg (by norm_num) (error.nonnegative u)))
  let barrier := firstBandBiasedBarrier (A.test i) p bias geometry.sideWeight geometry.sidePower
  let proxyError : VanishingModulus :=
    { value := fun u => 2 * error.value u
      nonnegative := fun u => mul_nonneg (by norm_num) (error.nonnegative u)
      tends_zero := by simpa only [mul_zero] using error.tends_zero.const_mul 2 }
  have hrooms (sign : Bool) (j : Fin m) {z : ℂ}
      (hz : z ∈ (prepared.room sign j).domain) :
      z ∈ (rootClippedRoom geometry sign j).domain ∩ {z : ℂ | start < z.re} := by
    refine ⟨⟨?_, hz.2⟩, hz.1⟩
    change (geometry.room sign j).start < z.re
    rw [geometry.common_start]
    exact hstart.trans hz.1
  have hraw (sign : Bool) (z : ℂ) (hz : z ∈ (rootClippedRoom geometry sign p).domain)
      (hlate : start < z.re) (_hd : z ∈ coupledDomain (rootClippedGeometry geometry) sign p) :
      ‖barrier z - (geometry.determination sign p).barrier p geometry.sideWeight
        geometry.sidePower z‖ ≤ proxyError.value z.re := by
    have hold := rootClippedRoom_domain_subset geometry sign p hz
    obtain ⟨hlog, _, hfunctions, _, _⟩ := hprops i sign z hold
      (hready z.re (hcut.trans hlate).le)
    exact norm_firstBandBiasedBarrier_sub_raw_le (E i) hp hold hlog
      (hbounded z (hUcut.trans (hcut.trans hlate).le)) (hfunctions p).2.2.2.1
      geometry.sidePower_lower geometry.sidePower_upper
  obtain ⟨hdefZero, hdefApprox, hdefPositive, hdefClosure⟩ :=
    inwardBarrierExtension_defining_data geometry p hp hstart.le side hcontinuous
      (fun sign u hu => (hsides sign u hu).1) barrier proxyError
      (fun sign u hu => (hsides sign u hu.le).2.1)
      (fun z hz => hpositive z hz.1.le hz.2) hraw
  let defining := inwardBarrierExtension geometry p start side barrier
  let narrow := inwardSideNarrowing (geometry := prepared) side hcontinuous
    (fun sign u hu => (hsides sign u hu.le).1) defining hdefZero
    (fun sign z hz => hdefApprox sign z (hrooms sign p hz).1 (hrooms sign p hz).2)
    (fun sign z hz hbelow => hdefPositive sign z (hrooms sign p hz).1 (hrooms sign p hz).2 hbelow)
    (fun sign u hu => (hwidth sign u hu).1) (fun sign u hu => (hwidth sign u hu).2)
  let N : AngularNarrowing geometry p :=
    { geometry := narrow.geometry
      domains := fun sign j z hz => baseN.domains sign j (narrow.domains sign j hz)
      logarithms := fun _ _ => rfl
      backgrounds := fun _ _ => rfl
      weight := le_rfl
      power := le_rfl
      inner_epsilon := fun _ _ => rfl
      inner_joins := fun _ _ _ _ _ _ => rfl
      inner_rooms := fun _ _ _ hj _ _ => ⟨ite_eq_right (ne_of_lt hj), ite_eq_right (ne_of_lt hj)⟩
      coupled_subset := fun sign z hz => baseN.coupled_subset sign (narrow.coupled_subset sign hz) }
  have hdomains (sign : Bool) (j : Fin m) : (N.geometry.room sign j).domain ⊆
      (rootClippedRoom geometry sign j).domain ∩ {z : ℂ | start < z.re} :=
    fun z hz => hrooms sign j (narrow.domains sign j hz)
  have hNside (sign : Bool) : (N.geometry.room sign p).side = side sign := by
    funext u
    change (if p = p then side sign u else _) = side sign u
    simp only [ite_true]
  have hNdefining (sign : Bool) : N.geometry.sideDefining sign p = defining sign := by
    change (if p = p then defining sign else _) = defining sign
    simp only [ite_true]
  have hdomain := firstBand_fullCoupledDomain_eq_inward_graph geometry hp hstart.le side
    (fun sign u hu => (hsides sign u hu.le).1) N rfl hNside (fun sign => hdomains sign p)
  have hNclosure : closure (fullCoupledDomain N.geometry p) ⊆
      fullCoupledDomain geometry p ∩ {z : ℂ | cut < z.re} := by
    rw [hdomain]
    exact hclosure
  refine ⟨N, ?_, ?_, ?_, rfl, rfl, fun z hz => (hNclosure hz).1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdomain]
    exact isOpen_inward_graph start side hcontinuous
  · intro z hz
    exact hcutReady z.re (hNclosure (subset_closure hz)).2.le
  · intro a ha hr u hu
    have hsu := (hwindow a ha hr).trans_le hu
    have hroom : (geometry.room true p).start < u := by
      rw [geometry.common_start]
      exact hstart.trans hsu
    have hpos := ((geometry.room true p).collar_small u hroom).1
    have hs := hpos.trans (hsides true u hsu.le).1.1
    refine ⟨true, firstBand_mem_coupledDomain_of_nonneg_below_side N.geometry hp hsu ?_ ?_⟩
    · simp only [signedHeight, Complex.ofReal_im, mul_zero, le_refl]
    · rw [hNside true]
      simpa only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] using hs
  · intro z hz l
    obtain ⟨⟨sign, hcoupled⟩, hlate⟩ := hNclosure hz
    have hold := ((firstBand_coupledDomain_eq geometry sign hp).subset hcoupled).1
    exact (hprops i sign z hold (hready z.re hlate.le)).2.2.1 l
  · intro sign z hz
    rw [hNdefining sign]
    apply hdefClosure sign
    apply closure_mono _ hz
    intro w hw
    have hfull : w ∈ fullCoupledDomain N.geometry p := ⟨sign, hw⟩
    rwa [hdomain] at hfull
  · intro z hz
    rw [hdomain] at hz
    exact hpositive z hz.1.le hz.2
  · intro z hz hzero
    have hcl := frontier_subset_closure hz
    rw [hdomain] at hcl
    exact inward_graph_closure_zero_mem_firstBand_fringe geometry hp hstart side hcontinuous
      (fun sign u hu => (hsides sign u hu).1) barrier hpositive hcl hzero
  · intro z hz
    obtain ⟨⟨sign, hcoupled⟩, hlate⟩ := hNclosure hz
    have hold := ((firstBand_coupledDomain_eq geometry sign hp).subset hcoupled).1
    exact (hcomparisons i sign z hold (hfarBase i z.re (hcutReady z.re hlate.le))).2.2

end Hilbert16.PackageProofs.HolomorphicProxies
