import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CentralLogGlue
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FamilyForwardReady
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FamilyUniformControls
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstInnerProxies
import Hilbert16.RootTargets.RootControl
/-!
# Complete control of the original first-child family

The numerical and request data retain the original family and far
threshold. Its central logarithms construct the inner proxies, completing
the quantitative control without an inner-proxy hypothesis.
Source: 03-separation.tex:270–294,321–433,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- Complete quantitative control, with the same actual far threshold and
cutoff loss, from the first-child data and its internally constructed proxies. -/
theorem leaf_first_family_control
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (floor : S.StartFloor) {p : Fin m} (hp : p.val = 1) {ell : Space m}
    (G : CoupledFamily S.family S.evaluation p ell)
    (far : CoupledFarThreshold G) (hfar : far.threshold = G.bounds.threshold)
    (U : Hilbert16.RootTargets.FirstBandUniformData S.family S.evaluation G.bounds)
    (hraw : ∀ sign j, j ≤ p → (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (hretained : ∀ j, j < p → j ∈ R.retainedJoins)
    (hnorm : ∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R.normalizations ∧ r.band = j) ∧
      ∀ l, (rs.map (fun r => r.exponent l)).sum = if j ≤ l ∧ l < p then ell l else 0)
    (htaylor : 2 ≤ R.taylorOrder) (hwindow : 2 ≤ R.collarWindowConstant)
    (hupper : ∀ i sign j u, ((S.family.test i).geometry.room sign j).start < u →
      ((S.family.test i).geometry.room sign j).collarWidth u ≤
        U.epsilon j / (4 * (S.family.test i).path.rate j u ^ 2))
    (hopen : ∀ i sign, IsOpen (coupledDomain (S.family.test i).geometry sign p))
    (hvalue : ∀ i, EqOn (G.packet i true).value (G.packet i false).value
      (coupledDomain (S.family.test i).geometry true p ∩ coupledDomain (S.family.test i).geometry false p))
    (hrate : ∀ i l, EqOn ((G.packet i true).rate l) ((G.packet i false).rate l)
      (coupledDomain (S.family.test i).geometry true p ∩ coupledDomain (S.family.test i).geometry false p))
    (hcentral : ∀ i l, EqOn (((S.family.test i).geometry.determination true C.firstBand).logarithm l)
      (((S.family.test i).geometry.determination false C.firstBand).logarithm l)
      (((S.family.test i).geometry.room true C.firstBand).domain ∩
        ((S.family.test i).geometry.room false C.firstBand).domain))
    (howned : ∀ i sign r z, (G.packet i sign).sourceBand r < p →
      z ∈ coupledDomain (S.family.test i).geometry sign p →
      ((G.packet i sign).source r).value z ≠ 0 → signedHeight sign z <
        ((S.family.test i).geometry.room sign ((G.packet i sign).sourceBand r)).good z.re +
          ((S.family.test i).geometry.room sign ((G.packet i sign).sourceBand r)).collarWidth z.re)
    (loss : VanishingModulus)
    (hsmooth : ∀ i sign j (hj : j < p) z,
      z ∈ ((S.family.test i).geometry.room sign j).collar →
      ContDiffAt ℝ 1 ((G.packet i sign).joinRule j hj).value z)
    (hloss : ∀ i sign j (hj : j < p) z,
      z ∈ ((S.family.test i).geometry.room sign j).collar →
      far.threshold.Ready (S.family.test i).path z.re →
      ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ ((G.packet i sign).joinRule j hj).value z direction) ≤
        loss.value z.re * (S.family.test i).path.joinCost j z.re) :
    ∃ Q : CoupledQuantitativeControl G,
      Q.far = far ∧ Q.cutoffLoss = loss ∧
      (Q.inner_proxies (by omega)).offset = 0 ∧
      (Q.inner_proxies (by omega)).error.value = (fun u => Real.exp (-u)) := by
  obtain ⟨I, hoffset, herror, _, _⟩ := leaf_first_inner_proxies G hp far
  let Q : CoupledQuantitativeControl G := {
    far := far
    raw_labels := hraw
    retained_joins := hretained
    normalizations := hnorm
    zeroth := U.zeroth
    first := U.first
    polylogPower := U.polylogPower
    bufferPower := U.bufferPower
    polylog_bound := U.polylog_bound
    buffer_bound := U.buffer_bound
    sideWeight := U.sideWeight
    side_weight_bound := U.side_weight_bound
    leading_buffer := U.leading_buffer
    epsilon := U.epsilon
    epsilon_positive := U.epsilon_positive
    epsilon_fixed := U.epsilon_fixed
    second_order := U.second_order
    taylor_order := fun _ => htaylor
    widthPower := U.widthPower
    room_widths := by
      intro i sign j u hu hready
      rw [hfar] at hready
      exact U.room_widths i sign j u hu hready
    marginConstant := U.marginConstant
    marginConstant_positive := U.marginConstant_positive
    side_margin := by
      intro i sign j u hu hready
      rw [hfar] at hready
      exact U.side_margin i sign j u hu hready
    collar_upper := fun _ => hupper
    collar_window := fun _ => hwindow
    domains_open := hopen
    value_overlap := hvalue
    rate_overlap := fun i l _ => hrate i l
    central_overlap := fun _ i l _ => hcentral i l
    source_owned := howned
    cutoffLoss := loss
    join_cutoff_smooth := hsmooth
    join_cutoff_loss := hloss
    clock_comparison := S.family.logarithm_comparisons ⟨m - 1, by have h := p.isLt; omega⟩
    gap_comparisons := S.family.gap_comparisons
    forward_ready := fun _ => CoupledQuantitativeControl.forward_ready_of_clock_split S.family S.forward S.clock_split
    inner_proxies := fun _ => I }
  exact ⟨Q, rfl, rfl, hoffset, herror⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
