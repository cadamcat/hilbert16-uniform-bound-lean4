import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FamilyForwardReady
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FamilyUniformControls
import Hilbert16.PackageProofs.TerminalIsolation.Control
import Hilbert16.RootTargets.RootControl
/-!
# Full quantitative control at arbitrary coupled depth

The actual finite gluing and its supported sources supply the native
inner-proxy construction. Numerical family controls and the far threshold
are retained on that same family.
Source: 03-separation.tex:270–294,321–433,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- Complete control on the supplied finite coupling, including its
internally constructed inner proxies, without a depth-one restriction. -/
theorem leaf_general_family_control
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (floor : S.StartFloor) {p : Fin m} {ell : Space m}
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
    ∃ Q : CoupledQuantitativeControl G, Q.far = far ∧ Q.cutoffLoss = loss := by
  let Q := Hilbert16.PackageProofs.TerminalIsolation.controlOfData G far
    hraw hretained hnorm U.zeroth U.first U.polylogPower U.bufferPower
    U.polylog_bound U.buffer_bound U.sideWeight U.side_weight_bound U.leading_buffer
    U.epsilon U.epsilon_positive U.epsilon_fixed U.second_order (fun _ => htaylor)
    U.widthPower (by
      intro i sign j u hu hr
      rw [hfar] at hr
      exact U.room_widths i sign j u hu hr)
    U.marginConstant U.marginConstant_positive (by
      intro i sign j u hu hr
      rw [hfar] at hr
      exact U.side_margin i sign j u hu hr)
    (fun _ => hupper) (fun _ => hwindow) hopen hvalue (fun i l _ => hrate i l)
    (fun _ i l _ => hcentral i l) howned loss hsmooth hloss
    (S.family.logarithm_comparisons ⟨m - 1, by have h := p.isLt; omega⟩)
    S.family.gap_comparisons (fun _ => CoupledQuantitativeControl.forward_ready_of_clock_split S.family S.forward S.clock_split)
  exact ⟨Q, rfl, rfl⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
