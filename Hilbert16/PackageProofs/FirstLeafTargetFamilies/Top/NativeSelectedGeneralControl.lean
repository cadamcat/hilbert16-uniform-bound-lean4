import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstRequestControls
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.GeneralFamilyFromJoins
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeSelectedFirstControl
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.WorkingBounds
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootRequest
/-!
# The selected first coordinate through the general coupling constructor

The original parent constructs its whole earlier collection and actual
selected successor. The joins of that actual coupling supply every input
to the arbitrary-depth constructor on the same selected history family.
Source: 03-separation.tex:270–294,1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The original controlled parent supplies every input of the general
coupling constructor on its actual selected successor, retaining its metadata. -/
theorem leaf_native_selected_general_control {R : PacketRequest m n k b}
    (ν : Hilbert16.Retest.FlagExponent m) (first : FirstPairedExponent C ν) (hp : C.firstBand.val + 1 < m)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    {G : CoupledFamily S.family S.evaluation C.firstBand (exponentCoordinates m ν)}
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (exact₀ : S.Exact) (history₀ : ∀ q, (P.selected q).history = S.history q)
    (control₀ : ∀ q, (P.selected q).control.far.threshold = Q.far.threshold)
    (joins : ∀ j ∈ R.retainedJoins, j < C.firstBand)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (clock : ∃ e ∈ S.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (hwindow : 2 ≤ R.collarWindowConstant) :
    ∃ (ε : ℝ) (hε : 0 < ε) (R' : PacketRequest m n k b) (shift : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
      (G : CoupledFamily S'.family S'.evaluation ⟨C.firstBand.val + 1, hp⟩
        (Function.update (exponentCoordinates m ν) C.firstBand (exponentCoordinates m ν C.firstBand)))
      (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G),
      0 ≤ shift ∧ (leafChildRequest C (exponentCoordinates m ν) R C.firstBand (exponentCoordinates m ν C.firstBand) ε hε).Refines R' ∧
      LaterRequestExtension R R' ∧ R'.retainedJoins = insert C.firstBand R.retainedJoins ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R C.firstBand (exponentCoordinates m ν C.firstBand) ε hε)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (offset + shift)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R' ∧
      G.bounds.constant = S'.bounds.constant ∧ Q.far.threshold = G.bounds.threshold ∧
      (∀ q, (P.selected q).history = S'.history q ∧
        (P.selected q).control.far.threshold = Q.far.threshold ∧
        (P.selected q).coupled.bounds.threshold = G.bounds.threshold) ∧
      Q.cutoffLoss.value = (fun u => Real.exp (-u)) := by
  classical
  obtain ⟨ε, hε, R', shift, S', G', Q', P', hshift, href, hext, hjoins, hexact,
      hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems,
      hconstant, hfar, hP, hloss, hsource⟩ :=
    leaf_native_selected_first_control ν first hp S certified Q P exact₀ history₀ control₀
      joins items clock offset anchor hwindow
  let p : Fin m := ⟨C.firstBand.val + 1, hp⟩
  let ell := Function.update (exponentCoordinates m ν) C.firstBand (exponentCoordinates m ν C.firstBand)
  have hpos : 0 < p.val := Nat.succ_pos _
  have joins' : ∀ j ∈ R'.retainedJoins, j < p := by
    intro j hj
    rw [hjoins] at hj
    have hlt : C.firstBand < p := by change C.firstBand.val < C.firstBand.val + 1; omega
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hlt
    · exact (joins j hj).trans hlt
  obtain ⟨_, _, _, _, _, hside, _, _⟩ := leaf_first_request_controls C ν R R' hp
    (exponentCoordinates m ν C.firstBand) ε hε href hext Q.raw_labels Q.zeroth Q.first hwindow
  obtain ⟨B, _, paid⟩ := leaf_bounds_above_working_anchor S'.bounds Q'.far.threshold
    Q'.far.expressions (offset + shift) hoffset hclock
  have alljoins (q : ℕ) (sign : Bool) (j : Fin m) (hj : j < p) (z : ℂ)
      (hz : z ∈ ((S'.family.test q).geometry.room sign j).collar)
      (hr : B.threshold.Ready (S'.family.test q).path z.re) :
      ‖((G'.packet q sign).piece j hj.le).jet [] z -
        ((G'.packet q sign).piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
          (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
        G'.commonBound * Real.exp (-G'.sourcePrecision * (S'.family.test q).path.joinCost j z.re) := by
    have cost : 0 < (S'.family.test q).path.joinCost j z.re :=
      div_pos (Real.exp_pos _) ((S'.family.test q).geometry.rates_positive sign j z.re hz.1.1)
    have hw := (paid q z.re hr).2
    have bound := (G'.packet q sign).join_error j hj z hz
      ⟨(sub_le_self _ R'.backstep_nonnegative).trans hw.2, Q'.far.packet_ready q z.re hw.1⟩
    apply bound.trans
    apply mul_le_mul (G'.join_constant q sign) _ (Real.exp_pos _).le G'.commonBound_positive.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (G'.join_precision q sign)) cost.le
  obtain ⟨Gnew, Qnew, Pnew, hconstantNew, hfarNew, hPnew, hlossNew, _⟩ :=
    leaf_general_family_from_joins S' hexact hfloor p ell
      (fun q sign => (G'.packet q sign).piece) Q'.raw_labels Q'.retained_joins joins' Q'.normalizations
      Q'.zeroth Q'.first hside (Q'.taylor_order hpos) (Q'.collar_window hpos)
      hphase hclock (offset + shift) hoffset
      (fun q => (G'.packet q true).normalization_dominance)
      G'.commonBound G'.sourcePrecision G'.commonBound_positive G'.sourcePrecision_positive
      B.threshold B.threshold_expressions alljoins
  exact ⟨ε, hε, R', shift, S', Gnew, Qnew, Pnew, hshift, href, hext, hjoins,
    hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems,
    hconstantNew, hfarNew, hPnew, hlossNew⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
