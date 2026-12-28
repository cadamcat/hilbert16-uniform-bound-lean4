import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CouplingMembers
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactTerminalDomain
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FamilyForwardReady
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalDomainEnvelope
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalNormalizedBound
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalNormalizedCorrection
import Hilbert16.PackageProofs.TerminalIsolation.GoodCorrection
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.DefectCorrection
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.Separation.RateDefects
/-!
# Whole terminal bounds from the existing envelope and collars

A common clock threshold pays the prescribed collar onset. The existing
defect envelope then supplies common Cauchy corrections; safe left columns
and one backstep bound the same function on every full terminal domain.
Source: 03-separation.tex:337–377,450–481,1065–1147,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open Hilbert16.Separation (pathDefect)
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Bound the same global function and each prescribed selected member;
all constants and left-edge parameters precede the member index. -/
theorem leaf_terminal_domain_from_envelope
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (startFloor : S.StartFloor) (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (raw : CoupledGrowth G)
    (P : SelectedCoupledFamily D.pathSupply G)
    (histories : ∀ q, (P.selected q).history = S.history q)
    (coupling : ∀ q, HEq (P.selected q).coupled (coupledMember G q))
    (last : p.val + 1 = m) (lf : Fin k) (hlf : F.freeNode lf = p) (a : ℝ)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (anchorOffset : ℝ) (anchor : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + anchorOffset)
    (collars : ∃ collarOffset C₀ : ℝ, 0 < C₀ ∧ ∀ q sign z,
      z ∈ ((P.selected q).test.geometry.room sign p).collar →
      (S.family.test q).workingAnchor + collarOffset ≤ z.re →
      ‖((P.selected q).coupled.packet () sign).value z *
        terminalNormalizer (P.selected q).test.path lf a z‖ ≤ C₀)
    (Henv : RateThreshold m)
    (gate : ∀ e ∈ Henv.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1)
    (amplitude : ℝ) (hAmplitude : 0 < amplitude)
    (envelope : ∀ q z, z ∈ fullCoupledDomain (S.family.test q).geometry p →
      (S.family.test q).InWindow Henv z.re →
      ‖pathDefect (terminalNormalizedFullValue G q lf a) z‖ ≤ amplitude * Real.exp (-z.re)) :
    ∃ bound offset floor : ℝ, 0 < bound ∧ 0 ≤ offset ∧
      (∀ q, let left := max ((S.family.test q).geometry.commonStart + offset) floor
        (S.family.test q).geometry.commonStart < left ∧
        (∀ z ∈ terminalGoodDomain (S.family.test q).geometry p, left < z.re →
          ‖terminalNormalizedFullValue G q lf a z‖ ≤ bound) ∧
        ∀ sign z,
          z ∈ coupledDomain (terminalNarrowing (S.family.test q).geometry p last).geometry sign p ∩
            {w | signedHeight sign w <
              ((terminalNarrowing (S.family.test q).geometry p last).geometry.room sign p).good w.re +
              ((terminalNarrowing (S.family.test q).geometry p last).geometry.room sign p).collarWidth w.re} →
          left < z.re →
          ‖(G.packet q sign).value z * terminalNormalizer (S.family.test q).path lf a z‖ ≤ bound) ∧
      ∀ q, let left := max ((P.selected q).test.geometry.commonStart + offset) floor
        (P.selected q).test.geometry.commonStart < left ∧
        (∀ z ∈ terminalGoodDomain (P.selected q).test.geometry p, left < z.re →
          ‖terminalNormalizedFullValue (P.selected q).coupled () lf a z‖ ≤ bound) ∧
        ∀ sign z,
          z ∈ coupledDomain (terminalNarrowing (P.selected q).test.geometry p last).geometry sign p ∩
            {w | signedHeight sign w <
              ((terminalNarrowing (P.selected q).test.geometry p last).geometry.room sign p).good w.re +
              ((terminalNarrowing (P.selected q).test.geometry p last).geometry.room sign p).collarWidth w.re} →
          left < z.re →
          ‖((P.selected q).coupled.packet () sign).value z * terminalNormalizer (P.selected q).test.path lf a z‖ ≤ bound := by
  classical
  obtain ⟨collarOffset, C₀, hC₀, memberCollar⟩ := collars
  have globalCollar := fun q => leaf_exact_terminal_collar S exact G q (P.selected q)
    (histories q) (coupling q) lf a collarOffset C₀ (memberCollar q)
  let H : RateThreshold m := ⟨[(RateExpression.sinceAnchor, anchorOffset + collarOffset)]⟩
  have hH : ∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    have heq : e = (RateExpression.sinceAnchor, anchorOffset + collarOffset) :=
      List.mem_singleton.mp he
    subst e
    obtain ⟨t, ht, heq⟩ := clock
    exact ⟨t, ht, heq.symm⟩
  have collar : ∀ q sign z, z ∈ ((S.family.test q).geometry.room sign p).collar →
      (S.family.test q).InWindow H z.re →
      ‖(G.packet q sign).value z * terminalNormalizer (S.family.test q).path lf a z‖ ≤ C₀ := by
    intro q sign z hz hr
    have hc := hr.2 (RateExpression.sinceAnchor, anchorOffset + collarOffset)
      (List.mem_singleton_self _)
    change anchorOffset + collarOffset ≤ z.re - (S.family.test q).path.anchor at hc
    exact globalCollar q sign z hz (by linarith [anchor q])
  obtain ⟨s₁, hs₁, ready⟩ := leaf_selected_forward_ready S startFloor Henv gate
  obtain ⟨s₂, _, packet⟩ := leaf_selected_forward_ready S startFloor
    G.bounds.threshold G.bounds.threshold_expressions
  let sourceOffset := max s₁ s₂
  have hSourceOffset : 0 ≤ sourceOffset := hs₁.trans (le_max_left _ _)
  obtain ⟨correctionConstant, correctionFloor, hCorrectionConstant, correction⟩ :=
    leaf_terminal_normalized_correction G Q lf a Henv amplitude sourceOffset hAmplitude
      hSourceOffset
      (fun q u hu => ready q u ((add_le_add le_rfl (le_max_left _ _)).trans hu))
      (fun q u hu => packet q u ((add_le_add le_rfl (le_max_right _ _)).trans hu))
      (fun q z hz hw hr => envelope q z hz ⟨hw, hr⟩)
  obtain ⟨bound, offset, floor, hBound, hOffset, bounds⟩ :=
    leaf_terminal_normalized_bound S startFloor G Q raw last lf hlf a H hH C₀ sourceOffset
      correctionFloor hC₀ hSourceOffset collar (by
        intro q cut hc hf hw
        obtain ⟨_, _, holomorphic, _, small, _⟩ := correction q cut hc hf hw
        exact ⟨holomorphic, small⟩)
  exact ⟨bound, offset, floor, hBound, hOffset, bounds, fun q =>
    leaf_exact_terminal_domain_bound S exact G q (P.selected q) (histories q) (coupling q)
      lf a last bound offset floor (bounds q)⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
