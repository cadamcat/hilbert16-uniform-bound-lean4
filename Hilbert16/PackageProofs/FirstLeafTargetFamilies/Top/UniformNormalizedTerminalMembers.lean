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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactNormalizedMember
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.GlobalNormalizedTerminalSources
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.SourceDomainRestriction
import Hilbert16.PackageProofs.TerminalIsolation.TerminalCoordinate
/-!
# Normalized sources on exact selected histories

The supported source list is restricted before terminal normalization.
Its actual products, costs and common threshold are then transported to
one-member couplings on the prescribed histories.
Source: 03-separation.tex:174–205,1118–1147,1226–1238,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- One family threshold and half of the original precision give actual
supported normalized sources on every prescribed exact history. The source
restriction retains the original coupled values and all numerical controls. -/
theorem leaf_uniform_normalized_terminal_members
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (joins : ∀ j ∈ R.retainedJoins, j < p)
    (last : p.val + 1 = m) (lf : Fin k) (hlf : F.freeNode lf = p) (a : ℝ) :
    let next := coupledFamilySourceRestriction G
    ∃ (P : SelectedCoupledFamily D.pathSupply next) (far : CoupledFarThreshold next),
      (∀ q u, far.threshold.Ready (S.family.test q).path u →
        Q.far.threshold.Ready (S.family.test q).path u) ∧
      ∀ q, (P.selected q).history = S.history q ∧
      HEq (P.selected q).coupled (coupledMember next q) ∧ HEq (P.selected q).control (controlMember (coupledControlSourceRestriction Q) q) ∧
      (P.selected q).coupled.commonBound = next.commonBound ∧ (P.selected q).coupled.sourcePrecision = next.sourcePrecision ∧
      (P.selected q).coupled.sourceCount = next.sourceCount ∧
      ∃ Fr : CoupledFarThreshold (P.selected q).coupled, Fr.threshold = far.threshold ∧
        ∃ src : ∀ sign (j : Fin ((P.selected q).coupled.packet () sign).sourceCount),
          PacketSource ((P.selected q).evaluation ()) sign (((P.selected q).coupled.packet () sign).sourceBand j) Fr.threshold,
          (∀ sign j z, (src sign j).value z =
            (((P.selected q).coupled.packet () sign).source j).value z * terminalNormalizer (P.selected q).test.path lf a z) ∧
          (∀ sign j, (src sign j).mechanism = (((P.selected q).coupled.packet () sign).source j).mechanism ∧
            (src sign j).cost = (((P.selected q).coupled.packet () sign).source j).cost ∧
            (src sign j).costLower = (((P.selected q).coupled.packet () sign).source j).costLower ∧
            (src sign j).prefactor = (((P.selected q).coupled.packet () sign).source j).prefactor ∧
            (src sign j).precision = (((P.selected q).coupled.packet () sign).source j).precision / 2) ∧
          (∀ sign j, next.sourcePrecision / 2 ≤ (src sign j).precision ∧
            next.sourcePrecision ≤ (src sign j).costLower ∧ (src sign j).prefactor ≤ next.commonBound) ∧
          ∀ sign z, z ∈ coupledDomain (P.selected q).test.geometry sign p →
            (P.selected q).test.workingAnchor - (P.selected q).request.backstep ≤ z.re →
            Fr.threshold.Ready (P.selected q).test.path z.re →
            fderiv ℝ (fun w => ((P.selected q).coupled.packet () sign).value w *
              terminalNormalizer (P.selected q).test.path lf a w) z Complex.I -
              Complex.I * fderiv ℝ (fun w => ((P.selected q).coupled.packet () sign).value w *
                terminalNormalizer (P.selected q).test.path lf a w) z 1 = ∑ j, (src sign j).value z := by
  classical
  let next := coupledFamilySourceRestriction G
  let control := coupledControlSourceRestriction Q
  obtain ⟨far, stronger, source, values, data, bounds, defect⟩ :=
    leaf_globally_normalized_packet_sources G Q last hlf a
  choose M histories requests tests valuesM lifts coupling controlM bound precision count sources using
    fun q => leaf_exact_normalized_member S exact next control joins lf a far source
      values data bounds defect q
  refine ⟨{ selected := M, request := requests, tests := tests, values := valuesM, lifts := lifts },
    far, stronger, ?_⟩
  intro q
  exact ⟨histories q, coupling q, controlM q, bound q, precision q, count q, sources q⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
