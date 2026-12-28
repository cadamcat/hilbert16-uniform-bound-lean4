import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FamilyForwardReady
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedDefectEnvelope
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedSourceIdentity
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedSources
import Hilbert16.PackageProofs.TerminalIsolation.SourceDomainRestriction
import Hilbert16.Separation.RateDefects
/-!
# Common sources for the normalized terminal family

Restriction preserves the actual coupled values, pieces and source costs.
One threshold supplies the global source products, their spare precision
and the integrable defect envelope for every member and both sides.
Source: 03-separation.tex:1065–1147,1226–1238,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Restrict only the source extensions on the prescribed selected histories. -/
def probeSelectedFamilySourceRestriction {V : PacketPathSupply C D} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ q, PacketEvaluation C (A.test q)}
    {G : CoupledFamily A E p ell} (P : SelectedCoupledFamily V G) :
    SelectedCoupledFamily V (coupledFamilySourceRestriction G) where
  selected := fun q => selectedPrefixSourceRestriction (P.selected q)
  request := P.request
  tests := P.tests
  values := P.values
  lifts := P.lifts

/-- The exact family supplies all normalized sources at one common offset
from its original starts, without a finite member-index assumption. -/
theorem probe_terminal_normalized_sources
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (floor : S.StartFloor) (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (last : p.val + 1 = m)
    {lf : Fin k} (hlf : F.freeNode lf = p) (a : ℝ) :
    let G₀ := coupledFamilySourceRestriction G
    ∃ far : CoupledFarThreshold G₀, ∃ M offset : ℝ,
      0 < M ∧ 0 ≤ offset ∧
      (∀ q u, (S.family.test q).geometry.commonStart + offset ≤ u →
        far.threshold.Ready (S.family.test q).path u) ∧
      (∀ q u, far.threshold.Ready (S.family.test q).path u →
        Q.far.threshold.Ready (S.family.test q).path u) ∧
      ∃ source : ∀ q sign (j : Fin (G₀.packet q sign).sourceCount),
          PacketSource (S.evaluation q) sign ((G₀.packet q sign).sourceBand j) far.threshold,
        (∀ q sign j z, (source q sign j).value z =
          ((G₀.packet q sign).source j).value z * terminalNormalizer (S.family.test q).path lf a z) ∧
        (∀ q sign j,
          (source q sign j).mechanism = ((G.packet q sign).source j).mechanism ∧
          (source q sign j).cost = ((G.packet q sign).source j).cost ∧
          (source q sign j).costLower = ((G.packet q sign).source j).costLower ∧
          (source q sign j).prefactor = ((G.packet q sign).source j).prefactor ∧
          (source q sign j).precision = ((G.packet q sign).source j).precision / 2) ∧
        (∀ q sign j,
          G.sourcePrecision / 2 ≤ (source q sign j).precision ∧
          G.sourcePrecision ≤ (source q sign j).costLower ∧
          (source q sign j).prefactor ≤ G.commonBound) ∧
        (∀ q sign z, z ∈ coupledDomain (S.family.test q).geometry sign p →
          (S.family.test q).workingAnchor - R.backstep ≤ z.re →
          far.threshold.Ready (S.family.test q).path z.re →
          fderiv ℝ (fun w => (G.packet q sign).value w *
            terminalNormalizer (S.family.test q).path lf a w) z Complex.I -
            Complex.I * fderiv ℝ (fun w => (G.packet q sign).value w *
              terminalNormalizer (S.family.test q).path lf a w) z 1 =
              ∑ j, (source q sign j).value z) ∧
        (∀ q z, z ∈ fullCoupledDomain (S.family.test q).geometry p →
          (S.family.test q).workingAnchor - R.backstep ≤ z.re →
          far.threshold.Ready (S.family.test q).path z.re →
          ‖Hilbert16.Separation.pathDefect (terminalNormalizedFullValue G₀ q lf a) z‖ ≤
            M * Real.exp (-z.re)) := by
  classical
  let G₀ := coupledFamilySourceRestriction G
  let Q₀ := coupledControlSourceRestriction Q
  obtain ⟨far, M, hM, hfar, hnorm, henv⟩ :=
    exists_terminal_normalized_defect_envelope G₀ Q₀ last hlf a
  obtain ⟨offset, hoffset, hready⟩ :=
    probe_selected_forward_ready S floor far.threshold far.expressions
  obtain ⟨hproduct, hdata, hbounds, hdefect⟩ :=
    normalizedPacketSource_properties G₀ far lf a hnorm (restricted_coupled_source_zero G)
  exact ⟨far, M, offset, hM, hoffset, hready, hfar,
    normalizedPacketSource G₀ far lf a hnorm, hproduct, hdata, hbounds, hdefect, henv⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
