import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CouplingMembers
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.NativeTerminalRecordGeometry
import Hilbert16.PackageProofs.TerminalIsolation.FamilyCut
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.Retest.FormalArray
/-!
# Common terminal isolation records on the actual histories

Canonical member restrictions preserve the common packet and normalized
sources. All finite thresholds are paid at one offset from the original
starts, giving the final records common constants and a common left formula.
Source: 03-separation.tex:1065–1166,1226–1238,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R R' : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- The full terminal records keep one common constant and precision, one
start offset and one absolute floor, together with exact source identities. -/
theorem probe_native_terminal_records
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    (G' : CoupledFamily S'.family S'.evaluation p ell) (Q' : CoupledQuantitativeControl G')
    (exact : S'.Exact) (startFloor : S'.StartFloor)
    (shift : ℝ) (hshift : 0 ≤ shift) (successor : S.Successor shift S')
    (extension : LaterRequestExtension R R') (joins : ∀ j ∈ R'.retainedJoins, j < p)
    (a : ℝ) (last : p.val + 1 = m) (earlier : ∀ q, EarlierTerminalZero (P.selected q) a)
    (lf : Fin k) (hlf : F.freeNode lf = p)
    (room : ∀ sign, R'.ordinary.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain)
    (zero : ∀ t ∈ earlierChildSet C p ell a, ∀ sign z, z ∈ R'.ordinary.larger →
      (C.coefficient sign (Function.update ell p t)).value z = 0)
    (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1)
    (K₀ c₀ : ℝ) (hK₀ : 0 < K₀) (hc₀ : 0 < c₀)
    (evaluation : ∀ q sign, FormulaEvaluation (S'.evaluation q) (childIsolationFormula C sign p ell a)
      ((S'.family.test q).admittedRegion G'.bounds.threshold sign p .collar))
    (isolation : ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign p).collar →
      (S'.family.test q).InWindow H z.re → ∀ word ∈ R'.derivatives,
      ‖(evaluation q sign).jet word z‖ ≤ K₀ * Real.exp (-c₀ * (S'.family.test q).path.joinCost p z.re))
    (far : CoupledFarThreshold G') (sourceOffset : ℝ)
    (farReady : ∀ q u, (S'.family.test q).geometry.commonStart + sourceOffset ≤ u →
      far.threshold.Ready (S'.family.test q).path u)
    (source : ∀ q sign j, PacketSource (S'.evaluation q) sign ((G'.packet q sign).sourceBand j) far.threshold)
    (source_value : ∀ q sign j z, (source q sign j).value z =
      ((G'.packet q sign).source j).value z * terminalNormalizer (S'.family.test q).path lf a z)
    (source_mechanism : ∀ q sign j, (source q sign j).mechanism = ((G'.packet q sign).source j).mechanism)
    (source_cost : ∀ q sign j, (source q sign j).cost = ((G'.packet q sign).source j).cost)
    (source_bounds : ∀ q sign j, G'.sourcePrecision / 2 ≤ (source q sign j).precision ∧
      (source q sign j).prefactor ≤ G'.commonBound)
    (defect : ∀ q sign z, z ∈ coupledDomain (S'.family.test q).geometry sign p →
      (S'.family.test q).workingAnchor - R'.backstep ≤ z.re →
      far.threshold.Ready (S'.family.test q).path z.re →
      fderiv ℝ (fun w => (G'.packet q sign).value w * terminalNormalizer (S'.family.test q).path lf a w)
        z Complex.I - Complex.I *
          fderiv ℝ (fun w => (G'.packet q sign).value w * terminalNormalizer (S'.family.test q).path lf a w) z 1 =
            ∑ j, (source q sign j).value z)
    (B domainOffset domainFloor : ℝ) (hdomainOffset : 0 ≤ domainOffset)
    (bounded : ∀ q sign z,
      z ∈ terminalCoupledDomain (terminalNarrowing (S'.family.test q).geometry p last).geometry sign p →
      max ((S'.family.test q).geometry.commonStart + domainOffset) domainFloor < z.re →
      ‖(G'.packet q sign).value z * terminalNormalizer (S'.family.test q).path lf a z‖ ≤ B) :
    ∃ (P' : SelectedCoupledFamily D.pathSupply G')
      (I : ∀ q, TerminalIsolation (P.selected q) a last (earlier q)) (K c offset floor : ℝ),
      0 < K ∧ 0 < c ∧ 0 ≤ offset ∧ ∀ q,
      (I q).next = P'.selected q ∧ (I q).constant = K ∧ (I q).precision = c ∧
      (I q).left = max ((S'.family.test q).geometry.commonStart + offset) floor ∧
      (P'.selected q).history = S'.history q ∧ HEq (P'.selected q).coupled (probeCoupledMember G' q) ∧
      HEq (I q).source (source q) ∧ (I q).lastFree = lf ∧ (I q).far.threshold = far.threshold := by
  obtain ⟨P', I, K, c, offset, floor, hK, hc, hoffset, data⟩ :=
    probe_native_terminal_records_with_geometry S S' P G' Q' exact startFloor shift hshift
      successor extension joins a last earlier lf hlf room zero H hH K₀ c₀ hK₀ hc₀
      evaluation isolation far sourceOffset farReady source source_value source_mechanism
      source_cost source_bounds defect B domainOffset domainFloor hdomainOffset bounded
  exact ⟨P', I, K, c, offset, floor, hK, hc, hoffset, fun q => (data q).1⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
