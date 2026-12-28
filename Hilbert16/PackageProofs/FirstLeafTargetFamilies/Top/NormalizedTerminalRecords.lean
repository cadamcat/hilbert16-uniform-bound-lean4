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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactPrefixFar
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FamilyForwardReady
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NormalizedTerminalDomain
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalRecordsOnMembers
import Hilbert16.PackageProofs.TerminalIsolation.FamilyCut
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.Retest.FormalArray
/-!
# Completing the prescribed normalized terminal family

The existing normalized sources, collar estimates and full-domain bound
supply the complete records on the same successors of the original parents.
Source: 03-separation.tex:1065–1166,1226–1238,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R R' : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Assemble full records on the already selected normalized members. -/
theorem leaf_normalized_terminal_records
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    (startFloor : S'.StartFloor)
    {G : CoupledFamily S.family S.evaluation p ell} (P : SelectedCoupledFamily D.pathSupply G)
    {G' : CoupledFamily S'.family S'.evaluation p ell} (N : SelectedCoupledFamily D.pathSupply G')
    (shift : ℝ) (hshift : 0 ≤ shift) (successor : S.Successor shift S')
    (extension : LaterRequestExtension R R')
    (a : ℝ) (last : p.val + 1 = m) (earlier : ∀ q, EarlierTerminalZero (P.selected q) a)
    (lf : Fin k) (hlf : F.freeNode lf = p)
    (room : ∀ sign, R'.ordinary.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain)
    (zero : ∀ t ∈ earlierChildSet C p ell a, ∀ sign z, z ∈ R'.ordinary.larger →
      (C.coefficient sign (Function.update ell p t)).value z = 0)
    (normalization : CoupledFarThreshold G')
    (far : ∀ q, CoupledFarThreshold (N.selected q).coupled)
    (threshold : ∀ q, (far q).threshold = normalization.threshold)
    (source : ∀ q sign j, PacketSource ((N.selected q).evaluation ()) sign
      (((N.selected q).coupled.packet () sign).sourceBand j) (far q).threshold)
    (source_value : ∀ q sign j z, (source q sign j).value z =
      (((N.selected q).coupled.packet () sign).source j).value z *
        terminalNormalizer (N.selected q).test.path lf a z)
    (source_mechanism : ∀ q sign j, (source q sign j).mechanism =
      (((N.selected q).coupled.packet () sign).source j).mechanism)
    (source_cost : ∀ q sign j, (source q sign j).cost =
      (((N.selected q).coupled.packet () sign).source j).cost)
    (sourcePrecision sourceBound : ℝ) (hsourcePrecision : 0 < sourcePrecision)
    (source_bounds : ∀ q sign j, sourcePrecision ≤ (source q sign j).precision ∧
      (source q sign j).prefactor ≤ sourceBound)
    (defect : ∀ q sign z, z ∈ coupledDomain (N.selected q).test.geometry sign p →
      (N.selected q).test.workingAnchor - (N.selected q).request.backstep ≤ z.re →
      (far q).threshold.Ready (N.selected q).test.path z.re →
      fderiv ℝ (fun w => ((N.selected q).coupled.packet () sign).value w *
        terminalNormalizer (N.selected q).test.path lf a w) z Complex.I - Complex.I *
      fderiv ℝ (fun w => ((N.selected q).coupled.packet () sign).value w *
        terminalNormalizer (N.selected q).test.path lf a w) z 1 = ∑ j, (source q sign j).value z)
    (collars : ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      ∃ offset constant precision collarBound : ℝ,
        0 ≤ offset ∧ 0 < constant ∧ 0 < precision ∧ 0 < collarBound ∧
        ∀ q, ∃ ev : ∀ sign, FormulaEvaluation ((N.selected q).evaluation ())
            (childIsolationFormula C sign p ell a) ((N.selected q).test.admittedRegion (N.selected q).coupled.bounds.threshold sign p .collar),
          (∀ u, (S'.family.test q).workingAnchor + offset ≤ u →
            H.Ready (N.selected q).test.path u) ∧
          (∀ sign z, z ∈ ((N.selected q).test.admittedRegion (N.selected q).coupled.bounds.threshold sign p .collar) →
            (ev sign).jet [] z =
              Complex.exp ((a : ℂ) * ((N.selected q).test.geometry.determination sign p).scale p z) *
                (((N.selected q).evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
              (((N.selected q).evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z) ∧
          ∀ sign z, z ∈ ((N.selected q).test.geometry.room sign p).collar →
            (S'.family.test q).workingAnchor + offset ≤ z.re →
            (∀ word ∈ (N.selected q).request.derivatives,
              ‖(ev sign).jet word z‖ ≤
                constant * Real.exp (-precision * (N.selected q).test.path.joinCost p z.re)) ∧
            ‖((N.selected q).coupled.packet () sign).value z *
              terminalNormalizer (N.selected q).test.path lf a z‖ ≤ collarBound)
    (domains :
    ∃ bound offset floor : ℝ, 0 < bound ∧ 0 ≤ offset ∧
      ∀ q, let left := max ((N.selected q).test.geometry.commonStart + offset) floor
        (N.selected q).test.geometry.commonStart < left ∧
        (∀ z ∈ terminalGoodDomain (N.selected q).test.geometry p, left < z.re →
          ‖terminalNormalizedFullValue (N.selected q).coupled () lf a z‖ ≤ bound) ∧
        ∀ sign z,
          z ∈ coupledDomain (terminalNarrowing (N.selected q).test.geometry p last).geometry sign p ∩
            {w | signedHeight sign w <
              ((terminalNarrowing (N.selected q).test.geometry p last).geometry.room sign p).good w.re +
              ((terminalNarrowing (N.selected q).test.geometry p last).geometry.room sign p).collarWidth w.re} →
          left < z.re →
          ‖((N.selected q).coupled.packet () sign).value z * terminalNormalizer (N.selected q).test.path lf a z‖ ≤ bound) :
    ∃ (I : ∀ q, TerminalIsolation (P.selected q) a last (earlier q)) (K c offset floor : ℝ),
      0 < K ∧ 0 < c ∧ 0 ≤ offset ∧ ∀ q,
      (I q).next = N.selected q ∧ (I q).constant = K ∧ (I q).precision = c ∧
      (I q).left = max ((S'.family.test q).workingAnchor + offset) floor ∧
      (I q).lastFree = lf ∧ (I q).far.threshold = (far q).threshold ∧
      HEq (I q).source (source q) ∧
      HEq (I q).narrowing (terminalCut (N.selected q).test.geometry p last (I q).left) := by
  obtain ⟨H, gate, isoOffset, K₀, c₀, collarBound, hisoOffset, hK₀, hc₀, hcollar, estimates⟩ := collars
  choose evaluation ready scalar bounds using estimates
  obtain ⟨B, domainOffset, domainFloor, hB, hdomainOffset, bounded⟩ := domains
  obtain ⟨sourceOffset, hsourceOffset, sourceReady⟩ :=
    leaf_selected_forward_ready S' startFloor normalization.threshold normalization.expressions
  apply leaf_terminal_records_on_members S S' P N shift hshift successor extension a last earlier
    lf hlf room zero K₀ c₀ isoOffset hK₀ hc₀ evaluation
    (fun q sign z hz hu word hw => (bounds q sign z hz hu).1 word hw)
    far sourceOffset _ source source_value source_mechanism source_cost
    sourcePrecision sourceBound hsourcePrecision source_bounds defect
    B domainOffset domainFloor hdomainOffset
    (fun q sign z hz hu => (bounded q).2.2 sign z hz hu)
  intro q u hu
  rw [threshold q, leaf_test_path_of_heq (N.request q) (N.tests q)]
  apply sourceReady q u
  have h := (S'.family.test q).geometry_backstep
  linarith [R'.backstep_nonnegative]

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
