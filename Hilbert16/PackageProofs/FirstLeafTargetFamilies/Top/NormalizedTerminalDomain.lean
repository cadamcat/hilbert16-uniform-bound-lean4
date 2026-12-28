import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CouplingMembers
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalDomainEnvelope
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalDomainFromEnvelope
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalMemberBounds
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.Separation.RateDefects
/-!
# The normalized terminal domain from the prescribed sources and collars

The same selected source products and previously obtained collar estimates
supply one bound and common left-edge parameters for the full terminal domain.
Source: 03-separation.tex:1065–1147,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Consume the already constructed normalized sources and collar data on
the same prefixes. No new normalization or finite coefficient data is chosen. -/
theorem leaf_normalized_terminal_domain_bounds
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (startFloor : S.StartFloor) (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (raw : CoupledGrowth G)
    (P : SelectedCoupledFamily D.pathSupply G)
    (histories : ∀ q, (P.selected q).history = S.history q)
    (coupling : ∀ q, HEq (P.selected q).coupled (coupledMember G q))
    (lf : Fin k) (a : ℝ) (normalization : CoupledFarThreshold G) (Env : CoupledSourceEnvelope G)
    (far : ∀ q, CoupledFarThreshold (P.selected q).coupled)
    (threshold : ∀ q, (far q).threshold = normalization.threshold)
    (source : ∀ q sign (j : Fin ((P.selected q).coupled.packet () sign).sourceCount),
      PacketSource ((P.selected q).evaluation ()) sign
        (((P.selected q).coupled.packet () sign).sourceBand j) (far q).threshold)
    (values : ∀ q sign j z, (source q sign j).value z =
      (((P.selected q).coupled.packet () sign).source j).value z *
        terminalNormalizer (P.selected q).test.path lf a z)
    (bounds : ∀ q sign z, z ∈ coupledDomain (P.selected q).test.geometry sign p →
      normalization.threshold.Ready (P.selected q).test.path z.re →
      Env.far.threshold.Ready (P.selected q).test.path z.re →
      ‖∑ j, (source q sign j).value z‖ ≤
        (((G.sourceCount : ℝ) + 1) * G.commonBound * Env.amplitude) * Real.exp (-z.re))
    (last : p.val + 1 = m) (hlf : F.freeNode lf = p)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (anchorOffset : ℝ) (anchor : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + anchorOffset)
    (collars : ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1) ∧
      ∃ offset constant precision collarBound : ℝ,
        0 ≤ offset ∧ 0 < constant ∧ 0 < precision ∧ 0 < collarBound ∧
        ∀ q, ∃ ev : ∀ sign, FormulaEvaluation ((P.selected q).evaluation ())
            (childIsolationFormula C sign p ell a) ((P.selected q).test.admittedRegion (P.selected q).coupled.bounds.threshold sign p .collar),
          (∀ u, (S.family.test q).workingAnchor + offset ≤ u →
            H.Ready (P.selected q).test.path u) ∧
          (∀ sign z, z ∈ ((P.selected q).test.admittedRegion (P.selected q).coupled.bounds.threshold sign p .collar) →
            (ev sign).jet [] z =
              Complex.exp ((a : ℂ) * ((P.selected q).test.geometry.determination sign p).scale p z) *
                (((P.selected q).evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
              (((P.selected q).evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z) ∧
          ∀ sign z, z ∈ ((P.selected q).test.geometry.room sign p).collar →
            (S.family.test q).workingAnchor + offset ≤ z.re →
            (∀ word ∈ (P.selected q).request.derivatives,
              ‖(ev sign).jet word z‖ ≤
                constant * Real.exp (-precision * (P.selected q).test.path.joinCost p z.re)) ∧
            ‖((P.selected q).coupled.packet () sign).value z *
              terminalNormalizer (P.selected q).test.path lf a z‖ ≤ collarBound) :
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
  obtain ⟨H, gate, hAmplitude, envelope⟩ := leaf_terminal_domain_envelope S exact G P histories
    coupling lf a normalization Env far threshold source values bounds
  apply leaf_terminal_domain_from_envelope S exact startFloor G Q raw P histories coupling
    last lf hlf a clock anchorOffset anchor _ H gate _ hAmplitude envelope
  obtain ⟨_, _, collarOffset, _, _, C₀, _, _, _, hC₀, estimates⟩ := collars
  refine ⟨collarOffset, C₀, hC₀, ?_⟩
  intro q sign z hz hleft
  obtain ⟨_, _, _, hbounds⟩ := estimates q
  exact (hbounds sign z hz hleft).2

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
