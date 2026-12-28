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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedDefectEnvelope
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.Separation.RateDefects
/-!
# A common defect threshold for the prescribed normalized sources

The existing source and spare-cost thresholds are joined once. The same
source sum bounds the glued defect with the family's original amplitude.
Source: 03-separation.tex:174–205,1065–1147,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open Hilbert16.Separation (pathDefect)
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- The same chosen sources supply the common full-domain defect envelope. -/
theorem leaf_terminal_domain_envelope
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell)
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
        (((G.sourceCount : ℝ) + 1) * G.commonBound * Env.amplitude) * Real.exp (-z.re)) :
    let amplitude := ((G.sourceCount : ℝ) + 1) * G.commonBound * Env.amplitude
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1) ∧
      0 < amplitude ∧ ∀ q z, z ∈ fullCoupledDomain (S.family.test q).geometry p →
        (S.family.test q).InWindow H z.re →
        ‖pathDefect (terminalNormalizedFullValue G q lf a) z‖ ≤ amplitude * Real.exp (-z.re) := by
  let H : RateThreshold m := ⟨normalization.threshold.comparisons ++ Env.far.threshold.comparisons⟩
  refine ⟨H, ?_, by positivity [G.commonBound_positive, Env.amplitude_positive], ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact normalization.expressions e he
    · exact Env.far.expressions e he
  · apply leaf_selected_defect_envelope S exact G P histories coupling lf a H _ far source
    · intro q u hr
      rw [threshold q]
      exact fun e he => hr e (List.mem_append_left _ he)
    · exact values
    · intro q sign z hz hr
      exact bounds q sign z hz
        (fun e he => hr e (List.mem_append_left _ he))
        (fun e he => hr e (List.mem_append_right _ he))

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
