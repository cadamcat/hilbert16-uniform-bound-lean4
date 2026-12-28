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
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.Separation.RateDefects
/-!
# The defect envelope from the prescribed normalized sources

The existing normalized source products bound the defect of the same
actual glued function. Exact histories transport this bound to the family.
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

/-- Use the already selected source functions; no new normalization or
source family is chosen to obtain the common glued defect envelope. -/
theorem leaf_selected_defect_envelope
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell)
    (P : SelectedCoupledFamily D.pathSupply G)
    (histories : ∀ q, (P.selected q).history = S.history q)
    (coupling : ∀ q, HEq (P.selected q).coupled (coupledMember G q))
    (lf : Fin k) (a : ℝ) (H : RateThreshold m) (amplitude : ℝ)
    (far : ∀ q, CoupledFarThreshold (P.selected q).coupled)
    (source : ∀ q sign (j : Fin ((P.selected q).coupled.packet () sign).sourceCount),
      PacketSource ((P.selected q).evaluation ()) sign
        (((P.selected q).coupled.packet () sign).sourceBand j) (far q).threshold)
    (ready : ∀ q u, H.Ready (P.selected q).test.path u →
      (far q).threshold.Ready (P.selected q).test.path u)
    (values : ∀ q sign j z, (source q sign j).value z =
      (((P.selected q).coupled.packet () sign).source j).value z *
        terminalNormalizer (P.selected q).test.path lf a z)
    (envelope : ∀ q sign z, z ∈ coupledDomain (P.selected q).test.geometry sign p →
      H.Ready (P.selected q).test.path z.re →
      ‖∑ j, (source q sign j).value z‖ ≤ amplitude * Real.exp (-z.re)) :
    ∀ q z, z ∈ fullCoupledDomain (S.family.test q).geometry p →
      (S.family.test q).InWindow H z.re →
      ‖pathDefect (terminalNormalizedFullValue G q lf a) z‖ ≤ amplitude * Real.exp (-z.re) := by
  intro q
  apply leaf_exact_terminal_envelope S exact G q (P.selected q) (histories q) (coupling q)
    lf a H amplitude
  rintro z ⟨sign, hz⟩ hr
  have hdefect := terminalNormalizedFull_defect (P.selected q).coupled (P.selected q).control
    () sign lf a hz ⟨hr.1, (far q).packet_ready () z.re (ready q z.re hr.2)⟩
  have hvalues : (∑ j, (((P.selected q).coupled.packet () sign).source j).value z *
      terminalNormalizer (P.selected q).test.path lf a z) = ∑ j, (source q sign j).value z := by
    apply Finset.sum_congr rfl
    intro j _
    exact (values q sign j z).symm
  rw [hdefect, hvalues]
  exact envelope q sign z hz hr.2

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
