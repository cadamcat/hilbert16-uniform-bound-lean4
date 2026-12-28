import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstFamilyGeometry
import Hilbert16.PackageProofs.TerminalIsolation.CoupledOpenDomain
import Hilbert16.PackageProofs.TerminalIsolation.GluedPieceValues
import Hilbert16.PackageProofs.TerminalIsolation.SeamGlue
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.Separation.RootLogarithms
/-!
# Geometry of a finite coupled family

All finite seam interpolations agree on the real overlap. The original
anchor clock supplies one far threshold for their actual band rooms.
Source: 03-separation.tex:91–112,270–294,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- The actual multiband gluing supplies every geometric overlap required
by quantitative control, at its unchanged numerical threshold. -/
theorem leaf_general_family_geometry
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (p : Fin m) (ell : Space m) (G : CoupledFamily S.family S.evaluation p ell)
    (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S.evaluation q)
      (coupledFormula sign j p ell) (((S.family.test q).geometry.room sign j).domain ∩
          (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (rule : ∀ q sign (j : Fin m), j < p → SeamCutoff ((S.family.test q).geometry.room sign j).collar)
    (left : ∀ q sign j (hj : j < p) z, z ∈ ((S.family.test q).geometry.room sign j).collar →
      signedHeight sign z ≤ ((S.family.test q).geometry.room sign j).good z.re → (rule q sign j hj).value z = 0)
    (right : ∀ q sign j (hj : j < p) z, z ∈ ((S.family.test q).geometry.room sign j).collar →
      ((S.family.test q).geometry.room sign j).good z.re +
        ((S.family.test q).geometry.room sign j).collarWidth z.re / 2 ≤ signedHeight sign z →
      (rule q sign j hj).value z = 1)
    (hready : ∀ q u, G.bounds.threshold.Ready (S.family.test q).path u → (S.family.test q).workingAnchor ≤ u)
    (value : ∀ q sign, (G.packet q sign).value = seamGlue (rule q) sign (bandPieceJets (rootAlignedPieces (S.evaluation q) ell (piece q) sign)))
    (rate : ∀ q sign, (G.packet q sign).rate = fun l => seamGlue (rule q) sign
      (fun j => ((S.family.test q).geometry.determination sign j).scale l)) :
    ∃ far : CoupledFarThreshold G,
      far.threshold = G.bounds.threshold ∧
      (∀ q sign, IsOpen (coupledDomain (S.family.test q).geometry sign p)) ∧
      (∀ q, EqOn (G.packet q true).value (G.packet q false).value
        (coupledDomain (S.family.test q).geometry true p ∩ coupledDomain (S.family.test q).geometry false p)) ∧
      (∀ q l, EqOn ((G.packet q true).rate l) ((G.packet q false).rate l)
        (coupledDomain (S.family.test q).geometry true p ∩ coupledDomain (S.family.test q).geometry false p)) ∧
      ∀ q l, EqOn (((S.family.test q).geometry.determination true C.firstBand).logarithm l)
        (((S.family.test q).geometry.determination false C.firstBand).logarithm l)
        (((S.family.test q).geometry.room true C.firstBand).domain ∩
          ((S.family.test q).geometry.room false C.firstBand).domain) := by
  let far : CoupledFarThreshold G := {
    threshold := G.bounds.threshold
    expressions := G.bounds.threshold_expressions
    packet_ready := fun _ _ hr => hr }
  refine ⟨far, rfl, (fun q sign => isOpen_coupledDomain _ _ _), ?_, ?_, ?_⟩
  · intro q z hz
    rw [value q true, value q false]
    exact seamGlue_value_overlap (rule q) (left q) (right q) (S.evaluation q) ell (piece q) hz
  · intro q l z hz
    rw [rate q true, rate q false]
    exact seamGlue_rate_overlap (rule q) (left q) (right q) (S.evaluation q) l hz
  · intro q l z hz
    exact Hilbert16.Separation.root_logarithms_eq (S.evaluation q) hz.1 hz.2 l

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
