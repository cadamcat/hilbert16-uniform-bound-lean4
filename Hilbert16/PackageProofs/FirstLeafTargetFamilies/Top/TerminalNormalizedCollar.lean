import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalRawJets
import Hilbert16.PackageProofs.TerminalIsolation.CollarInterior
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.OrdinaryProjection
import Hilbert16.PackageProofs.TerminalIsolation.PieceValues
import Hilbert16.Retest.FormalArray
/-!
# Normalized values on the original terminal collars

The last piece is the actual raw parent. Its isolation jet is exactly the
normalized coupled value minus the ordinary coefficient on the same test.
The fixed compact coefficient room therefore gives one collar bound.
Source: 03-separation.tex:1065–1166,1226–1238,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ q, PacketEvaluation C (A.test q)}
  {p : Fin m} {ell : Space m}

theorem leaf_terminal_normalized_difference (G : CoupledFamily A E p ell)
    (a : ℝ) (last : p.val + 1 = m) {lf : Fin k} (hlf : F.freeNode lf = p)
    (evaluation : ∀ q sign, FormulaEvaluation (E q) (childIsolationFormula C sign p ell a)
      ((A.test q).admittedRegion G.bounds.threshold sign p .collar))
    (scalar : ∀ q sign z, z ∈ ((A.test q).admittedRegion G.bounds.threshold sign p .collar) →
      (evaluation q sign).jet [] z =
        Complex.exp ((a : ℂ) * ((A.test q).geometry.determination sign p).scale p z) *
          ((E q).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
        ((E q).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z)
    (room : ∀ sign, R.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p a)).domain) :
    ∀ q sign z, z ∈ ((A.test q).admittedRegion G.bounds.threshold sign p .collar) →
      (G.packet q sign).value z * terminalNormalizer (A.test q).path lf a z -
        (C.coefficient sign (Function.update ell p a)).value ((A.test q).ordinary.value z) =
        (evaluation q sign).jet [] z := by
  intro q sign z hmem
  have hz : z ∈ ((A.test q).geometry.room sign p).collar := hmem.1
  obtain ⟨hinterior, hcoupled⟩ := terminalCollar_mem_interior (A.test q).geometry sign p hz
  have hparent : (G.packet q sign).value z =
      ((E q).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
    rw [(G.packet q sign).interior_identity p le_rfl z hinterior hcoupled hmem.2]
    have hpref : PacketAtom.raw (C := C) sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
        (childIsolationFormula C sign p ell a).atoms := by
      simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
    rw [coupled_formula_jet_nil (E q) sign p p ell
      ((G.packet q sign).piece p le_rfl) inter_subset_left
        ⟨hz.1, (evaluation q sign).atom_domains _ hpref hmem⟩]
    simp [show ∀ l : Fin m, ¬ (p ≤ l ∧ l < p) from
      fun _ h => not_lt_of_ge h.1 h.2]
  have hatom : PacketAtom.raw (C := C) sign
      (PacketLabel.child p (prefixCoefficients ell p) a) ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hraw := leaf_terminal_raw_jet (E q) sign a last hz.1
    ((evaluation q sign).atom_domains _ hatom hmem) (room sign) []
  have hprojection : terminalOrdinaryProjection ((A.test q).input z) =
      (A.test q).ordinary.value z := by
    rw [terminalOrdinaryProjection_coordinates]
    funext j
    simp [PacketTest.input]
  have hchild : ((E q).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z =
      (C.coefficient sign (Function.update ell p a)).value ((A.test q).ordinary.value z) := by
    simpa only [complexIndependentJet, hprojection] using hraw
  rw [scalar q sign z hmem, hparent, terminalNormalizer_eq_band (A.test q).geometry hlf a sign p hz.1,
    hchild]
  ring

/-- The bound uses the original compact room and the common isolation
estimate; no pointwise bound or left edge is selected. -/
theorem leaf_terminal_normalized_collar (G : CoupledFamily A E p ell)
    (a : ℝ) (last : p.val + 1 = m) {lf : Fin k} (hlf : F.freeNode lf = p)
    (evaluation : ∀ q sign, FormulaEvaluation (E q) (childIsolationFormula C sign p ell a)
      ((A.test q).admittedRegion G.bounds.threshold sign p .collar))
    (scalar : ∀ q sign z, z ∈ ((A.test q).admittedRegion G.bounds.threshold sign p .collar) →
      (evaluation q sign).jet [] z =
        Complex.exp ((a : ℂ) * ((A.test q).geometry.determination sign p).scale p z) *
          ((E q).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
        ((E q).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z)
    (B : ℝ) (hB : 0 ≤ B)
    (coefficient : ∀ q sign z, z ∈ ((A.test q).geometry.room sign p).collar →
      ‖(C.coefficient sign (Function.update ell p a)).value ((A.test q).ordinary.value z)‖ ≤ B)
    (room : ∀ sign, R.ordinary.larger ⊆
      (C.coefficient sign (Function.update ell p a)).domain)
    (H : RateThreshold m) (constant precision : ℝ)
    (hconstant : 0 < constant) (hprecision : 0 < precision)
    (packet : ∀ q u, H.Ready (A.test q).path u →
      G.bounds.threshold.Ready (A.test q).path u)
    (estimate : ∀ q sign z, z ∈ ((A.test q).geometry.room sign p).collar →
      (A.test q).InWindow H z.re →
      ‖(evaluation q sign).jet [] z‖ ≤ constant * Real.exp (-precision * (A.test q).path.joinCost p z.re)) :
    ∃ B : ℝ, 0 < B ∧ ∀ q sign z, z ∈ ((A.test q).geometry.room sign p).collar →
      (A.test q).InWindow H z.re →
      ‖(G.packet q sign).value z * terminalNormalizer (A.test q).path lf a z‖ ≤ B := by
  have hdifference := leaf_terminal_normalized_difference G a last hlf evaluation scalar room
  refine ⟨constant + B, by linarith, ?_⟩
  intro q sign z hz hready
  have hjoin : 0 ≤ (A.test q).path.joinCost p z.re :=
    div_nonneg (Real.exp_pos _).le ((A.test q).geometry.rates_positive sign p z.re hz.1.1).le
  have hexp : Real.exp (-precision * (A.test q).path.joinCost p z.re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hjoin)
  have hiso := (estimate q sign z hz hready).trans
    (by simpa using mul_le_mul_of_nonneg_left hexp hconstant.le)
  have hc := coefficient q sign z hz
  have hid := hdifference q sign z ⟨hz, hready.1, packet q z.re hready.2⟩
  have heq : (G.packet q sign).value z * terminalNormalizer (A.test q).path lf a z =
      (evaluation q sign).jet [] z +
        (C.coefficient sign (Function.update ell p a)).value ((A.test q).ordinary.value z) := by
    rw [← hid]
    ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hiso hc)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
