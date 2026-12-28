import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.GoodCorrection
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.GoodSlab
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.DefectCorrection
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.RateDefects
/-!
# One Cauchy bound for all normalized terminal members

The common strip height and normalized defect envelope give the same
correction constant on every later good slab. Only its cut column varies
with the member; the absolute correction floor is fixed in advance.
Source: 03-separation.tex:337–377,1065–1147,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open Hilbert16.Separation (pathDefect)
open Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ q, PacketEvaluation C (A.test q)}
  {p : Fin m} {ell : Space m}

/-- A common readiness offset replaces finite-index readiness. The bound
and correction floor precede all members and all later cut columns. -/
theorem leaf_terminal_normalized_correction (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (lf : Fin k) (a : ℝ)
    (far : RateThreshold m) (M offset : ℝ) (hM : 0 < M) (hoffset : 0 ≤ offset)
    (ready : ∀ q u, (A.test q).geometry.commonStart + offset ≤ u →
      far.Ready (A.test q).path u)
    (packet : ∀ q u, (A.test q).geometry.commonStart + offset ≤ u →
      G.bounds.threshold.Ready (A.test q).path u)
    (envelope : ∀ q z, z ∈ fullCoupledDomain (A.test q).geometry p →
      (A.test q).workingAnchor - R.backstep ≤ z.re →
      far.Ready (A.test q).path z.re →
      ‖pathDefect (terminalNormalizedFullValue G q lf a) z‖ ≤ M * Real.exp (-z.re)) :
    ∃ K floor : ℝ, 0 < K ∧ ∀ q cut,
      (A.test q).geometry.commonStart + offset < cut → floor ≤ cut →
      (A.test q).workingAnchor - R.backstep ≤ cut →
      Integrable (zeroExtendedPathDefect (terminalGoodSlab (A.test q).geometry p cut)
        (terminalNormalizedFullValue G q lf a)) ∧
      Continuous (terminalGoodCorrection G q lf a cut) ∧
      DiffContOnCl ℂ (fun z => terminalNormalizedFullValue G q lf a z -
        terminalGoodCorrection G q lf a cut z) (terminalGoodSlab (A.test q).geometry p cut) ∧
      (∀ z, ‖terminalGoodCorrection G q lf a cut z‖ ≤ K * Real.exp (-cut)) ∧
      (∀ z, ‖terminalGoodCorrection G q lf a cut z‖ ≤ 1) ∧
      Tendsto (terminalGoodCorrection G q lf a cut) (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨Ccorr, hCcorr, hcorr⟩ := exists_zeroExtendedPathDefect_correction_bound
  let width := A.commonBound ^ 2
  let K := Ccorr * (1 + 2 * width) * M
  let floor := Real.log (max K 1)
  have hwidth : 0 ≤ width := sq_nonneg _
  have hK : 0 < K := mul_pos (mul_pos hCcorr (by positivity)) hM
  refine ⟨K, floor, hK, ?_⟩
  intro q cut hcut hfloor hw
  have hcommon : (A.test q).geometry.commonStart < cut := by linarith
  let U := terminalGoodSlab (A.test q).geometry p cut
  let f := terminalNormalizedFullValue G q lf a
  obtain ⟨hfcont, hfsmooth⟩ := terminalGoodSlab_normalized_regular G Q q lf a hcommon
    (fun u hu => ⟨hw.trans hu, packet q u (hcut.le.trans hu)⟩)
  have hstrip : ∀ z ∈ U, cut < z.re ∧ z.im ∈ Icc (-width) width := by
    intro z hz
    have hcl := terminalGoodSlab_closure_coverage (A.test q).geometry p hcommon (subset_closure hz)
    have hb : (A.test q).geometry.constant ^ 2 ≤ width :=
      pow_le_pow_left₀ (A.test q).geometry.constant_positive.le (A.geometry_bound q) 2
    exact ⟨hz.2, abs_le.mp (hcl.2.2.1.trans hb)⟩
  have hbound : ∀ z ∈ U, ‖pathDefect f z‖ ≤ M * Real.exp (-z.re) := by
    intro z hz
    have hcl := terminalGoodSlab_closure_coverage (A.test q).geometry p hcommon (subset_closure hz)
    exact envelope q z hcl.2.2.2.2 (hw.trans hz.2.le) (ready q z.re (hcut.le.trans hz.2.le))
  obtain ⟨hint, hhol, hcont, hnorm, htendsto⟩ :=
    hcorr U f (-width) width cut M (terminalGoodSlab_isOpen _ _ _)
      hfsmooth (neg_le_self hwidth) hM.le hstrip hbound
  have hnorm' : ∀ z, ‖terminalGoodCorrection G q lf a cut z‖ ≤ K * Real.exp (-cut) := by
    intro z
    have h := hnorm z
    have hw : width - (-width) = 2 * width := by ring
    rw [hw] at h
    exact h
  refine ⟨hint, hcont, ⟨hhol, hfcont.sub hcont.continuousOn⟩, hnorm', ?_, htendsto⟩
  intro z
  apply (hnorm' z).trans
  have hpositive : 0 < max K 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hprod : K ≤ Real.exp floor := by
    rw [Real.exp_log hpositive]
    exact le_max_left _ _
  have hsmall : Real.exp (-cut) ≤ Real.exp (-floor) := Real.exp_le_exp.mpr (by linarith)
  calc
    K * Real.exp (-cut) ≤ Real.exp floor * Real.exp (-floor) :=
      mul_le_mul hprod hsmall (Real.exp_pos _).le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
