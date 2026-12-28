import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.GoodSlab
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.DefectCorrection
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedDefectEnvelope
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.RateDefects
/-!
# Cauchy correction on the actual terminal good slab

The normalized defect is extended by zero from each far-starting slab.
Its area transform is continuous on the plane, makes the actual normalized
value holomorphic inside, and has a uniform bound that vanishes as the
left column moves to infinity. On each fixed slab it also tends to zero
at infinity, without a pointwise exponential rate.
Source: 03-separation.tex:337–377,450–481,1065–1147.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter MeasureTheory Hilbert16.Blueprint
open Hilbert16.Separation (pathDefect areaCauchyTransform)
open InnerProxies.Construction
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

def terminalGoodCorrection (G : CoupledFamily A E p ell) (i : ι) (lf : Fin k)
    (a left : ℝ) (z : ℂ) : ℂ :=
  (Complex.I / 2) * areaCauchyTransform
    (zeroExtendedPathDefect (terminalGoodSlab (A.test i).geometry p left)
      (terminalNormalizedFullValue G i lf a)) z

/-- For one actual member the threshold, amplitudes and left edge are chosen
before every later cut column and every evaluation point. -/
theorem exists_terminalGoodSlab_correction [Finite ι] (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (last : p.val + 1 = m)
    {lf : Fin k} (hlf : F.freeNode lf = p) (a : ℝ) (i : ι) :
    ∃ far : CoupledFarThreshold G, ∃ M K left : ℝ,
      0 < M ∧ 0 < K ∧ (A.test i).geometry.commonStart < left ∧
      (∀ u, left ≤ u → far.threshold.Ready (A.test i).path u) ∧
      (∀ sign (q : Fin (G.packet i sign).sourceCount) z,
        z ∈ coupledDomain (A.test i).geometry sign p →
        far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
        logPlusNorm (terminalNormalizer (A.test i).path lf a z) ≤
          G.sourcePrecision / 2 * ((G.packet i sign).source q).cost z) ∧
      (∀ z, z ∈ fullCoupledDomain (A.test i).geometry p →
        (A.test i).workingAnchor - R.backstep ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect (terminalNormalizedFullValue G i lf a) z‖ ≤ M * Real.exp (-z.re)) ∧
      ∀ cut : ℝ, left ≤ cut →
        Integrable (zeroExtendedPathDefect (terminalGoodSlab (A.test i).geometry p cut)
          (terminalNormalizedFullValue G i lf a)) ∧
        Continuous (terminalGoodCorrection G i lf a cut) ∧
        DiffContOnCl ℂ (fun z => terminalNormalizedFullValue G i lf a z -
          terminalGoodCorrection G i lf a cut z) (terminalGoodSlab (A.test i).geometry p cut) ∧
        (∀ z, ‖terminalGoodCorrection G i lf a cut z‖ ≤ K * Real.exp (-cut)) ∧
        (∀ z, ‖terminalGoodCorrection G i lf a cut z‖ ≤ 1) ∧
        Tendsto (terminalGoodCorrection G i lf a cut) (comap Complex.re atTop) (𝓝 0) := by
  obtain ⟨far, M, hM, _, hnorm, henv⟩ :=
    exists_terminal_normalized_defect_envelope G Q last hlf a
  obtain ⟨shift, _, hready⟩ := CoupledQuantitativeControl.forward_ready_of_finite
    A far.threshold far.expressions
  obtain ⟨Ccorr, hCcorr, hcorr⟩ := exists_zeroExtendedPathDefect_correction_bound
  let width := (A.test i).geometry.constant ^ 2
  have hwidth : 0 ≤ width := sq_nonneg _
  let K := Ccorr * (1 + 2 * width) * M
  have hK : 0 < K := mul_pos (mul_pos hCcorr (by positivity)) hM
  let floor := max (Real.log (max K 1)) ((A.test i).workingAnchor - R.backstep)
  let left := max ((A.test i).geometry.commonStart + shift)
    (max ((A.test i).geometry.commonStart + 1) floor)
  have hcommon : (A.test i).geometry.commonStart < left := by
    have h := (le_max_left ((A.test i).geometry.commonStart + 1) floor).trans
      (le_max_right ((A.test i).geometry.commonStart + shift) _)
    linarith
  have hreadyLeft : ∀ u, left ≤ u → far.threshold.Ready (A.test i).path u := by
    intro u hu
    exact hready i u ((le_max_left _ _).trans hu)
  have hfloor : floor ≤ left :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hw : (A.test i).workingAnchor - R.backstep ≤ left :=
    (le_max_right _ _).trans hfloor
  refine ⟨far, M, K, left, hM, hK, hcommon, hreadyLeft,
    hnorm i, henv i, ?_⟩
  intro cut hcut
  have hcutCommon : (A.test i).geometry.commonStart < cut := hcommon.trans_le hcut
  let U := terminalGoodSlab (A.test i).geometry p cut
  let f := terminalNormalizedFullValue G i lf a
  obtain ⟨hfcont, hfsmooth⟩ := terminalGoodSlab_normalized_regular G Q i lf a hcutCommon
    (fun u hu => ⟨hw.trans (hcut.trans hu), far.packet_ready i u (hreadyLeft u (hcut.trans hu))⟩)
  have hstrip : ∀ z ∈ U, cut < z.re ∧ z.im ∈ Icc (-width) width := by
    intro z hz
    have hcl := terminalGoodSlab_closure_coverage (A.test i).geometry p hcutCommon (subset_closure hz)
    exact ⟨hz.2, abs_le.mp hcl.2.2.1⟩
  have hbound : ∀ z ∈ U, ‖pathDefect f z‖ ≤ M * Real.exp (-z.re) := by
    intro z hz
    have hcl := terminalGoodSlab_closure_coverage (A.test i).geometry p hcutCommon (subset_closure hz)
    exact henv i z hcl.2.2.2.2 (hw.trans (hcut.trans hz.2.le)) (hreadyLeft z.re (hcut.trans hz.2.le))
  obtain ⟨hint, hhol, hcont, hnormBound, htendsto⟩ :=
    hcorr U f (-width) width cut M (terminalGoodSlab_isOpen _ _ _)
      hfsmooth (neg_le_self hwidth) hM.le hstrip hbound
  refine ⟨hint, hcont, ⟨hhol, hfcont.sub hcont.continuousOn⟩, ?_, ?_, htendsto⟩
  · intro z
    have h := hnormBound z
    have hw : width - (-width) = 2 * width := by ring
    rw [hw] at h
    exact h
  · intro z
    have h := hnormBound z
    have hw : width - (-width) = 2 * width := by ring
    rw [hw] at h
    have hKexp : K * Real.exp (-cut) ≤ 1 := by
      have hpositive : 0 < max K 1 := zero_lt_one.trans_le (le_max_right _ _)
      have hprod : K ≤ Real.exp floor := by
        apply le_trans (b := Real.exp (Real.log (max K 1)))
        · rw [Real.exp_log hpositive]
          exact le_max_left _ _
        · exact Real.exp_le_exp.mpr (le_max_left _ _)
      have hsmall : Real.exp (-cut) ≤ Real.exp (-floor) :=
        Real.exp_le_exp.mpr (by linarith [hfloor.trans hcut])
      calc
        _ ≤ Real.exp floor * Real.exp (-floor) :=
          mul_le_mul hprod hsmall (Real.exp_pos _).le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    exact h.trans hKexp

end Hilbert16.PackageProofs.TerminalIsolation
