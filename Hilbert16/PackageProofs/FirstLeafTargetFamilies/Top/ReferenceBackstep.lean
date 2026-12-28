import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
/-!
# The reference gap over a fixed real interval

The geometry's exponential lower rate bound quadruples the reference
logarithm over a window of width at least its constant times log 4.
Source: 02-flags.tex:366–407;03-separation.tex:807–817,1380–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

/-- A sufficiently wide real interval gives the factor-four reference gap. -/
theorem leaf_reference_backstep_of_window {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {p : Fin m}
    (i : ι) (col anchor : ℝ)
    (hstart : (A.test i).geometry.commonStart < col)
    (hcol : col < anchor)
    (hwidth : (A.test i).geometry.constant * Real.log 4 ≤ anchor - col) :
    4 * (A.test i).path.referenceLog p col
      ≤ (A.test i).path.referenceLog p anchor := by
  have hC : 0 < (A.test i).geometry.constant :=
    (A.test i).geometry.constant_positive
  have hroom : ∀ u : ℝ, col < u → ((A.test i).geometry.room true p).start < u := by
    intro u hu
    rw [(A.test i).geometry.common_start]
    exact lt_trans hstart hu
  have hpos' : ∀ u ∈ Set.Icc col anchor,
      (0 : ℝ) < (A.test i).path.referenceLog p u := by
    intro u hu
    have hlt : ((A.test i).geometry.room true p).start < u := by
      rw [(A.test i).geometry.common_start]
      exact lt_of_lt_of_le hstart hu.1
    exact lt_trans zero_lt_one
      ((A.test i).geometry.reference_positive true p p u hlt)
  have hrate : ∀ u : ℝ, col < u →
      (A.test i).path.referenceLog p u / (A.test i).geometry.constant
        ≤ (A.test i).path.rate p u := by
    intro u hu
    exact (((A.test i).geometry.real_rate_bounds true p p u (hroom u hu)).1)
  have himg : Set.MapsTo (fun u => (A.test i).path.referenceLog p u)
      (Set.Icc col anchor) {0}ᶜ := by
    intro u hu
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_of_gt (hpos' u hu)
  have hcontR : ContinuousOn (fun u => (A.test i).path.referenceLog p u)
      (Set.Icc col anchor) :=
    ((A.test i).path.referenceLog_smooth p).continuous.continuousOn
  have hcont : ContinuousOn (fun u => Real.log ((A.test i).path.referenceLog p u))
      (Set.Icc col anchor) :=
    Real.continuousOn_log.comp hcontR himg
  have hdiff : DifferentiableOn ℝ
      (fun u => Real.log ((A.test i).path.referenceLog p u))
      (Set.Ioo col anchor) := by
    intro u hu
    have hne : (A.test i).path.referenceLog p u ≠ 0 :=
      ne_of_gt (hpos' u ⟨hu.1.le, hu.2.le⟩)
    have hdat : DifferentiableAt ℝ (fun u => (A.test i).path.referenceLog p u) u :=
      (((A.test i).path.referenceLog_smooth p).differentiable
        (by simp)).differentiableAt
    exact (hdat.log hne).differentiableWithinAt
  obtain ⟨ξ, hξ, hder⟩ := exists_deriv_eq_slope _ hcol hcont hdiff
  have hξpos : (0 : ℝ) < (A.test i).path.referenceLog p ξ :=
    hpos' ξ ⟨hξ.1.le, hξ.2.le⟩
  have hdatξ : DifferentiableAt ℝ (fun u => (A.test i).path.referenceLog p u) ξ :=
    (((A.test i).path.referenceLog_smooth p).differentiable
      (by simp)).differentiableAt
  have hrate_def : (A.test i).path.rate p ξ
      = deriv (fun u => (A.test i).path.referenceLog p u) ξ := rfl
  have hderξ : deriv (fun u => Real.log ((A.test i).path.referenceLog p u)) ξ
      = ((A.test i).path.referenceLog p ξ)⁻¹ * (A.test i).path.rate p ξ := by
    rw [deriv.log hdatξ hξpos.ne', div_eq_mul_inv, ← hrate_def]
    exact mul_comm _ _
  have hlb : ((A.test i).geometry.constant)⁻¹
      ≤ deriv (fun u => Real.log ((A.test i).path.referenceLog p u)) ξ := by
    rw [hderξ]
    have hr := hrate ξ hξ.1
    have heq : ((A.test i).geometry.constant)⁻¹
        = ((A.test i).path.referenceLog p ξ)⁻¹ *
          ((A.test i).path.referenceLog p ξ / (A.test i).geometry.constant) := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hξpos.ne', one_mul]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hξpos.le)
  have wpos : 0 < anchor - col := sub_pos.mpr hcol
  have hsplit : Real.log ((A.test i).path.referenceLog p anchor)
        - Real.log ((A.test i).path.referenceLog p col)
      = deriv (fun u => Real.log ((A.test i).path.referenceLog p u)) ξ
        * (anchor - col) := by
    rw [hder]
    rw [div_mul_cancel₀ _ wpos.ne']
  have hmain : Real.log 4
      ≤ Real.log ((A.test i).path.referenceLog p anchor)
        - Real.log ((A.test i).path.referenceLog p col) := by
    rw [hsplit]
    have heq : Real.log 4
        = ((A.test i).geometry.constant)⁻¹ *
          ((A.test i).geometry.constant * Real.log 4) := by
      rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
    rw [heq]
    calc ((A.test i).geometry.constant)⁻¹ * ((A.test i).geometry.constant * Real.log 4)
        ≤ ((A.test i).geometry.constant)⁻¹ * (anchor - col) :=
          mul_le_mul_of_nonneg_left hwidth (inv_nonneg.mpr hC.le)
      _ ≤ deriv (fun u => Real.log ((A.test i).path.referenceLog p u)) ξ
          * (anchor - col) :=
          mul_le_mul_of_nonneg_right hlb wpos.le
  have hA : (0 : ℝ) < (A.test i).path.referenceLog p anchor :=
    hpos' anchor ⟨hcol.le, le_rfl⟩
  have hCp : (0 : ℝ) < (A.test i).path.referenceLog p col :=
    hpos' col ⟨le_rfl, hcol.le⟩
  have h4C : (0 : ℝ) < 4 * (A.test i).path.referenceLog p col :=
    mul_pos (by norm_num) hCp
  have hlog : Real.log (4 * (A.test i).path.referenceLog p col)
      ≤ Real.log ((A.test i).path.referenceLog p anchor) := by
    rw [Real.log_mul (by norm_num) hCp.ne']
    linarith
  have e1 := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log h4C, Real.exp_log hA] at e1


end Hilbert16.PackageProofs.FirstLeafTargetFamilies
