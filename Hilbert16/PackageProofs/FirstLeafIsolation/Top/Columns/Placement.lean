import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Safe left columns inside a fixed backstep

The reference scale gains a factor four across a sufficiently wide
backstep, and proxy comparison bounds the complete left column.
Source: 03-separation.tex:799–899.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Forward readiness on a backstep column from an eligible anchor. -/
theorem ready_forward_of_eligible {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    {B : CoupledProxyFamily G} (growth : CoupledProxyGrowth G B) (i : ι)
    (col : ℝ) (hback : (A.test i).workingAnchor - R.backstep ≤ col)
    (helig : (A.test i).BackstepEligible growth.far.threshold) :
    ∀ u, col ≤ u → growth.far.threshold.Ready (A.test i).path u := by
  intro u hu
  exact helig.2 u (by linarith)

/-- The factor-four backstep bound from exp-type reference growth.

The geometry's lower rate bound (`real_rate_bounds`) makes the reference
logarithm grow at least exponentially with rate `1 / constant`, so over a
window of width `constant * log 4` it quadruples. Source:
03-separation.tex:807-817; estimate 02-flags.tex:366-407. -/
theorem reference_backstep_of_window {m n k : ℕ} {F : FlagSignature m k}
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

/-- Proxy eligibility from growth eligibility through the ready transfer. -/
theorem backstepEligible_of_growthEligible {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    {B : CoupledProxyFamily G} (growth : CoupledProxyGrowth G B) (i : ι)
    (helig : (A.test i).BackstepEligible growth.far.threshold) :
    (A.test i).BackstepEligible B.far.threshold :=
  ⟨helig.1, fun u hu => growth.proxy_ready i u (helig.2 u hu)⟩

/-- The left-column height set is nonempty on an eligible proxy. -/
theorem leftHeights_nonempty_of_eligible {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (i : ι) (col : ℝ)
    (hback : (A.test i).workingAnchor - R.backstep + 1 ≤ col)
    (helig : (A.test i).BackstepEligible B.far.threshold)
    (hmargin : 0 < p.val → (A.test i).geometry.commonStart + 1 ≤ col) :
    (leftProxyHeights B i col).Nonempty := by
  have hdom : (((col : ℝ)) : ℂ) ∈ B.domain i :=
    B.full_forward_of_eligible i helig col hback hmargin
  refine ⟨B.x i (((col : ℝ)) : ℂ), (((col : ℝ)) : ℂ),
    subset_closure hdom, ?_, rfl⟩
  simp

/-- The left-column heights are bounded by the proxy comparison scale. -/
theorem leftHeights_bddAbove_of_barrierBound {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (i : ι) (col : ℝ) :
    BddAbove (leftProxyHeights B i col) := by
  refine ⟨B.comparison * (A.test i).path.scale p col, fun v hv => ?_⟩
  obtain ⟨z, hz, hre, rfl⟩ := hv
  have h1 := B.barrier_bound i z hz
  rw [hre] at h1
  exact h1

/-- The left-column height supremum is nonnegative from proxy positivity. -/
theorem leftHeight_nonneg_of_pos {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (i : ι) (col : ℝ)
    (hbdd : BddAbove (leftProxyHeights B i col))
    (hback : (A.test i).workingAnchor - R.backstep + 1 ≤ col)
    (helig : (A.test i).BackstepEligible B.far.threshold)
    (hmargin : 0 < p.val → (A.test i).geometry.commonStart + 1 ≤ col) :
    0 ≤ sSup (leftProxyHeights B i col) := by
  have hdom : (((col : ℝ)) : ℂ) ∈ B.domain i :=
    B.full_forward_of_eligible i helig col hback hmargin
  have hmem : B.x i (((col : ℝ)) : ℂ) ∈ leftProxyHeights B i col :=
    ⟨(((col : ℝ)) : ℂ), subset_closure hdom, by simp, rfl⟩
  have hpos : 0 < B.x i (((col : ℝ)) : ℂ) := B.positive i _ hdom
  exact le_trans hpos.le (le_csSup hbdd hmem)

/-- A real point past the narrowed common start lies in the proxy domain. -/
theorem real_mem_proxy_domain {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (i : ι) {u : ℝ}
    (hu : (B.narrowing i).geometry.commonStart < u) :
    ((u : ℝ) : ℂ) ∈ B.domain i :=
  show ((u : ℝ) : ℂ) ∈ fullCoupledDomain (B.narrowing i).geometry p from
    ⟨true, real_mem_coupled_domain (B.narrowing i).geometry true p u hu⟩

/-- The left-column height set is nonempty at a real column in the proxy domain. -/
theorem leftHeights_nonempty_of_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (i : ι) (col : ℝ)
    (hdom : (((col : ℝ)) : ℂ) ∈ B.domain i) :
    (leftProxyHeights B i col).Nonempty := by
  refine ⟨B.x i (((col : ℝ)) : ℂ), (((col : ℝ)) : ℂ),
    subset_closure hdom, ?_, rfl⟩
  simp

/-- The left-column height supremum is nonnegative at a real column in the
proxy domain. -/
theorem leftHeight_nonneg_of_mem {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (i : ι) (col : ℝ)
    (hbdd : BddAbove (leftProxyHeights B i col))
    (hdom : (((col : ℝ)) : ℂ) ∈ B.domain i) :
    0 ≤ sSup (leftProxyHeights B i col) := by
  have hmem : B.x i (((col : ℝ)) : ℂ) ∈ leftProxyHeights B i col :=
    ⟨(((col : ℝ)) : ℂ), subset_closure hdom, by simp, rfl⟩
  have hpos : 0 < B.x i (((col : ℝ)) : ℂ) := B.positive i _ hdom
  exact le_trans hpos.le (le_csSup hbdd hmem)

/-- A safe column with forward readiness at an arbitrary search start. -/
theorem exists_safeColumn_with_ready_at {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    {B : CoupledProxyFamily G} (growth : CoupledProxyGrowth G B)
    (a' : ℝ) (i : ι)
    (ha' : (A.test i).workingAnchor - R.backstep ≤ a')
    (hstart : (A.test i).geometry.commonStart + growth.backstep ≤ a')
    (hready : ∀ u, a' ≤ u → growth.far.threshold.Ready (A.test i).path u) :
    ∃ col, a' ≤ col ∧ col ≤ a' + R.safeIntervalLength ∧
      (∀ u, col ≤ u → growth.far.threshold.Ready (A.test i).path u) ∧
      (∀ z ∈ closure (B.domain i), z.re = col →
        logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re) := by
  have hread : ∀ u ∈ Set.Icc a' (a' + R.safeIntervalLength),
      growth.far.threshold.Ready (A.test i).path u :=
    fun u hu => hready u hu.1
  obtain ⟨u, hu, hsafe⟩ := growth.safe_columns i a'
    (by simpa only [(A.test i).geometry_backstep] using hstart) hread
  exact ⟨u, hu.1, hu.2, fun v hv => hready v (hu.1.trans hv), hsafe⟩

/-- Full left columns from a placed column and the analytic premises.

The column placement (`max (anchor - backstep) start`, from the shifted
search window, past the narrowed common start, where the proxies contain the
real point) and the width, fit and frontier premises are arranged at
family construction (request refinement for backstep, reanchoring for
farness, contour availability for the clean frontier); everything else is
proved here. Source: 03-separation.tex:799-899. -/
def coupledLeftColumns_of_premises {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    {B : CoupledProxyFamily G} (growth : CoupledProxyGrowth G B)
    (col : ι → ℝ) (start : ι → ℝ)
    (hcol_lo : ∀ i, max ((A.test i).workingAnchor - R.backstep) (start i)
      ≤ col i)
    (hnarrow_col : ∀ i, (B.narrowing i).geometry.commonStart < col i)
    (hstart : ∀ i, (A.test i).geometry.commonStart + growth.backstep ≤ col i)
    (hcol_hi : ∀ i, col i
      ≤ max ((A.test i).workingAnchor - R.backstep) (start i)
        + R.safeIntervalLength)
    (hfit : ∀ i, max ((A.test i).workingAnchor - R.backstep) (start i)
      + R.safeIntervalLength ≤ (A.test i).workingAnchor)
    (hwidth : ∀ i, (A.test i).geometry.constant * Real.log 4
      ≤ (A.test i).workingAnchor
        - max ((A.test i).workingAnchor - R.backstep) (start i)
        - R.safeIntervalLength)
    (hreg : ∀ i (left : ℝ), start i ≤ left →
      DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}))
    (hready : ∀ i (u : ℝ), col i ≤ u →
      growth.far.threshold.Ready (A.test i).path u)
    (hsafe : ∀ i (z : ℂ), z ∈ closure (B.domain i) → z.re = col i →
      logPlusNorm (B.value i z)
        ≤ growth.constant * (B.scale i p z).re)
    (hfront : ∀ i (z : ℂ),
      z ∈ frontier (B.domain i ∩ {w : ℂ | col i < w.re}) →
        z.re = col i ∨ B.x i z = 0) :
    CoupledLeftColumns G B growth where
  column := col
  backstep := fun i => le_trans (le_max_left _ _) (hcol_lo i)
  commonStart_backstep := fun i => by simpa only [(A.test i).geometry_backstep] using hstart i
  before_anchor := fun i => le_trans (hcol_hi i) (hfit i)
  barrier_regular := fun i => hreg i (col i)
    (le_trans (le_max_right _ _) (hcol_lo i))
  reference_backstep := fun i => reference_backstep_of_window i (col i)
    ((A.test i).workingAnchor)
    (by
      obtain ⟨j, _, hz, _⟩ := (B.narrowing i).coupled_subset true
        (real_mem_coupled_domain (B.narrowing i).geometry true p (col i) (hnarrow_col i))
      simpa only [(A.test i).geometry.common_start, Complex.ofReal_re] using hz.1)
    (lt_of_le_of_lt (hcol_hi i) (by
      have hpos : 0 < (A.test i).geometry.constant * Real.log 4 :=
        mul_pos (A.test i).geometry.constant_positive
          (Real.log_pos (by norm_num))
      linarith [hwidth i]))
    (le_trans (hwidth i) (by linarith [hcol_hi i]))
  ready_forward := hready
  safe_growth := hsafe
  heights_bounded := fun i => leftHeights_bddAbove_of_barrierBound B i (col i)
  heights_nonempty := fun i => leftHeights_nonempty_of_mem B i (col i)
    (real_mem_proxy_domain B i (hnarrow_col i))
  height_nonnegative := fun i => leftHeight_nonneg_of_mem B i (col i)
    (leftHeights_bddAbove_of_barrierBound B i (col i))
    (real_mem_proxy_domain B i (hnarrow_col i))
  frontier := hfront

end Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns
