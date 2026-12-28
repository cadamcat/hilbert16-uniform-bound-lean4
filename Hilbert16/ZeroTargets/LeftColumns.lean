import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FixedCutRegularity
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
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
import Hilbert16.ZeroTargets.SafeColumn
/-
Zero subtrees: left-column forward readiness from eligible anchors.

Mathematical names only. A backstep-eligible anchor carries readiness on
the whole ray beginning one spare unit before the backstep start, so every
column inside the backstep window inherits forward readiness. Source:
03-separation.tex:91-112,321-433.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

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

#print axioms ready_forward_of_eligible

/-- A backstep column with safe growth and forward readiness, from eligibility. -/
theorem exists_safeColumn_with_ready {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    {B : CoupledProxyFamily G} (growth : CoupledProxyGrowth G B)
    (hlen : R.safeIntervalLength ≤ R.backstep)
    (helig : ∀ i, (A.test i).BackstepEligible growth.far.threshold) (i : ι)
    (hstart : (A.test i).workingAnchor - R.backstep + growth.backstep ≤
      (A.test i).workingAnchor - R.backstep) :
    ∃ col, (A.test i).workingAnchor - R.backstep ≤ col ∧
      col ≤ (A.test i).workingAnchor ∧
      (∀ u, col ≤ u → growth.far.threshold.Ready (A.test i).path u) ∧
      (∀ z ∈ closure (B.domain i), z.re = col →
        logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re) := by
  have hread : ∀ u ∈ Set.Icc ((A.test i).workingAnchor - R.backstep)
      ((A.test i).workingAnchor - R.backstep + R.safeIntervalLength),
      growth.far.threshold.Ready (A.test i).path u := by
    intro u hu
    have hu_lo : (A.test i).workingAnchor - R.backstep ≤ u :=
      (Set.mem_Icc.mp hu).1
    exact (helig i).2 u (by linarith)
  obtain ⟨u, hu1, hu2, hsafe⟩ := safe_column_in_backstep_window growth i hlen hstart hread
  exact ⟨u, hu1, hu2, ready_forward_of_eligible growth i u hu1 (helig i), hsafe⟩

#print axioms exists_safeColumn_with_ready

/-- Every proxy cut far enough to the right carries barrier regularity. -/
theorem farColumn_barrier_regular {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (i : ι) :
    ∃ start : ℝ, ∀ col : ℝ, start ≤ col →
      DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | col < w.re}) :=
  proxy_barrier_cut_regularity_nonvacuity B i

#print axioms farColumn_barrier_regular

/-- The factor-four backstep bound from a lower rate bound with any constant.

A lower rate bound `referenceLog ≤ c * rate` after the common start makes the
reference logarithm grow at least exponentially with rate `1 / c`, so over a
window of width `c * log 4` it quadruples. The constant may be one fixed before
the family: the rate constant of the certified families of a datum
(`SelectedHistoryFamily.rate`, PacketData.lean:1289, at
`UniformForwardAnchorProduction.rateConstant`, PacketData.lean:2066), the common
lower bound `f_p' ≥ c f_p` of the source with `c = 1/2` for the constructed paths.
Source: 03-separation.tex:461–482,807-817,1380–1386; 02-flags.tex:366-407,501–508. -/
theorem reference_backstep_of_rate {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {p : Fin m}
    (i : ι) (col anchor c : ℝ) (hC : 0 < c)
    (hrate₀ : ∀ u : ℝ, (A.test i).geometry.commonStart < u →
      (A.test i).path.referenceLog p u ≤ c * (A.test i).path.rate p u)
    (hstart : (A.test i).geometry.commonStart < col)
    (hcol : col < anchor)
    (hwidth : c * Real.log 4 ≤ anchor - col) :
    4 * (A.test i).path.referenceLog p col
      ≤ (A.test i).path.referenceLog p anchor := by
  have hpos' : ∀ u ∈ Set.Icc col anchor,
      (0 : ℝ) < (A.test i).path.referenceLog p u := by
    intro u hu
    have hlt : ((A.test i).geometry.room true p).start < u := by
      rw [(A.test i).geometry.common_start]
      exact lt_of_lt_of_le hstart hu.1
    exact lt_trans zero_lt_one
      ((A.test i).geometry.reference_positive true p p u hlt)
  have hrate : ∀ u : ℝ, col < u →
      (A.test i).path.referenceLog p u / c
        ≤ (A.test i).path.rate p u := by
    intro u hu
    rw [div_le_iff₀ hC, mul_comm]
    exact hrate₀ u (lt_trans hstart hu)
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
  have hlb : c⁻¹
      ≤ deriv (fun u => Real.log ((A.test i).path.referenceLog p u)) ξ := by
    rw [hderξ]
    have hr := hrate ξ hξ.1
    have heq : c⁻¹
        = ((A.test i).path.referenceLog p ξ)⁻¹ *
          ((A.test i).path.referenceLog p ξ / c) := by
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
        = c⁻¹ *
          (c * Real.log 4) := by
      rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
    rw [heq]
    calc c⁻¹ * (c * Real.log 4)
        ≤ c⁻¹ * (anchor - col) :=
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

#print axioms reference_backstep_of_rate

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
  refine reference_backstep_of_rate i col anchor _ hC (fun u hu => ?_) hstart hcol hwidth
  have hroom : ((A.test i).geometry.room true p).start < u := by
    rw [(A.test i).geometry.common_start]
    exact hu
  have h := ((A.test i).geometry.real_rate_bounds true p p u hroom).1
  rw [div_le_iff₀ hC, mul_comm] at h
  exact h

#print axioms reference_backstep_of_window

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

#print axioms backstepEligible_of_growthEligible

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

#print axioms leftHeights_nonempty_of_eligible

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

#print axioms leftHeights_bddAbove_of_barrierBound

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

#print axioms leftHeight_nonneg_of_pos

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
theorem exists_safeColumn_of_ready_ray {Tag : Type} {m n k : ℕ}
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
  obtain ⟨u, hu, hsafe⟩ := growth.safe_columns i a'
    (by simpa only [(A.test i).geometry_backstep] using hstart) (fun v hv => hready v hv.1)
  exact ⟨u, hu.1, hu.2, fun v hv => hready v (hu.1.trans hv), hsafe⟩

/-- A safe column with forward readiness at an arbitrary search start. -/
theorem exists_safeColumn_with_ready_at {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    {B : CoupledProxyFamily G} (growth : CoupledProxyGrowth G B)
    (a' : ℝ) (i : ι)
    (ha' : (A.test i).workingAnchor - R.backstep ≤ a')
    (hstart : (A.test i).workingAnchor - R.backstep + growth.backstep ≤ a')
    (helig : (A.test i).BackstepEligible growth.far.threshold) :
    ∃ col, a' ≤ col ∧ col ≤ a' + R.safeIntervalLength ∧
      (∀ u, col ≤ u → growth.far.threshold.Ready (A.test i).path u) ∧
      (∀ z ∈ closure (B.domain i), z.re = col →
        logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re) := by
  exact exists_safeColumn_of_ready_ray growth a' i ha'
    (by rw [(A.test i).geometry_backstep]; exact hstart)
    (ready_forward_of_eligible growth i a' ha' helig)

#print axioms exists_safeColumn_with_ready_at

/-- Full left columns from a placed column, the analytic premises and a lower rate bound with constant `c i`.

The column placement (`max (anchor - backstep) start`, from the shifted
search window, past the narrowed common start, where the proxies contain the
real point) and the width, fit and frontier premises are arranged at
family construction (request refinement for backstep, reanchoring for
farness, contour availability for the clean frontier); everything else is
proved here. Source: 03-separation.tex:799-899. -/
def coupledLeftColumns_of_rate_premises {Tag : Type} {m n k : ℕ}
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
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (hrate : ∀ i (u : ℝ), (A.test i).geometry.commonStart < u →
      (A.test i).path.referenceLog p u ≤ c i * (A.test i).path.rate p u)
    (hwidth : ∀ i, c i * Real.log 4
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
  reference_backstep := fun i => reference_backstep_of_rate i (col i)
    ((A.test i).workingAnchor) (c i) (hc i) (hrate i)
    (by
      obtain ⟨j, _, hz, _⟩ := (B.narrowing i).coupled_subset true
        (real_mem_coupled_domain (B.narrowing i).geometry true p (col i) (hnarrow_col i))
      simpa only [(A.test i).geometry.common_start, Complex.ofReal_re] using hz.1)
    (lt_of_le_of_lt (hcol_hi i) (by
      have hpos : 0 < c i * Real.log 4 :=
        mul_pos (hc i) (Real.log_pos (by norm_num))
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

#print axioms coupledLeftColumns_of_rate_premises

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
    CoupledLeftColumns G B growth :=
  coupledLeftColumns_of_rate_premises growth col start hcol_lo hnarrow_col hstart hcol_hi hfit
    (fun i => (A.test i).geometry.constant) (fun i => (A.test i).geometry.constant_positive)
    (fun i u hu => by
      have hroom : ((A.test i).geometry.room true p).start < u := by
        rw [(A.test i).geometry.common_start]
        exact hu
      have h := ((A.test i).geometry.real_rate_bounds true p p u hroom).1
      rw [div_le_iff₀ (A.test i).geometry.constant_positive, mul_comm] at h
      exact h)
    hwidth hreg hready hsafe hfront

#print axioms coupledLeftColumns_of_premises

/-- Arranged per-child data discharging every column premise.

The column placement, eligibility, regularity, fit, width and frontier
inputs are arranged at family construction (request refinement, far
anchors, contour availability); readiness, growth and the height fields
are derived inside the capstone. -/
structure ArrangedLeftData {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    {G : CoupledFamily A E p ell} {B : CoupledProxyFamily G}
    (growth : CoupledProxyGrowth G B) where
  col : ι → ℝ
  start : ι → ℝ
  helig : ∀ i, (A.test i).BackstepEligible growth.far.threshold
  hcol_lo : ∀ i, max ((A.test i).workingAnchor - R.backstep) (start i)
    ≤ col i
  hnarrow_col : ∀ i, (B.narrowing i).geometry.commonStart < col i
  hstart : ∀ i, (A.test i).workingAnchor - R.backstep + growth.backstep ≤ col i
  hcol_hi : ∀ i, col i
    ≤ max ((A.test i).workingAnchor - R.backstep) (start i)
      + R.safeIntervalLength
  hfit : ∀ i, max ((A.test i).workingAnchor - R.backstep) (start i)
    + R.safeIntervalLength ≤ (A.test i).workingAnchor
  hwidth : ∀ i, (A.test i).geometry.constant * Real.log 4
    ≤ (A.test i).workingAnchor
      - max ((A.test i).workingAnchor - R.backstep) (start i)
      - R.safeIntervalLength
  hreg : ∀ i (left : ℝ), start i ≤ left →
    DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re})
  hready : ∀ i (u : ℝ), col i ≤ u →
    growth.far.threshold.Ready (A.test i).path u
  hsafe : ∀ i (z : ℂ), z ∈ closure (B.domain i) → z.re = col i →
    logPlusNorm (B.value i z)
      ≤ growth.constant * (B.scale i p z).re
  hfront : ∀ i (z : ℂ),
    z ∈ frontier (B.domain i ∩ {w : ℂ | col i < w.re}) →
      z.re = col i ∨ B.x i z = 0

/-- Full left columns from arranged per-child data. -/
def coupledLeftColumns_of_arranged {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    {G : CoupledFamily A E p ell} {B : CoupledProxyFamily G}
    {growth : CoupledProxyGrowth G B} (d : ArrangedLeftData growth) (hp : 0 < p.val) :
    CoupledLeftColumns G B growth := by
  exact coupledLeftColumns_of_premises growth d.col d.start d.hcol_lo d.hnarrow_col
    (fun i => by rw [(A.test i).geometry_backstep]; exact d.hstart i)
    d.hcol_hi d.hfit d.hwidth d.hreg d.hready d.hsafe d.hfront

#print axioms coupledLeftColumns_of_arranged

/-- A placed column with readiness and growth from eligibility alone.

The search starts at `max (anchor - backstep) start`, so the column lands
past the regularity start while the eligibility supplies the window
readiness. The fit, width, regularity and frontier inputs stay with the
caller (refinement, reanchoring, contour availability). -/
theorem placedColumn_of_helig {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    {G : CoupledFamily A E p ell} {B : CoupledProxyFamily G}
    (growth : CoupledProxyGrowth G B) (start : ι → ℝ)
    (helig : ∀ i, (A.test i).BackstepEligible growth.far.threshold)
    (hstart : ∀ i, (A.test i).workingAnchor - R.backstep + growth.backstep ≤
      max ((A.test i).workingAnchor - R.backstep) (start i)) :
    ∃ col : ι → ℝ,
      (∀ i, max ((A.test i).workingAnchor - R.backstep) (start i) ≤ col i)
      ∧ (∀ i, col i ≤ max ((A.test i).workingAnchor - R.backstep) (start i)
        + R.safeIntervalLength)
      ∧ (∀ i (u : ℝ), col i ≤ u →
        growth.far.threshold.Ready (A.test i).path u)
      ∧ (∀ i (z : ℂ), z ∈ closure (B.domain i) → z.re = col i →
        logPlusNorm (B.value i z)
          ≤ growth.constant * (B.scale i p z).re) := by
  have hcol : ∀ i, ∃ col,
      max ((A.test i).workingAnchor - R.backstep) (start i) ≤ col ∧
        col ≤ max ((A.test i).workingAnchor - R.backstep) (start i)
          + R.safeIntervalLength
      ∧ (∀ u, col ≤ u → growth.far.threshold.Ready (A.test i).path u)
      ∧ (∀ z ∈ closure (B.domain i), z.re = col →
        logPlusNorm (B.value i z)
          ≤ growth.constant * (B.scale i p z).re) := fun i =>
    exists_safeColumn_with_ready_at growth
      (max ((A.test i).workingAnchor - R.backstep) (start i)) i
      (le_max_left _ _) (hstart i) (helig i)
  choose col hcol' using hcol
  exact ⟨col, fun i => (hcol' i).1, fun i => (hcol' i).2.1,
    fun i u hu => (hcol' i).2.2.1 u hu,
    fun i z hz hre => (hcol' i).2.2.2 z hz hre⟩

#print axioms placedColumn_of_helig

end Hilbert16.ZeroTargets
