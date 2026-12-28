import Mathlib.Topology.Order.Compact
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ProxyScaleBounds
import Hilbert16.Separation.WeightedDefects
/-!
Arbitrary-order preliminary decay gives a finite real-ray bound for each
weighted coupled value. Compactness controls the initial interval without
requiring continuity of the vanishing error modulus or of the principal
logarithm there. Source: §3, lines 799–806 and 855–886.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual weighted modulus contains the two real exponents with
their original signs. -/
theorem norm_coupledWeightedValue (B : CoupledProxyFamily G)
    (i : ι) (H D : ℝ) (z : ℂ) :
    ‖coupledWeightedValue B i H D z‖ =
      ‖B.value i z‖ * Real.exp (H * B.x i z - D * (B.scale i p z).re) := by
  change ‖B.value i z * coupledGauge B i H D z‖ = _
  rw [norm_mul, norm_coupledGauge]

/-- On admitted real points, preliminary decay still tends to zero
after every fixed nonnegative weight and damping coefficient. All tail
starts and constants here may depend on the weight and the member. -/
theorem preliminary_coupledWeightedValue_real_decay (B : CoupledProxyFamily G)
    (preliminary : PreliminaryCoupledDecay G B) (i : ι) (H D : ℝ)
    (hH : 0 ≤ H) (hD : 0 ≤ D) :
    ∀ ε : ℝ, 0 < ε → ∃ start : ℝ, ∀ u : ℝ, start ≤ u →
      (u : ℂ) ∈ B.domain i → ‖coupledWeightedValue B i H D u‖ ≤ ε := by
  let N := H * B.comparison + 1
  have hN : 0 < N := by
    dsimp only [N]
    nlinarith [B.comparison_positive]
  obtain ⟨M, start, hM, hpreliminary⟩ := preliminary i N hN
  obtain ⟨errorStart, herror⟩ := eventually_atTop.mp
    (B.error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  have hscaleLimit : Tendsto ((A.test i).path.scale p) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((A.test i).geometry.reference_diverges p)
  have hlimit : Tendsto (fun u => (M * Real.exp D) *
      Real.exp (-(A.test i).path.scale p u)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using tendsto_const_nhds.mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hscaleLimit)
  intro ε hε
  obtain ⟨epsilonStart, hεstart⟩ := eventually_atTop.mp
    (hlimit.eventually (gt_mem_nhds hε))
  refine ⟨max start (max errorStart epsilonStart), ?_⟩
  intro u hu hz
  have hstart : start ≤ u := (le_max_left _ _).trans hu
  have herrorStart : errorStart ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hepsilonStart : epsilonStart ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hvalue := hpreliminary u hstart hz
  have hbarrier := mul_le_mul_of_nonneg_left
    (B.barrier_bound i (u : ℂ) (subset_closure hz)) hH
  change H * B.x i u ≤ H * (B.comparison * (A.test i).path.scale p u) at hbarrier
  have hscale := neg_error_lt_proxy_scale_re B le_rfl hz
  simp only [Complex.ofReal_re] at hbarrier hscale
  have hscaleLower : -1 ≤ (B.scale i p (u : ℂ)).re := by
    linarith [herror u herrorStart]
  have hexponent : H * B.x i u - D * (B.scale i p u).re ≤
      H * B.comparison * (A.test i).path.scale p u + D := by
    nlinarith [mul_le_mul_of_nonneg_left hscaleLower hD]
  calc
    ‖coupledWeightedValue B i H D u‖ =
        ‖B.value i u‖ * Real.exp (H * B.x i u - D * (B.scale i p u).re) :=
      norm_coupledWeightedValue B i H D u
    _ ≤ (M * Real.exp (-N * (A.test i).path.scale p u)) *
        Real.exp (H * B.comparison * (A.test i).path.scale p u + D) :=
      mul_le_mul hvalue (Real.exp_le_exp.mpr hexponent) (Real.exp_pos _).le
        (mul_nonneg hM.le (Real.exp_pos _).le)
    _ = (M * Real.exp D) * Real.exp (-(A.test i).path.scale p u) := by
      simp only [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp only [N]
      ring
    _ ≤ ε := (hεstart u hepsilonStart).le

/-- The modulus of the weighted value has a continuous majorant on
the proxy closure in the forward window, even before logarithmic branch avoidance. -/
theorem coupledWeightedValue_le_continuous_majorant (B : CoupledProxyFamily G)
    (i : ι) (H D : ℝ) (hH : 0 ≤ H) (hD : 0 ≤ D) :
    let majorant : ℂ → ℝ := fun z => ‖B.value i z‖ *
      Real.exp (H * B.comparison * (A.test i).path.scale p z.re + D * ‖B.scale i p z‖)
    ContinuousOn majorant (closure (B.domain i) ∩
        {z | (A.test i).workingAnchor - R.backstep ≤ z.re ∧
          B.far.threshold.Ready (A.test i).path z.re}) ∧
      ∀ z ∈ B.domain i, ‖coupledWeightedValue B i H D z‖ ≤ majorant z := by
  dsimp only
  have href : Continuous (fun z : ℂ => (A.test i).path.scale p z.re) :=
    Real.continuous_exp.comp
      (((A.test i).path.referenceLog_smooth p).continuous.comp Complex.continuous_re)
  have hscale := (B.scale_holomorphic i p le_rfl).continuousOn.norm
  refine ⟨(B.value_continuous i).norm.mul
    (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul href.continuousOn).add
        (continuousOn_const.mul (hscale.mono inter_subset_left)))), ?_⟩
  intro z hz
  rw [norm_coupledWeightedValue]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hbarrier := mul_le_mul_of_nonneg_left (B.barrier_bound i z (subset_closure hz)) hH
  change H * B.x i z ≤ H * (B.comparison * (A.test i).path.scale p z.re) at hbarrier
  have hscaleLower : -(B.scale i p z).re ≤ ‖B.scale i p z‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  nlinarith [mul_le_mul_of_nonneg_left hscaleLower hD]

/-- The real-ray bound needed by the first maximum-principle stage is
finite for each fixed weight right of a ready left column in the forward window.
It imposes no uniform preliminary decay constants and no regularity on the
error modulus. -/
theorem exists_coupledWeightedValue_real_bound (B : CoupledProxyFamily G)
    (preliminary : PreliminaryCoupledDecay G B) (i : ι) (left H D : ℝ)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hwleft : (A.test i).workingAnchor - R.backstep ≤ left)
    (hwready : ∀ u, left ≤ u → B.far.threshold.Ready (A.test i).path u) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ u : ℝ, left ≤ u → (u : ℂ) ∈ B.domain i →
      ‖coupledWeightedValue B i H D u‖ ≤ bound := by
  obtain ⟨start, htail⟩ := preliminary_coupledWeightedValue_real_decay B preliminary i H D
    hH hD 1 zero_lt_one
  let majorant : ℂ → ℝ := fun z => ‖B.value i z‖ *
    Real.exp (H * B.comparison * (A.test i).path.scale p z.re + D * ‖B.scale i p z‖)
  obtain ⟨hcontinuous, hmajorant⟩ :=
    coupledWeightedValue_le_continuous_majorant B i H D hH hD
  let compactPart : Set ℂ := Complex.ofReal '' Icc left start ∩ closure (B.domain i)
  have hcompact : IsCompact compactPart :=
    (isCompact_Icc.image Complex.continuous_ofReal).inter_right isClosed_closure
  have hwindow : compactPart ⊆ closure (B.domain i) ∩
      {z : ℂ | (A.test i).workingAnchor - R.backstep ≤ z.re ∧
        B.far.threshold.Ready (A.test i).path z.re} := by
    rintro z ⟨⟨u, hu, rfl⟩, hz⟩
    refine ⟨hz, ?_, ?_⟩
    · rw [Complex.ofReal_re]
      exact hwleft.trans hu.1
    · rw [Complex.ofReal_re]
      exact hwready u hu.1
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image (hcontinuous.mono hwindow)
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro u hleft hz
  by_cases hu : start ≤ u
  · exact (htail u hu hz).trans (le_max_left _ _)
  · have hmem : (u : ℂ) ∈ compactPart :=
      ⟨mem_image_of_mem _ ⟨hleft, (lt_of_not_ge hu).le⟩, subset_closure hz⟩
    exact (hmajorant u hz).trans ((hM (mem_image_of_mem majorant hmem)).trans (le_max_right _ _))

/-- The same finite bound applies to the complete real locus of the
cut domain in the forward window, in the form consumed by the two-stage
maximum principle. -/
theorem exists_coupledWeightedValue_real_locus_bound (B : CoupledProxyFamily G)
    (preliminary : PreliminaryCoupledDecay G B) (i : ι) (left H D : ℝ)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hwleft : (A.test i).workingAnchor - R.backstep ≤ left)
    (hwready : ∀ u, left ≤ u → B.far.threshold.Ready (A.test i).path u) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ z ∈ B.domain i ∩ {w : ℂ | left < w.re},
      z.im = 0 → ‖coupledWeightedValue B i H D z‖ ≤ bound := by
  obtain ⟨bound, hbound, hreal⟩ := exists_coupledWeightedValue_real_bound B preliminary i
    left H D hH hD hwleft hwready
  refine ⟨bound, hbound, ?_⟩
  intro z hz him
  have heq : (z.re : ℂ) = z := by
    apply Complex.ext <;> simp [him]
  have hzreal : (z.re : ℂ) ∈ B.domain i := heq.symm ▸ hz.1
  simpa only [heq] using hreal z.re hz.2.le hzreal

end Hilbert16.Separation

#print axioms Hilbert16.Separation.norm_coupledWeightedValue
#print axioms Hilbert16.Separation.preliminary_coupledWeightedValue_real_decay
#print axioms Hilbert16.Separation.coupledWeightedValue_le_continuous_majorant
#print axioms Hilbert16.Separation.exists_coupledWeightedValue_real_bound
#print axioms Hilbert16.Separation.exists_coupledWeightedValue_real_locus_bound
