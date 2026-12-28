import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.BelowGoodRatio
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.BelowGoodTail
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffFringe
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffLeading
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffLog
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.GoodPhase
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SourceGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Source Costs1

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- An inward point in an original band retains the leading side buffer
in its dependent logarithm, independently of any source enumeration. -/
theorem dependent_log_ge_owning_buffer_inputs (input_leading_buffer : ∀ i (r child : Fin m), r ∉ Set.range F.freeNode → r < child →
    0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
    2 * (1 + ∑ l, |F.coefficient r l|) ≤
      (A.test i).geometry.sideWeight * F.coefficient r child)
    {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hside : signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re)
    (him : |z.im| ≤ 1) (hr : r ∉ Set.range F.freeNode) (hrj : r < j)
    (hpositive : 0 < F.coefficient r j)
    (hbefore : ∀ l, l < j → F.coefficient r l = 0) :
    F.coefficient r j *
        ((A.test i).path.scale j z.re /
          ((A.test i).geometry.constant * Real.rpow
            ((A.test i).path.referenceLog j z.re)
            ((A.test i).geometry.sidePower + 1))) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  classical
  let geometry := (A.test i).geometry
  let x : Fin m → ℝ := fun l => ((geometry.determination sign j).scale l z).re
  have hx (l : Fin m) (hjl : j ≤ l) : 0 ≤ x l := by
    have hbuf := geometry.retained_buffer sign j l z hjl hz
    have hf := geometry.reference_positive sign j l z.re hz.1
    have hnonneg : 0 ≤ (A.test i).path.scale l z.re /
        (1 + (A.test i).path.referenceLog l z.re) ^ geometry.bufferPower :=
      div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    exact hnonneg.trans hbuf
  have hweight := input_leading_buffer i r j hr hrj hpositive hbefore
  have hlater (l : Fin m) (_hjl : j < l) :
      -(F.coefficient r j * geometry.sideWeight) ≤ F.coefficient r l := by
    have hsum : |F.coefficient r l| ≤ ∑ t, |F.coefficient r t| :=
      Finset.single_le_sum (fun t _ => abs_nonneg (F.coefficient r t)) (Finset.mem_univ l)
    have htotal : 0 ≤ ∑ t, |F.coefficient r t| := Finset.sum_nonneg fun t _ => abs_nonneg _
    have hneg := neg_abs_le (F.coefficient r l)
    dsimp only [geometry] at *
    nlinarith
  have hsum := affine_sum_ge_inward_buffer (F.coefficient r) x j hpositive.le hbefore
    (fun l hl => hx l hl.le) hlater (geometry.inward_buffer sign j z hz hside)
  have hbackground := controlled_background_norm_le A (r := r) hz him
  have hbound : -((R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
      ((geometry.determination sign j).background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [dependent_real_equation (A.test i).geometry hz hr]
  change _ ≤ ∑ l, F.coefficient r l * x l +
    ((geometry.determination sign j).background z r).re
  linarith

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Fixed positive contour parameters have a positive common lower bound,
independent of every member of the controlled family. -/
theorem exists_common_epsilon_lower_inputs (input_epsilon : Fin m → ℝ)
    (input_epsilon_positive : ∀ j, 0 < input_epsilon j)
    (input_epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = input_epsilon j) :
    ∃ e : ℝ, 0 < e ∧ ∀ i j, e ≤ (A.test i).geometry.epsilon j := by
  classical
  by_cases hm : Nonempty (Fin m)
  · let p : Fin m := Classical.choice hm
    let S := ∑ j, (input_epsilon j)⁻¹
    have hterm (j : Fin m) : (input_epsilon j)⁻¹ ≤ S :=
      Finset.single_le_sum (fun l _ => (inv_pos.mpr (input_epsilon_positive l)).le) (Finset.mem_univ j)
    have hS : 0 < S := (inv_pos.mpr (input_epsilon_positive p)).trans_le (hterm p)
    refine ⟨S⁻¹, inv_pos.mpr hS, ?_⟩
    intro i j
    rw [input_epsilon_fixed]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (input_epsilon_positive j)) (hterm j)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro i j
    exact (hm ⟨j⟩).elim

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every prescribed later real-part tail tolerance holds below good on
one permitted common threshold, retaining the error and height controls. -/
theorem exists_belowGood_tail_threshold_inputs (G : CoupledFamily A E p ell)
    (input_far : CoupledFarThreshold G)
    (input_polylogPower : ℕ)
    (input_polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ input_polylogPower)
    (input_epsilon : Fin m → ℝ)
    (input_epsilon_positive : ∀ j, 0 < input_epsilon j)
    (input_epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = input_epsilon j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        (A.test i).geometry.error.value u ≤ 1 / 2 ∧
        ∀ sign j (z : ℂ), z.re = u → z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1) ∧
      ∀ i sign (j child l : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain → far.threshold.Ready (A.test i).path z.re →
        j ≤ child → child < l → 0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
        (((A.test i).geometry.determination sign j).scale l z).re ≤
          δ * (((A.test i).geometry.determination sign j).scale child z).re := by
  obtain ⟨e, he, hepsilon⟩ := (exists_common_epsilon_lower_inputs (input_epsilon := input_epsilon) (input_epsilon_positive := input_epsilon_positive) (input_epsilon_fixed := input_epsilon_fixed))
  let K := 2 * A.commonBound / e
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) A.commonBound_positive.le) he.le
  obtain ⟨T, hT1, hT⟩ := exists_exp_gap_polynomial_small
    A.commonBound K input_polylogPower A.commonBound_positive hK hδ
  obtain ⟨base, hbase, hcontrol⟩ := exists_coupled_threshold_error_and_height input_far
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let far := enlargeCoupledFarThreshold base T
  refine ⟨far, (fun i u h => hbase i u (raiseComparisonThreshold_ready_base h)),
    (fun i u h hstart => hcontrol i u (raiseComparisonThreshold_ready_base h) hstart), ?_⟩
  intro i sign j child l z hz hready hjchild hchildl hheight hgood
  let P := (A.test i).path
  let geometry := (A.test i).geometry
  let g := P.referenceLog child z.re - P.referenceLog l z.re
  let r := P.rate child z.re - P.rate l z.re
  obtain ⟨t, ht, hexpr⟩ := A.gap_comparisons child l hchildl
  have hgap := raiseComparisonThreshold_level hready ht
  rw [hexpr] at hgap
  change T ≤ P.referenceLog child z.re + -1 * P.referenceLog l z.re at hgap
  have hg : T ≤ g := by dsimp only [g]; linarith
  have hg1 : 1 ≤ g := hT1.trans hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  have hlog := Real.log_nonneg hg1
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log g by linarith) (input_polylog_bound i)
  have hrate := (geometry.real_gap_bounds sign j child l z.re hz.1 hchildl).2
  have hrate' : r ≤ A.commonBound * g * (1 + Real.log g) ^ input_polylogPower := by
    calc
      _ ≤ geometry.constant * g * (1 + Real.log g) ^ geometry.polylogPower := hrate
      _ ≤ A.commonBound * g * (1 + Real.log g) ^ geometry.polylogPower :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (A.geometry_bound i) hg0)
          (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hg0)
  have hscalar := hT g r hg hrate'
  have hr : 0 ≤ r := sub_nonneg.mpr (geometry.real_rate_order sign j child l z.re hz.1 hchildl).le
  have heps : e ≤ geometry.epsilon j := hepsilon i j
  have hfactor : 2 * geometry.constant / geometry.epsilon j ≤ K := by
    calc
      _ ≤ 2 * A.commonBound / geometry.epsilon j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (A.geometry_bound i) (by norm_num))
          (geometry.epsilon_positive j).le
      _ ≤ K := div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) A.commonBound_positive.le) he heps
  obtain ⟨herror, _⟩ := hcontrol i z.re (raiseComparisonThreshold_ready_base hready)
    ((A.test i).geometry.commonStart_lt_of_mem_room hz)
  have herror1 : geometry.error.value z.re < 1 := lt_of_le_of_lt herror (by norm_num)
  have hraw := realPart_le_mul_gap_factor_of_below geometry hz hjchild hchildl hheight hgood herror1
  have hcost : Real.exp (-g + 2 * geometry.error.value z.re) *
      (1 + (2 * geometry.constant / geometry.epsilon j) * r) ≤ δ := by
    calc
      _ ≤ Real.exp (-g + 2) * (1 + K * r) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor hr))
          (add_nonneg zero_le_one (mul_nonneg
            (div_nonneg (mul_nonneg (by norm_num) geometry.constant_positive.le)
              (geometry.epsilon_positive j).le) hr)) (Real.exp_pos _).le
      _ ≤ δ := hscalar
  have hretained := geometry.retained_buffer sign j child z hjchild hz
  have hf := geometry.reference_positive sign j child z.re hz.1
  have hx : 0 ≤ ((geometry.determination sign j).scale child z).re :=
    (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans hretained
  exact hraw.trans (mul_le_mul_of_nonneg_right hcost hx)

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One common permitted threshold bounds every dependent cutoff logarithm
at inward points of an original band, without a source-support premise. -/
theorem exists_inward_cutoff_log_threshold_inputs (G : CoupledFamily A E p ell)
    (input_far : CoupledFarThreshold G)
    (input_polylogPower : ℕ)
    (input_bufferPower : ℕ)
    (input_polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ input_polylogPower)
    (input_buffer_bound : ∀ i, (A.test i).geometry.bufferPower ≤ input_bufferPower)
    (input_leading_buffer : ∀ i (r child : Fin m), r ∉ Set.range F.freeNode → r < child →
    0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
    2 * (1 + ∑ l, |F.coefficient r l|) ≤
      (A.test i).geometry.sideWeight * F.coefficient r child)
    (input_epsilon : Fin m → ℝ)
    (input_epsilon_positive : ∀ j, 0 < input_epsilon j)
    (input_epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = input_epsilon j) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      (∀ i u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        (A.test i).geometry.error.value u ≤ 1 / 2 ∧
        ∀ sign j (z : ℂ), z.re = u → z ∈ ((A.test i).geometry.room sign j).domain → |z.im| ≤ 1) ∧
      ∀ i sign (j r child : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
        far.threshold.Ready (A.test i).path z.re → r ∉ Set.range F.freeNode →
        r < j → j ≤ child →
        0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
        (F.coefficient r child * (A.test i).path.scale child z.re) /
            (2 * (A.commonBound + 1) *
              (1 + (A.test i).path.referenceLog child z.re) ^ (input_bufferPower + 5)) -
          (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
          (((A.test i).geometry.determination sign j).logarithm r z).re := by
  obtain ⟨δ, hδ, hcoeff⟩ := exists_coefficient_tail_tolerance F.coefficient
  obtain ⟨base, hbase, _, htail⟩ := (exists_belowGood_tail_threshold_inputs G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_polylog_bound := input_polylog_bound) (input_epsilon := input_epsilon) (input_epsilon_positive := input_epsilon_positive) (input_epsilon_fixed := input_epsilon_fixed))  hδ
  obtain ⟨far, hfar, hcontrol⟩ := exists_coupled_threshold_error_and_height base
    (lt_min hδ (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨far, (fun i u h => hbase i u (hfar i u h)), ?_, ?_⟩
  · intro i u h hstart
    obtain ⟨herr, hheight⟩ := hcontrol i u h hstart
    exact ⟨herr.trans (min_le_right _ _), hheight⟩
  · intro i sign j r child z hband hside hready hr hrj hjchild hpositive hbefore
    let geometry := (A.test i).geometry
    obtain ⟨herror, hheight⟩ := hcontrol i z.re hready
      ((A.test i).geometry.commonStart_lt_of_mem_room hband)
    have him := hheight sign j z rfl hband
    have hf := geometry.reference_positive sign j child z.re hband.1
    have hnormalize := common_buffer_le_later hpositive.le (zero_lt_one.trans hf).le
      A.commonBound_positive (input_buffer_bound i)
    rcases lt_or_eq_of_le hjchild with hjchild | rfl
    · have hlog : F.coefficient r child / 2 *
          ((A.test i).path.scale child z.re /
            (1 + (A.test i).path.referenceLog child z.re) ^ geometry.bufferPower) -
          (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
          ((geometry.determination sign j).logarithm r z).re := by
        by_cases hfringe : (geometry.room sign j).good z.re -
            (geometry.room sign j).collarWidth z.re < signedHeight sign z
        · have hs : z ∈ (geometry.room sign j).fringe := ⟨hband, hfringe, hside⟩
          apply cutoff_log_ge_later_fringe hs him hr hjchild hpositive hbefore
          exact (mul_le_mul_of_nonneg_right (herror.trans (min_le_left _ _))
            (Finset.sum_nonneg fun l _ => abs_nonneg (F.coefficient r l))).trans
              (hcoeff r child hpositive)
        · have hcollar := (geometry.room sign j).collar_positive z.re hband.1
          have hbelow : signedHeight sign z ≤ (geometry.room sign j).good z.re := by
            have hlt := le_of_not_gt hfringe
            linarith
          have hnonroot : 0 < j.val := by have := r.isLt; change r.val < j.val at hrj; omega
          have hpositiveheight := signedHeight_positive_of_nonroot geometry hnonroot hband
          apply dependent_log_ge_half_buffer_of_tail A hband him hr hjchild.le hpositive hbefore hδ.le
            (hcoeff r child hpositive)
          intro l hchildl
          exact htail i sign j child l z hband (hfar i z.re hready) hjchild.le hchildl
            hpositiveheight.le hbelow
      exact (sub_le_sub_right hnormalize _).trans hlog
    · have hown := (dependent_log_ge_owning_buffer_inputs (input_leading_buffer := input_leading_buffer))  hband hside him hr hrj hpositive hbefore
      have hnormalized := common_buffer_le_owning input_bufferPower hpositive.le hf.le
        geometry.constant_positive A.commonBound_positive (A.geometry_bound i) geometry.sidePower_upper
      exact (sub_le_sub_right hnormalized _).trans hown

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
