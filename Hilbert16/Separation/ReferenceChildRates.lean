import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.FirstChildRealTaylor
import Hilbert16.Separation.FringeLeftHeights
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SecondaryCosine
/-!
The leading exponential controls its dependent real reference value.
Its child's rate is therefore bounded by a fixed polynomial in the
logarithm of the parent reference value. This retains the individual
child rate in the small-reference Taylor calculation of §3, lines 988–997.
-/

open Set Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A common logarithm and gap floor absorbs the signed tail and bounded
reference background, for every positive leading child. -/
theorem exists_dependent_leading_value_threshold (base : CoupledFarThreshold G) :
    ∃ c : ℝ, 0 < c ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r child : Fin m) (u : ℝ),
        (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        r ∉ Set.range F.freeNode → 0 < F.coefficient r child →
        (∀ l, l < child → F.coefficient r l = 0) →
        c * Real.exp ((A.test i).path.referenceLog child u) ≤
          (A.test i).path.referenceLog r u := by
  classical
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨δ, hδ, htolerance⟩ := exists_coefficient_tail_tolerance F.coefficient
  let level := max 1 (max (-Real.log δ) (Real.log (4 * A.commonBound / a)))
  let far := enlargeCoupledFarThreshold base level
  refine ⟨a / 4, by positivity, far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i r child u hu hready hr hpositive hbefore
  let P := (A.test i).path
  have hlog : Real.log (4 * A.commonBound / a) ≤ P.referenceLog child u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans h
  have hgap (l : Fin m) (hl : child < l) : -Real.log δ ≤
      P.referenceLog child u - P.referenceLog l u := by
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons child l hl
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    have hlevel : -Real.log δ ≤ level := (le_max_left _ _).trans (le_max_right _ _)
    linarith only [h, hlevel]
  have htail (l : Fin m) (hl : child < l) : P.scale l u ≤ δ * P.scale child u := by
    calc
      _ ≤ Real.exp (Real.log δ + P.referenceLog child u) :=
        Real.exp_le_exp.mpr (by linarith only [hgap l hl])
      _ = _ := by rw [Real.exp_add, Real.exp_log hδ]; rfl
  have hsum := affine_sum_ge_half_leading (F.coefficient r) (fun l => P.scale l u)
    child hδ.le hbefore (fun l _ => (Real.exp_pos _).le) htail
    (htolerance r child hpositive)
  have hbackground := controlled_referenceBackground_abs_le A i true r r hu
  have hpay : A.commonBound ≤ a / 4 * Real.exp (P.referenceLog child u) := by
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (div_pos (mul_pos (by norm_num) A.commonBound_positive) ha)] at hexp
    have h := (div_le_iff₀ ha).mp hexp
    linarith only [h]
  have hleading := mul_le_mul_of_nonneg_right (hcoeff r child hpositive)
    (Real.exp_pos (P.referenceLog child u)).le
  have heq := P.dependent_agreement r u ((A.test i).geometry.path_start.trans_lt hu) hr
  change P.referenceLog r u = (∑ l, F.coefficient r l * P.scale l u) +
    P.referenceBackground u r at heq
  simp only [FreePath.scale] at hsum heq
  obtain ⟨hbg, _⟩ := abs_le.mp hbackground
  linarith only [hsum, hleading, heq, hbg, hpay]

/-- Exponential leading-value control converts the child's individual
rate estimate into a fixed power of the logarithm of the parent value. -/
theorem child_rate_le_log_parent_of_exp_bound (Q : CoupledQuantitativeControl G)
    {i : ι} {r child : Fin m} {u c : ℝ}
    (hu : (A.test i).geometry.commonStart < u) (hc : 0 < c)
    (hchild : 1 ≤ (A.test i).path.referenceLog child u)
    (hparent : 1 ≤ (A.test i).path.referenceLog r u)
    (hleading : c * Real.exp ((A.test i).path.referenceLog child u) ≤
      (A.test i).path.referenceLog r u) :
    (A.test i).path.rate child u ≤
      (A.commonBound * (1 + |Real.log c|) ^ (Q.polylogPower + 1)) *
        (1 + Real.log ((A.test i).path.referenceLog r u)) ^ (Q.polylogPower + 1) := by
  let P := (A.test i).path
  let x := P.referenceLog child u
  let y := 1 + Real.log (P.referenceLog r u)
  let d := 1 + |Real.log c|
  have hx : 0 < x := zero_lt_one.trans_le hchild
  have hy : 1 ≤ y := by dsimp only [y]; linarith only [Real.log_nonneg hparent]
  have hd : 0 < d := by dsimp only [d]; positivity
  have hlog := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hleading
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog
  have hxy : x ≤ d * y := by
    have hnonneg := mul_nonneg (abs_nonneg (Real.log c)) (sub_nonneg.mpr hy)
    dsimp only [x, d, y] at *
    linarith only [hlog, neg_abs_le (Real.log c), hnonneg]
  have hlogx : 1 + Real.log x ≤ x := by
    linarith only [Real.log_le_sub_one_of_pos hx]
  have hpow := pow_le_pow_left₀
    (show 0 ≤ 1 + Real.log x by linarith only [Real.log_nonneg hchild]) hlogx Q.polylogPower
  calc
    _ ≤ A.commonBound * x * (1 + Real.log x) ^ Q.polylogPower :=
      rate_le_common_polylog Q child hu hchild
    _ ≤ A.commonBound * x * x ^ Q.polylogPower :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hx.le)
    _ = A.commonBound * x ^ (Q.polylogPower + 1) := by rw [pow_succ]; ring
    _ ≤ A.commonBound * (d * y) ^ (Q.polylogPower + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy _) A.commonBound_positive.le
    _ = _ := by rw [mul_pow]; ring

/-- One permitted threshold gives logarithmic child-rate bounds for all
dependent nodes, while preserving arbitrary existing readiness. -/
theorem exists_dependent_child_log_rate_threshold (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) :
    ∃ D : ℝ, 0 < D ∧ ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r child : Fin m) (u : ℝ),
        (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        r ∉ Set.range F.freeNode → 0 < F.coefficient r child →
        (∀ l, l < child → F.coefficient r l = 0) →
        (A.test i).path.rate child u ≤
          D * (1 + Real.log ((A.test i).path.referenceLog r u)) ^ (Q.polylogPower + 1) := by
  obtain ⟨c, hc, values, hbase, hvalues⟩ := exists_dependent_leading_value_threshold base
  let D := A.commonBound * (1 + |Real.log c|) ^ (Q.polylogPower + 1)
  let far := enlargeCoupledFarThreshold values 1
  have hD : 0 < D := mul_pos A.commonBound_positive (pow_pos (by positivity) _)
  refine ⟨D, hD, far,
    fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i r child u hu hready hr hpositive hbefore
  have hfloor (l : Fin m) : 1 ≤ (A.test i).path.referenceLog l u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons l
    have h := raiseComparisonThreshold_level hready he
    rwa [hexpr] at h
  exact child_rate_le_log_parent_of_exp_bound Q hu hc (hfloor child) (hfloor r)
    (hvalues i r child u hu (raiseComparisonThreshold_ready_base hready) hr hpositive hbefore)

/-- In the small-reference regime the same child rate is bounded by a
polynomial in the logarithm of the preceding reference value. -/
theorem child_rate_le_log_comparison_of_three_halves
    {N : ℕ} {rate F T D : ℝ} (hF : 1 ≤ F) (hT : 1 ≤ T) (hD : 0 ≤ D)
    (hrate : rate ≤ D * (1 + Real.log F) ^ N)
    (hsmall : F ≤ Real.rpow T ((3 : ℝ) / 2)) :
    rate ≤ (D * 2 ^ N) * (1 + Real.log T) ^ N := by
  have hlog := Real.log_le_log (zero_lt_one.trans_le hF) hsmall
  change Real.log F ≤ Real.log (T ^ ((3 : ℝ) / 2)) at hlog
  rw [Real.log_rpow (zero_lt_one.trans_le hT)] at hlog
  have hbase : 1 + Real.log F ≤ 2 * (1 + Real.log T) := by
    linarith only [hlog, Real.log_nonneg hT]
  have hpow := pow_le_pow_left₀
    (show 0 ≤ 1 + Real.log F by linarith only [Real.log_nonneg hF]) hbase N
  exact (hrate.trans (mul_le_mul_of_nonneg_left hpow hD)).trans_eq
    (by rw [mul_pow]; ring)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_dependent_leading_value_threshold
#print axioms Hilbert16.Separation.child_rate_le_log_parent_of_exp_bound
#print axioms Hilbert16.Separation.exists_dependent_child_log_rate_threshold
#print axioms Hilbert16.Separation.child_rate_le_log_comparison_of_three_halves
