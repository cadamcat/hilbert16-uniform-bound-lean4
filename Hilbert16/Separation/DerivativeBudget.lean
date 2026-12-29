import Hilbert16.Separation.LeadingRates
/-!
Absolute retained derivative budgets follow from the first positive child
of each real dependency. All higher rate powers retain the owning rate,
including dependencies whose first child skips an index. The actual
proxy linearization then reduces to individual retained-scale Taylor errors.
Source: §2, lines 338–407; §3, lines 959–1001.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- Absolute coefficient weights cost at most three halves of the first
positive scale-rate term when the common signed-tail tolerance is small. -/
theorem abs_coefficient_scale_rate_sum_le_leading {i : ι} {r child : Fin m} {u δ : ℝ}
    (hu : (A.test i).geometry.commonStart < u) (hδ : 0 < δ)
    (hpositive : 0 < F.coefficient r child)
    (hbefore : ∀ l, l < child → F.coefficient r l = 0)
    (hsmall : δ * (∑ l, |F.coefficient r l|) ≤ F.coefficient r child / 2)
    (hgap : ∀ l, child < l → -Real.log δ ≤
      (A.test i).path.referenceLog child u - (A.test i).path.referenceLog l u) :
    (∑ l, |F.coefficient r l| * (A.test i).path.scale l u * (A.test i).path.rate l u) ≤
      (3 / 2 : ℝ) * F.coefficient r child *
        ((A.test i).path.scale child u * (A.test i).path.rate child u) := by
  let x : Fin m → ℝ := fun l => (A.test i).path.scale l u * (A.test i).path.rate l u
  have hx (l : Fin m) : 0 ≤ x l := mul_nonneg (Real.exp_pos _).le
    ((A.test i).geometry.rates_positive true l u (by rwa [(A.test i).geometry.common_start])).le
  have htail := abs_affine_sum_sub_le_tail (fun l => |F.coefficient r l|) x child hδ.le
    (fun l hl => by rw [hbefore l hl, abs_zero]) hx
    (fun l hl => path_scale_rate_le_of_log_gap (A.test i).geometry hu hl hδ (hgap l hl))
  simp only [abs_abs, abs_of_pos hpositive] at htail
  have hupper := (abs_le.mp htail).2
  have hpay := mul_le_mul_of_nonneg_right hsmall (hx child)
  simp only [x, ← mul_assoc] at hupper hpay
  nlinarith only [hupper, hpay]

variable {Tag : Type} {C : PacketCore Tag F n b}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- One permitted common threshold bounds the full absolute derivative
budget by six times the ACTUAL dependent rate, without an adjacent child. -/
theorem exists_dependent_derivative_budget_threshold (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r : Fin m) (u : ℝ),
        (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        r ∉ Set.range F.freeNode →
        (∑ l, |F.coefficient r l| * (A.test i).path.scale l u * (A.test i).path.rate l u) ≤
          6 * (A.test i).path.rate r u := by
  obtain ⟨leading, hbase, hleading⟩ := exists_dependent_leading_rate_threshold base
  obtain ⟨δ, hδ, hcoeff⟩ := exists_coefficient_tail_tolerance F.coefficient
  let far := enlargeCoupledFarThreshold leading (-Real.log δ)
  refine ⟨far, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i r u hu hready hr
  obtain ⟨child, _, hpositive, hbefore⟩ := F.leading r hr
  have hgap (l : Fin m) (hl : child < l) : -Real.log δ ≤
      (A.test i).path.referenceLog child u - (A.test i).path.referenceLog l u := by
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons child l hl
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    simpa only [RateExpression.eval, neg_mul, one_mul, ← sub_eq_add_neg] using h
  have htotal := abs_coefficient_scale_rate_sum_le_leading hu hδ hpositive hbefore
    (hcoeff r child hpositive) hgap
  have hlower := (hleading i r child u hu (raiseComparisonThreshold_ready_base hready)
    hr hpositive hbefore).1
  nlinarith only [htotal, hlower]

/-- Once the first derivative budget is paid, every additional child rate
factor is at most the owning rate, by the actual triangular support. -/
theorem dependent_rate_power_sum_le {i : ι} {r owner : Fin m} {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) (howner : owner.val ≤ r.val + 1)
    (hbudget : (∑ l, |F.coefficient r l| * (A.test i).path.scale l u *
      (A.test i).path.rate l u) ≤ 6 * (A.test i).path.rate r u) (s : ℕ) :
    (∑ l, |F.coefficient r l| * (A.test i).path.scale l u *
      (A.test i).path.rate l u ^ (s + 1)) ≤
      6 * (A.test i).path.rate r u * (A.test i).path.rate owner u ^ s := by
  have hroom : ((A.test i).geometry.room true owner).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hownerRate := (A.test i).geometry.rates_positive true owner u hroom
  calc
    _ ≤ ∑ l, (|F.coefficient r l| * (A.test i).path.scale l u *
        (A.test i).path.rate l u) * (A.test i).path.rate owner u ^ s := by
      apply Finset.sum_le_sum
      intro l _
      by_cases hl : l ≤ r
      · simp only [F.triangular r l hl, abs_zero, zero_mul, le_refl]
      · have hrl : r < l := lt_of_not_ge hl
        have hol : owner ≤ l := by change owner.val ≤ l.val; omega
        have hrate := (A.test i).geometry.rates_positive true l u
          (by rwa [(A.test i).geometry.common_start])
        have horder : (A.test i).path.rate l u ≤ (A.test i).path.rate owner u := by
          rcases eq_or_lt_of_le hol with heq | hlt
          · rw [heq]
          · exact ((A.test i).geometry.real_rate_order true owner owner l u hroom hlt).le
        calc
          _ = (|F.coefficient r l| * (A.test i).path.scale l u *
              (A.test i).path.rate l u) * (A.test i).path.rate l u ^ s := by
            rw [pow_succ]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hrate.le horder s)
            (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hrate.le)
    _ = (∑ l, |F.coefficient r l| * (A.test i).path.scale l u *
        (A.test i).path.rate l u) * (A.test i).path.rate owner u ^ s := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (pow_nonneg hownerRate.le s)

/-- The SAME common threshold pays every higher retained rate power and
every admissible owning index; its choice precedes the derivative order. -/
theorem exists_dependent_rate_power_budget_threshold (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (r owner : Fin m) (s : ℕ) (u : ℝ),
        (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        r ∉ Set.range F.freeNode → owner.val ≤ r.val + 1 →
        (∑ l, |F.coefficient r l| * (A.test i).path.scale l u *
          (A.test i).path.rate l u ^ (s + 1)) ≤
          6 * (A.test i).path.rate r u * (A.test i).path.rate owner u ^ s := by
  obtain ⟨far, hbase, hbudget⟩ := exists_dependent_derivative_budget_threshold base
  exact ⟨far, hbase, fun i r owner s u hu hready hr howner =>
    dependent_rate_power_sum_le hu howner (hbudget i r u hu hready hr) s⟩

end Hilbert16.Separation
