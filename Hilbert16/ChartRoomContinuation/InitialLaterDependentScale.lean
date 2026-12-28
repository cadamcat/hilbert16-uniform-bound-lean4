import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.ChartRoomContinuation.InitialMixedGapComparison
/-! # Dependent scales after a free node -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths
open scoped BigOperators

/-- After a free node, any later dependent logarithm is at most half the
free logarithm beyond a common reference floor. At the first free-to-dependent
transition the boundary tower gives this bound, and the real order carries it
through every later dependent node.
Source: `02-flags.tex:323–336,409–424`. -/
theorem initialFree_laterDependent_log_le_half_exists
    {m k : ℕ} (F : FlagSignature m k) {M : ℝ} (backgroundCap : 0 ≤ M) :
    ∃ floor : ℝ, ∀ (P : FreePath F) (u : ℝ), P.start < u → FollowsFreeRules P →
      (∀ j, floor ≤ P.referenceLog j u) →
      (∀ j l, j < l → floor ≤ P.referenceLog j u - P.referenceLog l u) →
      (∀ j, |P.referenceBackground u j| ≤ M) →
      (∀ j l, j ≤ l → P.referenceLog l u ≤ P.referenceLog j u) →
      ∀ i d, i < d → i ∈ Set.range F.freeNode → d ∉ Set.range F.freeNode →
        P.referenceLog d u ≤ P.referenceLog i u / 2 := by
  obtain ⟨floor, boundary⟩ := initialFreeDependent_gap_comparison_exists F M backgroundCap
  refine ⟨max 1 floor, ?_⟩
  intro P u past rules logs gaps background ordered
  have large (j : Fin m) : floor ≤ P.referenceLog j u := (le_max_right _ _).trans (logs j)
  have one (j : Fin m) : 1 ≤ P.referenceLog j u := (le_max_left _ _).trans (logs j)
  have gap (j l : Fin m) (jl : j < l) : floor ≤ P.referenceLog j u - P.referenceLog l u :=
    (le_max_right _ _).trans (gaps j l jl)
  suffices all : ∀ rank : ℕ, ∀ (i d : Fin m), d.val = rank → i < d →
      i ∈ Set.range F.freeNode → d ∉ Set.range F.freeNode →
      P.referenceLog d u ≤ P.referenceLog i u / 2 by
    exact fun i d strict free dependent => all d.val i d rfl strict free dependent
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro i d rankEq strict free dependent
    let j : Fin m := ⟨d.val - 1, by have := d.isLt; omega⟩
    have dPositive : 0 < d.val := (Nat.zero_le i.val).trans_lt (Fin.lt_def.mp strict)
    have adjacent : d.val = j.val + 1 := by dsimp only [j]; omega
    have jBefore : j < d := Fin.lt_def.mpr (by omega)
    have iBefore : i ≤ j := Fin.le_def.mpr (by have := Fin.lt_def.mp strict; omega)
    by_cases jFree : j ∈ Set.range F.freeNode
    · obtain ⟨l, hl⟩ := jFree
      have control := boundary P rules u past l d (by rwa [hl]) dependent
        (fun s _ => large s) (fun s t _ st => gap s t st) (fun s _ => background s) (one d)
      rw [hl] at control
      linarith only [control, ordered i j iBefore]
    · have ij : i < j := lt_of_le_of_ne iBefore (fun eq => jFree (eq ▸ free))
      have belowRank : j.val < rank := rankEq ▸ Fin.lt_def.mp jBefore
      exact (ordered j d jBefore.le).trans (ih j.val belowRank i j rfl ij free jFree)

/-- For fixed side parameters, replacing the ordinary backgrounds of a
determination at a free node changes its real barrier only through later
dependent scales. A common absolute bound for those scales bounds the
difference of barriers.
Source: `02-flags.tex:338–364,581–630`. -/
theorem initialFree_barrier_difference_le
    {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}
    (D : BandDetermination P) (E : BandDetermination Q)
    {z : ℂ} (insideD : z ∈ D.domain) (insideE : z ∈ E.domain)
    (same : P.freeLog z = Q.freeLog z) {j : Fin m} (free : j ∈ Set.range F.freeNode)
    {w K B : ℝ} (weight : 0 ≤ w) (cap : 0 ≤ B)
    (bound : ∀ l, j < l → l ∉ Set.range F.freeNode →
      ‖D.scale l z‖ ≤ B ∧ ‖E.scale l z‖ ≤ B) :
    |(D.barrier j w K z).re - (E.barrier j w K z).re| ≤ 2 * w * (m : ℝ) * B := by
  let later := Finset.univ.filter (j < ·)
  have sameLog (l : Fin m) (lFree : l ∈ Set.range F.freeNode) : D.logarithm l z = E.logarithm l z := by
    obtain ⟨a, rfl⟩ := lFree
    rw [D.free_identity z insideD a, E.free_identity z insideE a, same]
  have sameScale (l : Fin m) (lFree : l ∈ Set.range F.freeNode) : D.scale l z = E.scale l z :=
    congrArg Complex.exp (sameLog l lFree)
  have each (l : Fin m) (hl : l ∈ later) :
      |(D.scale l z).re - (E.scale l z).re| ≤ 2 * B := by
    by_cases lFree : l ∈ Set.range F.freeNode
    · rw [sameScale l lFree, sub_self, abs_zero]
      exact mul_nonneg two_pos.le cap
    · have after := (Finset.mem_filter.mp hl).2
      have h := bound l after lFree
      exact (abs_sub _ _).trans (by
        have hD := (Complex.abs_re_le_norm (D.scale l z)).trans h.1
        have hE := (Complex.abs_re_le_norm (E.scale l z)).trans h.2
        linarith only [hD, hE])
  have sum : |∑ l ∈ later, ((D.scale l z).re - (E.scale l z).re)| ≤ (m : ℝ) * (2 * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum each).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have count : later.card ≤ m := by
      have count := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
      rwa [Finset.card_univ, Fintype.card_fin] at count
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (mul_nonneg two_pos.le cap)
  have difference : (D.barrier j w K z).re - (E.barrier j w K z).re =
      -w * ∑ l ∈ later, ((D.scale l z).re - (E.scale l z).re) := by
    unfold BandDetermination.barrier
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.re_sum, sameLog j free, sameScale j free]
    change _ = -w * ∑ l ∈ later, ((D.scale l z).re - (E.scale l z).re)
    rw [Finset.sum_sub_distrib]
    ring
  rw [difference, abs_mul, abs_neg, abs_of_nonneg weight]
  exact (mul_le_mul_of_nonneg_left sum weight).trans_eq (by ring)

#print axioms initialFree_laterDependent_log_le_half_exists
#print axioms initialFree_barrier_difference_le

end Hilbert16.FramePolynomial.ChartRoomAssembly
