import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
/-! # Exact logarithms of an entirely free flag -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- On an entirely free flag every logarithm is a positive multiple of the
same exponential. The coefficients decrease strictly from node to node.
The adjacent coefficient differences retain the gaps of the chosen anchor.
Source: `02-flags.tex:288–305`. -/
theorem FollowsFreeRules.exists_allFree_exponential
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (rules : FollowsFreeRules P) (allFree : ∀ j, j ∈ Set.range F.freeNode) :
    ∃ c : Fin m → ℝ, StrictAnti c ∧ (∀ j, 1 ≤ c j) ∧ c P.smallestNode = 1 ∧
      (∀ l z, P.freeLog z l = (c (F.freeNode l) : ℂ) * Complex.exp z) ∧
      (∀ j u, P.start < u → P.referenceLog j u = c j * Real.exp u) ∧
      ∀ j (hj : j.val + 1 < m),
        P.uncappedAnchor j = some ((c j - c ⟨j.val + 1, hj⟩) * Real.exp P.anchor) := by
  obtain ⟨A, q, backstep, tuning, rule⟩ := rules
  have expShift (z : ℂ) :
      Complex.exp (z - (P.anchor : ℂ)) = (Real.exp (-P.anchor) : ℂ) * Complex.exp z := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
  have simple (l : Fin k) :
      ((F.freeNode l).val + 1 = m ∧ ∀ z, P.freeLog z l = Complex.exp z) ∨
      ∃ next : Fin k, (F.freeNode next).val = (F.freeNode l).val + 1 ∧
        ∃ gap : ℝ, 0 < gap ∧ P.uncappedAnchor (F.freeNode l) = some gap ∧
          ∀ z, P.freeLog z l = P.freeLog z next + (gap : ℂ) * Complex.exp (z - (P.anchor : ℂ)) := by
    rcases rule l with ⟨last, formula⟩ | ⟨next, adjacent, cases⟩ |
      ⟨length, chain, _, length_pos, _, _, leading, _⟩
    · exact Or.inl ⟨last, fun z => (formula z).1⟩
    · rcases cases with ⟨_, gap_pos, anchor, formula⟩ | ⟨d, _, owner, _⟩
      · exact Or.inr ⟨next, adjacent, _, gap_pos, anchor, formula⟩
      · exact (owner.2.1.1 (allFree d)).elim
    · exact ((leading ⟨0, length_pos⟩).1 (allFree _)).elim
  have coefficient : ∀ d : ℕ, ∀ j : Fin m, m - j.val = d →
      ∃ c : ℝ, 1 ≤ c ∧ ∀ l : Fin k, F.freeNode l = j → ∀ z,
        P.freeLog z l = (c : ℂ) * Complex.exp z := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j dist
      obtain ⟨l, hl⟩ := allFree j
      rcases simple l with ⟨_, last⟩ | ⟨next, adjacent, gap, gap_pos, _, formula⟩
      · refine ⟨1, le_rfl, fun l' hl' z => ?_⟩
        have same : l' = l := F.freeNode.injective (hl'.trans hl.symm)
        simpa [same] using last z
      · have distNext : m - (F.freeNode next).val < d := by
          have bound := (F.freeNode next).isLt
          rw [hl] at adjacent
          omega
        obtain ⟨c, large, nextFormula⟩ := ih _ distNext (F.freeNode next) rfl
        refine ⟨c + gap * Real.exp (-P.anchor), ?_, fun l' hl' z => ?_⟩
        · exact large.trans (le_add_of_nonneg_right (by positivity))
        · have same : l' = l := F.freeNode.injective (hl'.trans hl.symm)
          rw [same, formula, nextFormula next rfl, expShift]
          push_cast
          ring
  choose c large formula using fun j : Fin m => coefficient (m - j.val) j rfl
  have freeFormula (l : Fin k) (z : ℂ) :
      P.freeLog z l = (c (F.freeNode l) : ℂ) * Complex.exp z := formula _ l rfl z
  have smallest : c P.smallestNode = 1 := by
    obtain ⟨l, hl⟩ := P.smallest_free
    rcases simple l with ⟨_, last⟩ | ⟨next, adjacent, _⟩
    · have value := (formula P.smallestNode l hl 0).symm.trans (last 0)
      simpa only [Complex.exp_zero, mul_one, Complex.ofReal_eq_one] using value
    · rw [hl] at adjacent
      have bound := (F.freeNode next).isLt
      have last := P.smallest_last
      omega
  have difference (j : Fin m) (hj : j.val + 1 < m) :
      ∃ gap : ℝ, 0 < gap ∧ P.uncappedAnchor j = some gap ∧
        c j = c ⟨j.val + 1, hj⟩ + gap * Real.exp (-P.anchor) := by
    obtain ⟨l, hl⟩ := allFree j
    rcases simple l with ⟨last, _⟩ | ⟨next, adjacent, gap, gap_pos, anchor, hstep⟩
    · rw [hl] at last
      omega
    · have hn : F.freeNode next = ⟨j.val + 1, hj⟩ := Fin.ext (by rw [adjacent, hl])
      refine ⟨gap, gap_pos, hl ▸ anchor, ?_⟩
      have value := hstep 0
      rw [freeFormula, freeFormula, expShift, hl, hn] at value
      apply Complex.ofReal_injective
      push_cast
      simpa only [Complex.exp_zero, mul_one, mul_assoc, Complex.ofReal_exp, Complex.ofReal_neg] using value
  have anti : StrictAnti c := by
    have gap_order : ∀ d : ℕ, ∀ j l : Fin m, j.val + d + 1 = l.val → c l < c j := by
      intro d
      induction d with
      | zero =>
        intro j l distance
        have hj : j.val + 1 < m := by have := l.isLt; omega
        have same : (⟨j.val + 1, hj⟩ : Fin m) = l := Fin.ext (by omega)
        obtain ⟨gap, gap_pos, _, eq⟩ := difference j hj
        rw [same] at eq
        linarith only [eq, mul_pos gap_pos (Real.exp_pos (-P.anchor))]
      | succ d ih =>
        intro j l distance
        have hj : j.val + 1 < m := by have := l.isLt; omega
        obtain ⟨gap, gap_pos, _, eq⟩ := difference j hj
        have tail := ih ⟨j.val + 1, hj⟩ l (by simpa only [Nat.succ_eq_add_one] using
          (show j.val + 1 + d + 1 = l.val by omega))
        exact tail.trans (by linarith only [eq, mul_pos gap_pos (Real.exp_pos (-P.anchor))])
    intro j l order
    have h := Fin.lt_def.mp order
    exact gap_order (l.val - j.val - 1) j l (by omega)
  refine ⟨c, anti, large, smallest, freeFormula, ?_, ?_⟩
  · intro j u hu
    obtain ⟨l, hl⟩ := allFree j
    rw [← hl, P.free_agreement l u hu, freeFormula, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  · intro j hj
    obtain ⟨gap, gap_pos, anchor, eq⟩ := difference j hj
    have recover : (c j - c ⟨j.val + 1, hj⟩) * Real.exp P.anchor = gap := by
      rw [eq, add_sub_cancel_left, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [recover, anchor]

#print axioms FollowsFreeRules.exists_allFree_exponential

end Hilbert16.Blueprint
