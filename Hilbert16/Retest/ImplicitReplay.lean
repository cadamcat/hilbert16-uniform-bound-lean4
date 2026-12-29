import Mathlib.Data.Finset.Lattice.Fold
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.ImplicitCorrection
/-!
# Finite replay of implicit coefficient recursion

The finite predecessor sets define a natural-number depth at each exponent.
Every predecessor has smaller depth. After this many coefficient updates,
any initial coefficient function agrees with the constructed correction at
the requested exponent. Finite coefficient requests have a common finite
replay depth determined entirely by their seed support and exponents.
-/

noncomputable section

attribute [local instance] Classical.propDecidable

namespace Hilbert16.Retest

universe u

variable {n : ℕ} {R : Type u} {B : Set (FlagExponent n)}

/-- One plus the maximum of the finitely many recursive predecessor depths. -/
def implicitReplayDepthStep (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (g : positiveClosureAlphabet B)
    (read : (h : positiveClosureAlphabet B) → h.val < g.val → ℕ) : ℕ := by
  exact ((finite_implicitPredecessors hB hpos g.val).toFinset.sup
    (fun h => if hh : h ∈ positiveClosureAlphabet B ∧ h < g.val then
      read ⟨h, hh.1⟩ hh.2 else 0)) + 1

/-- The finite recursion depth on the positive seed semigroup, independent
of all coefficient values and nonlinear weights. -/
def implicitReplayDepthOn (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b) :
    positiveClosureAlphabet B → ℕ :=
  (implicitExponentWellFounded hB hpos).fix (implicitReplayDepthStep hB hpos)

/-- The constructed depth is the exact finite maximum of predecessor depths
plus one, with unused values of the recursive read set to zero. -/
theorem implicitReplayDepthOn_eq (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (g : positiveClosureAlphabet B) :
    implicitReplayDepthOn hB hpos g =
      ((finite_implicitPredecessors hB hpos g.val).toFinset.sup
        (fun h => if hh : h ∈ positiveClosureAlphabet B ∧ h < g.val then
          implicitReplayDepthOn hB hpos ⟨h, hh.1⟩ else 0)) + 1 := by
  rw [implicitReplayDepthOn, WellFounded.fix_eq]
  rfl

/-- Every replay bound is at least one coefficient update. -/
theorem implicitReplayDepthOn_pos (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (g : positiveClosureAlphabet B) :
    0 < implicitReplayDepthOn hB hpos g := by
  rw [implicitReplayDepthOn_eq]
  exact Nat.zero_lt_succ _

/-- Each actual predecessor has strictly smaller constructed depth. -/
theorem implicitReplayDepthOn_lt (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (g : positiveClosureAlphabet B)
    {h : FlagExponent n} (hh : h ∈ implicitPredecessors B g.val) :
    implicitReplayDepthOn hB hpos ⟨h, (implicitPredecessors_mem_lt hpos hh).1⟩ <
      implicitReplayDepthOn hB hpos g := by
  have hinfo := implicitPredecessors_mem_lt hpos hh
  let f : FlagExponent n → ℕ := fun e =>
    if he : e ∈ positiveClosureAlphabet B ∧ e < g.val then
      implicitReplayDepthOn hB hpos ⟨e, he.1⟩ else 0
  have hle : f h ≤ (finite_implicitPredecessors hB hpos g.val).toFinset.sup f :=
    Finset.le_sup (by simpa using hh)
  have heval : f h = implicitReplayDepthOn hB hpos ⟨h, hinfo.1⟩ := by
    simp [f, hinfo.1, hinfo.2]
  rw [heval] at hle
  rw [implicitReplayDepthOn_eq hB hpos g]
  exact Nat.lt_succ_of_le hle

/-- A depth at every exponent; outside the positive seed semigroup, one
coefficient update already forces zero. -/
def implicitReplayDepth (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (g : FlagExponent n) : ℕ := by
  classical
  exact if hg : g ∈ positiveClosureAlphabet B then implicitReplayDepthOn hB hpos ⟨g, hg⟩ else 1

/-- Positive-semigroup exponents retain their constructed depth. -/
theorem implicitReplayDepth_of_mem (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) {g : FlagExponent n} (hg : g ∈ positiveClosureAlphabet B) :
    implicitReplayDepth hB hpos g = implicitReplayDepthOn hB hpos ⟨g, hg⟩ := by
  simp [implicitReplayDepth, hg]

/-- Every full-exponent depth is positive. -/
theorem implicitReplayDepth_pos (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b) (g : FlagExponent n) :
    0 < implicitReplayDepth hB hpos g := by
  by_cases hg : g ∈ positiveClosureAlphabet B
  · rw [implicitReplayDepth_of_mem hB hpos hg]
    exact implicitReplayDepthOn_pos hB hpos ⟨g, hg⟩
  · simp [implicitReplayDepth, hg]

variable [AddCommMonoid R]

/-- A fixed finite number of actual coefficient updates, starting from
an arbitrary coefficient function. Each update uses the proved finite fiber. -/
def implicitReplay (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    (initial : FlagExponent n → R) : ℕ → FlagExponent n → R
  | 0 => initial
  | m + 1 => implicitCoefficientFunctional hB hpos weight (implicitReplay hB hpos weight initial m)

/-- At every positive-semigroup exponent, sufficiently many finite updates
give exactly the constructed correction, regardless of the starting values. -/
theorem implicitReplay_eq_correction_on (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    (initial : FlagExponent n → R) (g : positiveClosureAlphabet B) :
    ∀ m, implicitReplayDepthOn hB hpos g ≤ m →
      implicitReplay hB hpos weight initial m g.val = (implicitCorrection hB hpos weight).coeff g.val := by
  apply (implicitExponentWellFounded hB hpos).induction g
  intro h ih m hm
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _
      (lt_of_lt_of_le (implicitReplayDepthOn_pos hB hpos h) hm))
  | succ m =>
      change implicitCoefficientFunctional hB hpos weight
        (implicitReplay hB hpos weight initial m) h.val = _
      rw [implicitCorrection_coeff_eq hB hpos weight h.val]
      apply implicitCoefficientFunctional_congr hB hpos weight
      intro e he
      have hinfo := implicitPredecessors_mem_lt hpos he
      have hdepth := implicitReplayDepthOn_lt hB hpos h he
      exact ih ⟨e, hinfo.1⟩ hinfo.2 m (Nat.le_of_lt_succ (lt_of_lt_of_le hdepth hm))

/-- The exact finite replay statement holds at every exponent. There is
no claim that a single depth works for all exponents simultaneously. -/
theorem implicitReplay_eq_correction (hB : PrefixLeftFinite B)
    (hpos : ∀ b ∈ B, 0 < b)
    (weight : (seed : FlagExponent n) → (degree : ℕ) → (Fin degree → R) → R)
    (initial : FlagExponent n → R) (g : FlagExponent n)
    (m : ℕ) (hm : implicitReplayDepth hB hpos g ≤ m) :
    implicitReplay hB hpos weight initial m g = (implicitCorrection hB hpos weight).coeff g := by
  by_cases hg : g ∈ positiveClosureAlphabet B
  · exact implicitReplay_eq_correction_on hB hpos weight initial ⟨g, hg⟩ m
      (by simpa only [implicitReplayDepth_of_mem hB hpos hg] using hm)
  · cases m with
    | zero => exact False.elim (Nat.not_lt_zero _
        (lt_of_lt_of_le (implicitReplayDepth_pos hB hpos g) hm))
    | succ m =>
        change implicitCoefficientFunctional hB hpos weight (implicitReplay hB hpos weight initial m) g =
          implicitCorrectionCoeff hB hpos weight g
        rw [implicitCoefficientFunctional_eq_zero_of_not_mem hB hpos weight _ hg,
          implicitCorrectionCoeff_of_not_mem hB hpos weight hg]

end Hilbert16.Retest
