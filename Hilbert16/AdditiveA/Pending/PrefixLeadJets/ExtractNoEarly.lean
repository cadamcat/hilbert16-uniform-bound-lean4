import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Parameterized extraction at a band without extracted arguments -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The iterated derivative of order zero is the value of the function. -/
private theorem iteratedFDeriv_apply_of_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : E → ℂ) (y : E) {N : ℕ} (hN : N = 0) (v : Fin N → E) :
    iteratedFDeriv ℂ N f y v = f y := by
  subst hN
  exact iteratedFDeriv_zero_apply v

/-- The parameterized Taylor coefficient of the zero multi-index is the value of the function. -/
private theorem smallTaylorCoeffParam_zero_apply {p : ℕ}
    (f : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)) :
    smallTaylorCoeffParam f y 0 = f y := by
  have hlen : (multiIndexList (0 : Fin p → ℕ)).length = 0 := by
    simp [multiIndexList]
  unfold smallTaylorCoeffParam
  rw [iteratedFDeriv_apply_of_eq_zero f y hlen]
  simp

/-- If no argument is extracted at band `j`, a multi-index matching the prefix `α` is the zero
multi-index, and the prefix is zero. -/
private theorem flagMatches_zero_of_not_early {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j) (β : Fin P.count → ℕ)
    (hearly : ∀ t, ¬ P.Early j t) (hM : P.Matches j hj α β) : β = 0 ∧ α = 0 := by
  unfold FlagPresentation.Matches at hM
  obtain ⟨h1, h2⟩ := hM
  have hβ : β = 0 := funext fun t => h1 t (hearly t)
  subst hβ
  refine ⟨rfl, funext fun l => ?_⟩
  have h := h2 l
  simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero] at h
  simpa using h.symm

/-- A multi-index in the matching finset of a prefix matches that prefix. -/
private theorem matches_of_mem_matchingFinset {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j) (β : Fin P.count → ℕ)
    (h : β ∈ matchingFinset P j hj α) : P.Matches j hj α β := by
  simp only [matchingFinset, Finset.mem_filter] at h
  exact h.2

/-- The zero multi-index belongs to the matching finset of the zero prefix. -/
private theorem zero_mem_matchingFinset_zero {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) :
    (0 : Fin P.count → ℕ) ∈ matchingFinset P j hj 0 := by
  have hmatch : P.Matches j hj 0 0 := by
    unfold FlagPresentation.Matches
    exact ⟨fun t _ => rfl, fun l => by simp⟩
  simp only [matchingFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun t => Nat.succ_pos _, hmatch⟩

/-- If no small argument of the presentation is extracted at band `j`, the parameterized
extraction at `j` is the value of the function at the actual arguments for the zero prefix, and
zero for every other prefix.

Proof sketch: `paramExtract` (`PrefixShifts.lean:1943`) sums over `matchingFinset P j hj α`
(`PrefixShifts.lean:1918`), the filter of `P.Matches j hj α` in a `piFinset` of `range (B + 1)`.
With `hearly`, `P.Matches j hj α β` (`OneRateLayers/FlagPresentation.lean`) forces `β = 0` (first
clause) and then `α = 0` (the second clause has zero sums); conversely `β = 0` matches `α = 0`
and lies in the `piFinset`. So the finset is `{0}` if `α = 0` and `∅` otherwise (`Finset.ext`,
`split_ifs`). At `β = 0`: `multiIndexList 0 = []`, `iteratedFDeriv ℂ 0 f y _ = f y`
(`iteratedFDeriv_zero_apply`), the factorial product is `1`, `∏ t, _ ^ 0 = 1`; and
`(P.pointAt j x).1 = fun t => P.argument t x` by `funext` and `if_neg (hearly t)`.
Source: `07-regular.tex:436–447`. -/
theorem paramExtract_eq_of_not_early {E : FlagChartExtension D} (P : FlagPresentation E)
    (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ) (qFn : ComplexSpace (n + k) → ℂ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hearly : ∀ t, ¬ P.Early j t) :
    paramExtract P f qFn j hj α x =
      if α = 0 then f (fun t => P.argument t x, (qFn x, complexOrdinaryPart x)) else 0 := by
  unfold paramExtract
  by_cases hα : α = 0
  · subst hα
    have hpt : (P.pointAt j x).1 = fun t => P.argument t x := by
      funext t
      simp [FlagPresentation.pointAt, hearly t]
    rw [Finset.sum_eq_single_of_mem (0 : Fin P.count → ℕ)
      (zero_mem_matchingFinset_zero P j hj), smallTaylorCoeffParam_zero_apply, hpt]
    · simp
    · intro β hβ hne
      exact absurd (flagMatches_zero_of_not_early P j hj 0 β hearly
        (matches_of_mem_matchingFinset P j hj 0 β hβ)).1 hne
  · simp only [hα, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro β hβ
    exact absurd (flagMatches_zero_of_not_early P j hj α β hearly
      (matches_of_mem_matchingFinset P j hj α β hβ)).2 hα

end Hilbert16.AdditiveA
