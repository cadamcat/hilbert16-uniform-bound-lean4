import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Extraction at a band where no small argument is early -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The iterated derivative of order zero, applied to any family of vectors, is the value of the function. -/
private theorem paramZero_iteratedFDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V → ℂ) (y : V) {N : ℕ} (hN : N = 0) (v : Fin N → V) :
    iteratedFDeriv ℂ N f y v = f y := by
  subst hN
  exact iteratedFDeriv_zero_apply v

/-- The parameterized Taylor coefficient of the zero multi-index is the value of the function. -/
private theorem paramZero_smallTaylorCoeffParam {p : ℕ}
    (f : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)) :
    smallTaylorCoeffParam f y 0 = f y := by
  have hlen : (multiIndexList (0 : Fin p → ℕ)).length = 0 := by
    simp [multiIndexList]
  unfold smallTaylorCoeffParam
  rw [paramZero_iteratedFDeriv f y hlen]
  simp

/-- With no early argument at band `j`, a multi-index matching the prefix `α` is zero, and so is `α`. -/
private theorem paramZero_matches {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j) (β : Fin P.count → ℕ)
    (hno : ∀ t, ¬ P.Early j t) (hM : P.Matches j hj α β) : β = 0 ∧ α = 0 := by
  unfold FlagPresentation.Matches at hM
  obtain ⟨h1, h2⟩ := hM
  have hβ : β = 0 := funext fun t => h1 t (hno t)
  subst hβ
  refine ⟨rfl, funext fun l => ?_⟩
  have h := h2 l
  simp only [Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero] at h
  simpa using h.symm

/-- The zero multi-index lies in the matching finset of the zero prefix. -/
private theorem paramZero_mem_matchingFinset {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (hp : 0 < P.count) :
    (0 : Fin P.count → ℕ) ∈ matchingFinset P j hj 0 := by
  refine (mem_matchingFinset_iff P j hj 0 hp 0).2 ?_
  unfold FlagPresentation.Matches
  exact ⟨fun t _ => rfl, fun l => by simp⟩

/-- At a band where no small argument is early, the parameterized extraction is the value of the kernel at the evaluation
point for the zero label, and zero for every other label.

Proof sketch: `paramExtract` (`PrefixShiftsBase.lean:1943`) sums over `matchingFinset P j hj α`; a matching `β` vanishes off the
early slots (`FlagPresentation.Matches`, first clause), so `β = 0` (`funext`, `hno`), and `P.Matches j hj α 0` holds iff every
`α l = 0` (second clause: `Σ_t 0 · e = 0`). So `matchingFinset P j hj α` is `{0}` if `α = 0` and empty otherwise
(`Finset.filter`, `mem_matchingFinset_iff`). At `β = 0`: `multiIndexList 0 = []`, so `smallTaylorCoeffParam f y 0 =
iteratedFDeriv ℂ 0 f y (…) / 1 = f y` (`iteratedFDeriv_zero_apply`), and `∏ t, shifted^0 = 1`. Source: `07-regular.tex:436–447`. -/
theorem paramExtract_eq_of_noEarly {E : FlagChartExtension D} (P : FlagPresentation E) (hp : 0 < P.count)
    (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ) (qFn : ComplexSpace (n + k) → ℂ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k)) (hno : ∀ t, ¬ P.Early j t) :
    paramExtract P f qFn j hj α x =
      if α = 0 then f ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) else 0 := by
  unfold paramExtract
  by_cases hα : α = 0
  · subst hα
    rw [Finset.sum_eq_single_of_mem (0 : Fin P.count → ℕ)
      (paramZero_mem_matchingFinset P j hj hp), paramZero_smallTaylorCoeffParam]
    · simp
    · intro β hβ hne
      exact absurd (paramZero_matches P j hj 0 β hno
        ((mem_matchingFinset_iff P j hj 0 hp β).1 hβ)).1 hne
  · simp only [hα, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro β hβ
    exact absurd (paramZero_matches P j hj α β hno
      ((mem_matchingFinset_iff P j hj α hp β).1 hβ)).2 hα

end Hilbert16.AdditiveA
