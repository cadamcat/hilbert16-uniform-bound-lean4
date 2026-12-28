import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ReducedTaylor
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OneRateLayers.Stable.ReducedDefs
import Hilbert16.OneRateLayers.Stable.ReducedTaylor
import Hilbert16.OneRateLayers.TripleCoefficients
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A function of three complex variables whose values do not change under
translations in the second coordinate. -/
private def StableMiddleTranslationInvariant (f : ComplexSpace 3 → ℂ) : Prop :=
  ∀ (X : ComplexSpace 3) (t : ℂ), f (X + t • Pi.single (1 : Fin 3) 1) = f X

/-- Every iterated coordinate derivative of a function that is invariant under
translations in the second coordinate is again invariant. -/
private theorem stableMiddleTranslationInvariant_jet {f : ComplexSpace 3 → ℂ}
    (hf : StableMiddleTranslationInvariant f) (word : List (Fin 3)) :
    StableMiddleTranslationInvariant (complexProfileJet word f) := by
  induction word with
  | nil => exact hf
  | cons i rest ih =>
    intro X t
    show fderiv ℂ (complexProfileJet rest f) (X + t • Pi.single (1 : Fin 3) 1) (Pi.single i 1) =
      fderiv ℂ (complexProfileJet rest f) X (Pi.single i 1)
    have hshift : (fun x : ComplexSpace 3 =>
        complexProfileJet rest f (x + t • Pi.single (1 : Fin 3) 1)) = complexProfileJet rest f :=
      funext fun x => ih x t
    rw [← fderiv_comp_add_right (f := complexProfileJet rest f) (x := X)
      (a := t • Pi.single (1 : Fin 3) 1), hshift]

/-- The derivative of a function that is invariant under translations in the
second coordinate vanishes identically in that direction, whether or not the
function is differentiable there. -/
private theorem stableMiddleCoordDeriv_one_eq_zero {g : ComplexSpace 3 → ℂ}
    (hg : StableMiddleTranslationInvariant g) :
    Hilbert16.AdditivePrimitives.coordDeriv (1 : Fin 3) g = 0 := by
  funext X
  show fderiv ℂ g X (Pi.single (1 : Fin 3) 1) = 0
  by_cases hd : DifferentiableAt ℂ g X
  · have hline : HasDerivAt (fun t : ℂ => X + t • Pi.single (1 : Fin 3) 1)
        (Pi.single (1 : Fin 3) 1) 0 := by
      have hsmul : HasDerivAt (fun t : ℂ => t • Pi.single (1 : Fin 3) 1)
          (Pi.single (1 : Fin 3) 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Pi.single (1 : Fin 3) 1)
      simpa using hsmul.const_add X
    have hd' : HasFDerivAt g (fderiv ℂ g X)
        ((fun t : ℂ => X + t • Pi.single (1 : Fin 3) 1) 0) := by
      simpa using hd.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℂ => g (X + t • Pi.single (1 : Fin 3) 1))
        (fderiv ℂ g X (Pi.single (1 : Fin 3) 1)) 0 :=
      hd'.comp_hasDerivAt 0 hline
    have hconst : HasDerivAt (fun t : ℂ => g (X + t • Pi.single (1 : Fin 3) 1)) 0 0 := by
      have hfun : (fun t : ℂ => g (X + t • Pi.single (1 : Fin 3) 1)) = fun _ => g X :=
        funext fun t => hg X t
      rw [hfun]
      exact hasDerivAt_const 0 (g X)
    exact hcomp.unique hconst
  · have hzero : fderiv ℂ g X = 0 := fderiv_zero_of_not_differentiableAt hd
    simp [hzero]

/-- An iterated derivative of a function that is invariant under translations in
the second coordinate vanishes whenever the word contains the second
direction. -/
private theorem stableMiddleJet_eq_zero_of_mem {f : ComplexSpace 3 → ℂ}
    (hf : StableMiddleTranslationInvariant f) {word : List (Fin 3)}
    (hmem : (1 : Fin 3) ∈ word) : complexProfileJet word f = 0 := by
  induction word with
  | nil => simp at hmem
  | cons i rest ih =>
    rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons]
    rcases List.mem_cons.mp hmem with h | h
    · subst h
      exact stableMiddleCoordDeriv_one_eq_zero (stableMiddleTranslationInvariant_jet hf rest)
    · rw [ih h]
      funext X
      simp [Hilbert16.AdditivePrimitives.coordDeriv]

/- Proof sketch (`07-regular.tex:398–429`: the stable output has only `ℓ = 0`). Unfold `stableReducedCoefficient`; if
`¬ l ≤ k` it is `0`. Otherwise it is `tripleCoefficient (stableReducedSlice V k (j + 1) w) ![k - l, l, j]`, a quotient of
`complexProfileJet word f 0` with `word = [0,…,0, 1,…,1, 2,…,2]` (`l ≥ 1` copies of `1`). By `V.middle_free` the slice
`f X = V.value k (j + 1) (X 0, X 1, X 2) w` satisfies `f X = f (X + t • Pi.single 1 1)` for all `X`, `t`; the same then holds
for every iterated directional derivative of `f` (`complexProfileJet` unfolds as iterated `fderiv` applied to coordinate
directions, see `Blueprint/Elimination/FormalPrimitives.lean`), so the directional derivative in the direction
`Pi.single 1 1` vanishes identically, and every later derivative of the zero function is zero. Hence the jet is `0` at
the occurrence of the first letter `1`, whatever precedes it (induction on the word, carrying "invariant under
translation in coordinate 1"). No analyticity is needed. -/
/-- The charge coefficients of the reduced stable family with a positive power of the middle variable vanish: the
stable description has no outside clock power. Source: `07-regular.tex:398–429`. -/
theorem stableReducedCoefficient_middle {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B} (V : StableReducedFamily Φ)
    {w : StableBoundedPoint S} {k l j : ℕ} (hl : 1 ≤ l) :
    stableReducedCoefficient V k l j w = 0 := by
  have hinv : StableMiddleTranslationInvariant (stableReducedSlice V k (j + 1) w) := by
    intro X t
    show V.value k (j + 1) (tripleMap (X + t • Pi.single (1 : Fin 3) 1)) w =
      V.value k (j + 1) (tripleMap X) w
    have hmap : tripleMap (X + t • Pi.single (1 : Fin 3) 1) = (X 0, X 1 + t, X 2) := by
      ext <;> simp [tripleMap_apply, Pi.add_apply, Pi.smul_apply]
    rw [hmap, show tripleMap X = (X 0, X 1, X 2) from tripleMap_apply X]
    exact V.middle_free k (j + 1) (X 0, X 1, X 2) (X 1 + t) w
  unfold stableReducedCoefficient
  split_ifs with hlk
  · unfold tripleCoefficient
    have hmem : (1 : Fin 3) ∈ (List.finRange 3).flatMap
        (fun i => List.replicate ((![k - l, l, j] : Fin 3 → ℕ) i) i) := by
      rw [List.mem_flatMap]
      refine ⟨1, by simp, ?_⟩
      rw [List.mem_replicate]
      refine ⟨?_, rfl⟩
      exact Nat.one_le_iff_ne_zero.mp hl
    rw [stableMiddleJet_eq_zero_of_mem hinv hmem]
    simp
  · rfl

end Hilbert16.OneRateLayers
