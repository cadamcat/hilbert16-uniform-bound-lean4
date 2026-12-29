import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.Blueprint.Pending.ResponseDeterminations
import Hilbert16.FramePolynomial.ResponseWindows
/-! # Free derivatives of ordinary coefficient representatives -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

private theorem ordinaryExtension_jet_translate {n k : ℕ} (f : ComplexSpace n → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (offset : ComplexSpace (n + k))
    (fixed : ∀ i : Fin n, offset (Fin.castAdd k i) = 0) :
    ∀ x, complexIndependentJet word (ordinaryCoefficientExtension f) (x + offset) =
      complexIndependentJet word (ordinaryCoefficientExtension f) x := by
  induction word with
  | nil =>
    intro x
    change f (fun i => (x + offset) (Fin.castAdd k i)) = f (fun i => x (Fin.castAdd k i))
    congr 1
    funext j
    change x (Fin.castAdd k j) + offset (Fin.castAdd k j) = x (Fin.castAdd k j)
    rw [fixed, add_zero]
  | cons slot rest ih =>
    rcases slot with ⟨index, imaginary⟩
    intro x
    let h := complexIndependentJet rest (ordinaryCoefficientExtension f)
    have translated : (fun y => h (y + offset)) = h := funext ih
    change fderiv ℝ h (x + offset) (Pi.single index (if imaginary then Complex.I else 1)) =
      fderiv ℝ h x (Pi.single index (if imaginary then Complex.I else 1))
    rw [← fderiv_comp_add_right offset, translated]

/-- Every mixed independent jet of an ordinary coefficient with a free
slot vanishes. The statement concerns the actual ambient function even
before it is restricted to a test. Source: `04-calculus.tex:101–109,588–605`. -/
theorem ordinaryCoefficientExtension_jet_eq_zero_of_free {n k : ℕ} (f : ComplexSpace n → ℂ)
    (word : List (ComplexDerivativeSlot (n + k)))
    (free : ∃ slot ∈ word, n ≤ slot.1.val) :
    complexIndependentJet word (ordinaryCoefficientExtension f) = 0 := by
  induction word with
  | nil => simpa using free
  | cons slot rest ih =>
    rcases slot with ⟨index, imaginary⟩
    obtain ⟨j, inWord, hfree⟩ := free
    rcases List.mem_cons.mp inWord with h | later
    · subst j
      funext x
      let g := complexIndependentJet rest (ordinaryCoefficientExtension f)
      let direction : ComplexSpace (n + k) := Pi.single index (if imaginary then Complex.I else 1)
      change fderiv ℝ g x direction = 0
      by_cases smooth : DifferentiableAt ℝ g x
      · have line : (fun t : ℝ => g (x + t • direction)) = fun _ => g x := by
          funext t
          apply ordinaryExtension_jet_translate f rest
          intro i
          change n ≤ index.val at hfree
          have distinct : Fin.castAdd k i ≠ index := by
            intro eq
            have values := congrArg Fin.val eq
            change i.val = index.val at values
            exact (Nat.not_lt_of_ge hfree) (values ▸ i.isLt)
          change t • direction (Fin.castAdd k i) = 0
          simp [direction, Pi.single_eq_of_ne distinct]
        have slope : HasLineDerivAt ℝ g (fderiv ℝ g x direction) x direction :=
          smooth.hasFDerivAt.hasLineDerivAt direction
        change HasDerivAt (fun t : ℝ => g (x + t • direction)) (fderiv ℝ g x direction) 0 at slope
        rw [line] at slope
        rw [← slope.deriv, deriv_const]
      · rw [fderiv_zero_of_not_differentiableAt smooth]
        rfl
    · have hrest := ih ⟨j, later, hfree⟩
      funext x
      change fderiv ℝ (complexIndependentJet rest (ordinaryCoefficientExtension f)) x _ = 0
      rw [hrest]
      simp [fderiv_const_apply]

end Hilbert16.CleanRoom
