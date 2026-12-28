import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-! # Independent jets and iterated real derivatives -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint

/-- A unit coordinate direction, real or imaginary, has norm one. -/
private lemma norm_unitSlotDirection {d : ℕ} (j : Fin d) (b : Bool) :
    ‖(Pi.single j (if b then Complex.I else 1) : ComplexSpace d)‖ = 1 := by
  rw [Pi.norm_single]
  cases b <;> simp

/-- On an open set where the function is smooth, the independent jet along a word is the
iterated real derivative of the function evaluated at the unit directions of the word. -/
private lemma complexIndependentJet_eq_iteratedFDeriv_apply {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (word : List (ComplexDerivativeSlot d)) :
    ∀ {x : ComplexSpace d}, x ∈ U →
      complexIndependentJet word f x =
        iteratedFDeriv ℝ word.length f x
          (fun i => (Pi.single (word.get i).1 (if (word.get i).2 then Complex.I else 1) :
            ComplexSpace d)) := by
  induction word with
  | nil =>
    intro x _
    change f x = iteratedFDeriv ℝ 0 f x _
    rw [iteratedFDeriv_zero_apply]
  | cons s rest ih =>
    obtain ⟨j, b⟩ := s
    intro x hx
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ rest.length f) x :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top _)
    have hev : Filter.EventuallyEq (nhds x)
        (fun y => iteratedFDeriv ℝ rest.length f y
          (fun i => (Pi.single (rest.get i).1 (if (rest.get i).2 then Complex.I else 1) :
            ComplexSpace d)))
        (complexIndependentJet rest f) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (ih hy).symm
    show fderiv ℝ (complexIndependentJet rest f) x (Pi.single j (if b then Complex.I else 1)) =
      iteratedFDeriv ℝ (rest.length + 1) f x _
    rw [DifferentiableAt.iteratedFDeriv_succ_apply_left' hdiff,
      ← hev.fderiv_eq (𝕜 := ℝ)]
    rfl

/-- Express the independent jet as `iteratedFDeriv ℝ word.length f x` applied to
the list of coordinate directions, by induction on the word. Use
`DifferentiableAt.iteratedFDeriv_succ_apply_left'`, smoothness on the open set,
and equality of the shorter jets on a neighbourhood. Every slot direction has
norm one (`Pi.norm_single`, `Complex.norm_I`), so the multilinear operator norm
bounds the evaluation.
Source: `04-calculus.tex:90–109,280–313`. -/
theorem complexIndependentJet_norm_le_iteratedFDeriv {d : ℕ}
    {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : ComplexSpace d} (hx : x ∈ U)
    (word : List (ComplexDerivativeSlot d)) :
    ‖complexIndependentJet word f x‖ ≤ ‖iteratedFDeriv ℝ word.length f x‖ := by
  rw [complexIndependentJet_eq_iteratedFDeriv_apply hU hf word hx]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  simp only [norm_unitSlotDirection, Finset.prod_const_one, mul_one]

end Hilbert16.AdditiveA
