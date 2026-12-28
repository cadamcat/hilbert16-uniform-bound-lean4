import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.SubJetBounds
/-!
# Jets of a coordinate function

A coordinate function has its value as its jet along the empty word, a unit
or zero first derivative, and vanishing higher jets.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {d : ℕ}

private theorem fderiv_coord (j : Fin d) (x : ComplexSpace d) :
    fderiv ℝ (fun y : ComplexSpace d => y j) x =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) j) :=
  (hasFDerivAt_apply j x).fderiv

private theorem coord_jet_const (j : Fin d) :
    ∀ (s : ComplexDerivativeSlot d) (t : List (ComplexDerivativeSlot d)),
      ∃ c : ℂ, complexIndependentJet (s :: t) (fun y : ComplexSpace d => y j) = (fun _ => c) ∧
        ‖c‖ ≤ 1 := by
  intro s t
  induction t generalizing s with
  | nil =>
    obtain ⟨j', im⟩ := s
    refine ⟨(Pi.single j' (if im then Complex.I else (1 : ℂ)) : ComplexSpace d) j, ?_, ?_⟩
    · funext x
      change fderiv ℝ (fun y : ComplexSpace d => y j) x _ = _
      rw [fderiv_coord]
      rfl
    · by_cases h : j = j'
      · subst h
        simp only [Pi.single_eq_same]
        split_ifs <;> simp
      · simp [Pi.single_eq_of_ne h]
  | cons s' t ih =>
    obtain ⟨c, hc, _⟩ := ih s'
    obtain ⟨j', im⟩ := s
    refine ⟨0, ?_, by simp⟩
    funext x
    change fderiv ℝ (complexIndependentJet (s' :: t) fun y : ComplexSpace d => y j) x _ = 0
    rw [hc, fderiv_const_apply]
    rfl

/-- The jets of a coordinate function along the sublists of any word. -/
theorem subJetBound_coord (j : Fin d) (x : ComplexSpace d) (w : List (ComplexDerivativeSlot d)) :
    SubJetBound (fun y : ComplexSpace d => y j) x w (max ‖x j‖ 1) := by
  intro v _
  cases v with
  | nil => exact le_max_left _ _
  | cons s t =>
    obtain ⟨c, hc, hc1⟩ := coord_jet_const j s t
    rw [hc]
    exact hc1.trans (le_max_right _ _)

end Hilbert16.ExponentialMonomial
