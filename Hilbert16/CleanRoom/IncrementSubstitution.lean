import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.PolynomialErrors
/-! # Substitution of a weighted child expansion for a strict increment -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.AnalyticOperations.ArgumentTaylor

variable {s : ℕ} {U D : Set (ComplexSpace s)} {f : ComplexSpace s → ℂ}

/-- It suffices to bound the actual endpoint jets and the
error in their difference. The approximation itself has a
bound obtained by the triangle inequality.
Source: `04-calculus.tex:245–285,288–313,632–652`. -/
theorem increment_substitution (op : IsOpen U) (hol : AnalyticOnNhd ℂ f U)
    (compact : IsCompact D) (sub : D ⊆ U) {C : ℝ} (pos : 0 ≤ C) (p r d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Y F G : ComplexSpace d → ComplexSpace s)
      {V : Set (ComplexSpace d)} {x : ComplexSpace d}, IsOpen V → x ∈ V →
      ContDiffOn ℝ (⊤ : ℕ∞) Y V → MapsTo Y V U → Y x ∈ D →
      ContDiffOn ℝ (⊤ : ℕ∞) F V → ContDiffOn ℝ (⊤ : ℕ∞) G V →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      (∀ j, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
        ‖complexIndependentJet w (fun z => Y z j) x‖ ≤ C ∧
        ‖complexIndependentJet w (fun z => F z j) x‖ ≤ C ∧
        ‖complexIndependentJet w (fun z => F z j) x -
          complexIndependentJet w (fun z => G z j) x‖ ≤ ε) →
      ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
        ‖complexIndependentJet w (fun z => polynomial p f (Y z) (F z) -
          polynomial p f (Y z) (G z)) x‖ ≤ B * ε := by
  obtain ⟨B,hB,applyBound⟩ :=
    polynomial_errors op hol compact sub (show 1 ≤ C + 1 by linarith) p r d
  refine ⟨B,hB,?_⟩
  intro Y F G V x openV mem sm inside range smF smG ε nn small jets
  refine applyBound Y F G openV mem sm inside range smF smG
    (fun j w _ le => (jets j w le).1.trans (le_add_of_nonneg_right zero_le_one))
    ε nn ?_
  intro j w hw
  obtain ⟨_,bound,diff⟩ := jets j w hw
  rw [independentJet_sub_smooth openV (contDiffOn_pi.mp smF j) (contDiffOn_pi.mp smG j) w mem]
  refine ⟨bound.trans (le_add_of_nonneg_right zero_le_one),?_,diff⟩
  have tr := norm_sub_le (complexIndependentJet w (fun z => F z j) x)
    (complexIndependentJet w (fun z => F z j) x - complexIndependentJet w (fun z => G z j) x)
  rw [sub_sub_cancel] at tr
  exact tr.trans (add_le_add bound (diff.trans small))

#print axioms increment_substitution

end Hilbert16.CleanRoom.Calculation
