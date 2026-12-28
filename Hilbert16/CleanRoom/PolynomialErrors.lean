import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.PolynomialSubstitutionJets
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.CompactSubstitution
/-! # Precision after substitution in a finite Taylor polynomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor

variable {s : ℕ} {U D : Set (ComplexSpace s)} {f : ComplexSpace s → ℂ}

/-- The error of the substituted Taylor polynomial is bounded
by the input error times a common constant. The outer argument
and every weight are read on the same local neighborhood.
Source: `04-calculus.tex:245–285,288–313,632–652`. -/
theorem polynomial_errors (op : IsOpen U) (hol : AnalyticOnNhd ℂ f U)
    (compact : IsCompact D) (sub : D ⊆ U) {C : ℝ} (large : 1 ≤ C) (p r d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Y F G : ComplexSpace d → ComplexSpace s)
      {V : Set (ComplexSpace d)} {x : ComplexSpace d}, IsOpen V → x ∈ V →
      ContDiffOn ℝ (⊤ : ℕ∞) Y V → MapsTo Y V U → Y x ∈ D →
      ContDiffOn ℝ (⊤ : ℕ∞) F V → ContDiffOn ℝ (⊤ : ℕ∞) G V →
      (∀ j, ∀ w : List (ComplexDerivativeSlot d), 1 ≤ w.length → w.length ≤ r →
        ‖complexIndependentJet w (fun z => Y z j) x‖ ≤ C) →
      ∀ ε : ℝ, 0 ≤ ε →
      (∀ j, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
        ‖complexIndependentJet w (fun z => F z j) x‖ ≤ C ∧
        ‖complexIndependentJet w (fun z => G z j) x‖ ≤ C ∧
        ‖complexIndependentJet w (fun z => F z j - G z j) x‖ ≤ ε) →
      ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
        ‖complexIndependentJet w (fun z => polynomial p f (Y z) (F z) -
          polynomial p f (Y z) (G z)) x‖ ≤ B * ε := by
  let I := Σ l : Fin p, Fin l.val → Fin s
  let g (i : I) := fun y => (1 / (i.1.val.factorial : ℂ)) *
    analyticCoordinateJet (List.ofFn i.2) f y
  have analytic (i : I) : AnalyticOnNhd ℝ (g i) U := by
    intro y hy
    have h : AnalyticAt ℂ (g i) y :=
      analyticAt_const.mul (analyticCoordinateJet_on (List.ofFn i.2) hol y hy)
    exact h.restrictScalars
  obtain ⟨K,pos,coef⟩ := compact_composition g op analytic compact sub large r d
  refine ⟨substitutionJetConstant s p r K C,substitutionJetConstant_positive pos.le
    (zero_le_one.trans large),?_⟩
  intro Y F G V x openV mem sm inside range smF smG jets ε nn bound w size
  refine norm_independentJet_polynomial_substitution p r f Y F G openV mem
    (contDiffOn_pi.mp smF) (contDiffOn_pi.mp smG) ?_ pos.le large nn ?_
    (fun j u h => (bound j u h).1) (fun j u h => (bound j u h).2.1)
    (fun j u h => (bound j u h).2.2) w size
  · intro l hl color
    have smooth : ContDiffOn ℝ (⊤ : ℕ∞) (g ⟨⟨l,hl⟩,color⟩) U :=
      (analytic _).contDiffOn_of_completeSpace
    exact smooth.comp sm inside
  · exact fun l hl color => coef Y openV mem sm inside range jets ⟨⟨l,hl⟩,color⟩

#print axioms polynomial_errors

end Hilbert16.CleanRoom.Calculation
