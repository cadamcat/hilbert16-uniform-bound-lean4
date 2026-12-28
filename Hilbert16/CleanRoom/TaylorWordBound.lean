import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorExpansion
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.WeightedProductJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.GroupChildren
import Hilbert16.CleanRoom.PolynomialErrors
/-! # The unused Taylor words retain their full owning precision -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations.ArgumentTaylor

variable {s d p r : ℕ} {children : Fin s → Finset ℝ}

/-- The chosen cutoff exceeds the requested budget by at least
one. Divide this fixed reserve among all factors in the word.
Source: `04-calculus.tex:245–285,288–313,632–652`. -/
theorem word_bound (v : FiniteTaylorIndex children p)
    {budget loss T : ℝ} (tail : max 0 budget + 1 ≤ finiteTaylorExponent v)
    (pos : 0 ≤ loss) (reserve : (p : ℝ) * loss ≤ 1) (far : 0 ≤ T)
    (g : ComplexSpace d → ℂ) (h : Fin v.1.val → ComplexSpace d → ℂ)
    {U : Set (ComplexSpace d)} (op : IsOpen U) {x : ComplexSpace d} (mem : x ∈ U)
    (sg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (sh : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (h i) U)
    {L M : ℝ} (hg : 0 ≤ L) (hh : 0 ≤ M)
    (coeff : ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w g x‖ ≤ L)
    (letter : ∀ i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (h i) x‖ ≤ M * Real.exp (-((v.2.2 i).val - loss) * T))
    (w : List (ComplexDerivativeSlot d)) (size : w.length ≤ r) :
    ‖complexIndependentJet w (fun z => g z * ∏ i, h i z) x‖ ≤
      ((2 : ℝ)^r * L * ((2 : ℝ)^r * M)^v.1.val) * Real.exp (-budget * T) := by
  have prod := norm_independentJet_finprod_exponential Finset.univ h (fun i => (v.2.2 i).val)
    op (fun i _ => sh i) mem (r := r) hh (η := loss) (S := T) (fun i _ => letter i)
  simp only [Finset.card_univ,Fintype.card_fin] at prod
  apply (norm_independentJet_mul_uniform op sg (contDiffOn_prod (fun i _ => sh i))
    hg (by positivity : 0 ≤ ((2 : ℝ)^r * M)^v.1.val *
      Real.exp (-(finiteTaylorExponent v - (v.1.val : ℝ) * loss) * T))
    mem coeff prod w size).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have length : (v.1.val : ℝ) ≤ p := by exact_mod_cast v.1.isLt.le
  have used := (mul_le_mul_of_nonneg_right length pos).trans reserve
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by linarith [le_max_right (0 : ℝ) budget]) far)

#print axioms word_bound

end Hilbert16.CleanRoom.Calculation
