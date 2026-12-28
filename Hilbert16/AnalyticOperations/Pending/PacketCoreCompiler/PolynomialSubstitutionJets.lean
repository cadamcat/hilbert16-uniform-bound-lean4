import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Differentiated substitution error of the finite colored Taylor polynomial -/

noncomputable section

namespace Hilbert16.AnalyticOperations.ArgumentTaylor

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
open scoped BigOperators

/-- A finite prefactor independent of the size of the substituted error. -/
def substitutionJetConstant (s N r : ℕ) (K M : ℝ) : ℝ :=
  1 + ∑ p ∈ Finset.range N,
    (s : ℝ) ^ p * ((2 : ℝ) ^ r * K * p * ((2 : ℝ) ^ r * M) ^ p)

theorem substitutionJetConstant_positive {s N r : ℕ} {K M : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) : 0 < substitutionJetConstant s N r K M := by
  unfold substitutionJetConstant
  positivity

/-- Replacing each increment by a nearby smooth increment preserves a
small difference factor in every requested independent derivative word.
The coefficient hypotheses concern the actual outer tuple and include
the original factorial normalization. -/
theorem norm_independentJet_polynomial_substitution {d s : ℕ}
    (N r : ℕ) (f : ComplexSpace s → ℂ)
    (Y F G : ComplexSpace d → ComplexSpace s)
    {U : Set (ComplexSpace d)} (hU : IsOpen U) {x : ComplexSpace d} (hx : x ∈ U)
    (hF : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => F z i) U)
    (hG : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => G z i) U)
    (hC : ∀ p < N, ∀ color : Fin p → Fin s,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn color) f (Y z)) U)
    {K M ε : ℝ} (hK : 0 ≤ K) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hcoeff : ∀ p < N, ∀ color : Fin p → Fin s,
      ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
        ‖complexIndependentJet w (fun z => (1 / (p.factorial : ℂ)) *
          analyticCoordinateJet (List.ofFn color) f (Y z)) x‖ ≤ K)
    (hboundF : ∀ i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun z => F z i) x‖ ≤ M)
    (hboundG : ∀ i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun z => G z i) x‖ ≤ M)
    (hdiff : ∀ i, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun z => F z i - G z i) x‖ ≤ ε)
    (word : List (ComplexDerivativeSlot d)) (hw : word.length ≤ r) :
    ‖complexIndependentJet word (fun z =>
      polynomial N f (Y z) (F z) - polynomial N f (Y z) (G z)) x‖ ≤
        substitutionJetConstant s N r K M * ε := by
  classical
  let term (p : ℕ) (color : Fin p → Fin s) (z : ComplexSpace d) : ℂ :=
    ((1 / (p.factorial : ℂ)) * analyticCoordinateJet (List.ofFn color) f (Y z)) *
      ((∏ q : Fin p, F z (color q)) - ∏ q : Fin p, G z (color q))
  have hsmooth : ∀ p < N, ∀ color : Fin p → Fin s,
      ContDiffOn ℝ (⊤ : ℕ∞) (term p color) U := by
    intro p hp color
    exact (hC p hp color).mul
      ((contDiffOn_prod (fun q _ => hF (color q))).sub
        (contDiffOn_prod (fun q _ => hG (color q))))
  have hterm : ∀ p < N, ∀ color : Fin p → Fin s,
      ‖complexIndependentJet word (term p color) x‖ ≤
        ((2 : ℝ) ^ r * K * p * ((2 : ℝ) ^ r * M) ^ p) * ε := by
    intro p hp color
    have hprod := norm_independentJet_finprod_sub_uniform
      (Finset.univ : Finset (Fin p)) (fun q z => F z (color q))
      (fun q z => G z (color q)) hU (fun q _ => hF (color q))
      (fun q _ => hG (color q)) hM hε hx
      (fun q _ => hboundF (color q)) (fun q _ => hboundG (color q))
      (fun q _ => hdiff (color q))
    simp only [Finset.card_univ, Fintype.card_fin] at hprod
    exact (norm_independentJet_mul_uniform hU (hC p hp color)
      ((contDiffOn_prod (fun q _ => hF (color q))).sub
        (contDiffOn_prod (fun q _ => hG (color q)))) hK (by positivity) hx
      (hcoeff p hp color) hprod word hw).trans_eq (by ring)
  have hid : (fun z => polynomial N f (Y z) (F z) - polynomial N f (Y z) (G z)) =
      fun z => ∑ p ∈ Finset.range N, ∑ color : Fin p → Fin s, term p color z := by
    funext z
    simp only [polynomial, term, ← Finset.sum_sub_distrib, ← mul_sub,
      Finset.mul_sum, mul_assoc]
  rw [hid]
  apply (complexIndependentJet_finsum_norm (Finset.range N)
    (fun p z => ∑ color : Fin p → Fin s, term p color z) U hU
    (fun p hp => smooth_jets_differentiable _ _ hU
      (ContDiffOn.sum (fun color _ => hsmooth p (Finset.mem_range.mp hp) color)))
    word x hx).trans
  have hsum : (∑ p ∈ Finset.range N,
      ‖complexIndependentJet word (fun z => ∑ color : Fin p → Fin s, term p color z) x‖) ≤
      (∑ p ∈ Finset.range N,
        (s : ℝ) ^ p * ((2 : ℝ) ^ r * K * p * ((2 : ℝ) ^ r * M) ^ p)) * ε := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    apply (complexIndependentJet_finsum_norm Finset.univ (term p) U hU
      (fun color _ => smooth_jets_differentiable _ _ hU
        (hsmooth p (Finset.mem_range.mp hp) color)) word x hx).trans
    calc
      _ ≤ ∑ _color : Fin p → Fin s,
          ((2 : ℝ) ^ r * K * p * ((2 : ℝ) ^ r * M) ^ p) * ε :=
        Finset.sum_le_sum (fun color _ => hterm p (Finset.mem_range.mp hp) color)
      _ = _ := by simp [mul_assoc]
  apply hsum.trans
  unfold substitutionJetConstant
  nlinarith

end Hilbert16.AnalyticOperations.ArgumentTaylor
