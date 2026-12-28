import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.FiniteSumCoefficients
import Hilbert16.IndependentDerivatives.SourceControls.SumTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.IndependentDerivatives.SourceControls.ZeroTailTransport
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
/-! # Retained source factors of a literal finite coefficient sum

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Induct on the list. Use the factor-one zero supplier in the empty case.
At a cons, apply sumCoefOf_factorTransport to the head and the induction
supplier; unfolding the recursive factor gives exactly its two minima at
the common summand request. Positivity follows from the same induction.
Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489. -/
theorem finiteSumCoefOf_source_controls (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (xs : List (CoefTail C D p π))
    (theta : CoefTail C D p π → PacketRequest m n k b → ℝ)
    (hpositive : ∀ x ∈ xs, ∀ R, 0 < theta x R)
    (hfactor : ∀ x ∈ xs, TailFactorTransport x.tail (theta x)) :
    (∀ R, 0 < finiteSumSourceFactor C D p π theta xs R) ∧
      TailFactorTransport (finiteSumCoefOf C D p π xs).tail
        (finiteSumSourceFactor C D p π theta xs) := by
  induction xs with
  | nil =>
    refine ⟨fun _ => zero_lt_one, zeroTail_factorTransport C D p π⟩
  | cons x xs ih =>
    have hpos_tail : ∀ y ∈ xs, ∀ R, 0 < theta y R :=
      fun y hy => hpositive y (List.mem_cons_of_mem x hy)
    have hfac_tail : ∀ y ∈ xs, TailFactorTransport y.tail (theta y) :=
      fun y hy => hfactor y (List.mem_cons_of_mem x hy)
    have ih_res := ih hpos_tail hfac_tail
    have hpos_x : ∀ R, 0 < theta x R :=
      hpositive x List.mem_cons_self
    have hfac_x : TailFactorTransport x.tail (theta x) :=
      hfactor x List.mem_cons_self
    refine ⟨fun R => ?_, ?_⟩
    · dsimp [finiteSumSourceFactor]
      exact lt_min (hpos_x _) (ih_res.1 _)
    · exact sumCoefOf_factorTransport x (finiteSumCoefOf C D p π xs)
        (theta x) (finiteSumSourceFactor C D p π theta xs) hfac_x ih_res.2

end Hilbert16.IndependentDerivatives
