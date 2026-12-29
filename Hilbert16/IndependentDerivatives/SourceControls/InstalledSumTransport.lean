import Hilbert16.IndependentDerivatives.SourceControls.Pending.FiniteSumTailFactors
/-! # Source suppliers for installed zero and finite coefficient sums

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The installed zero coefficient selects the literal zero core, whose full
bounds retain the input source precision and reserve with factor one. -/
theorem coefTailZero_factorTransport (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) :
    TailFactorTransport (CoefTail.zero C D p π).tail (fun _ => 1) :=
  zeroTail_factorTransport C D p π

/-- The installed finite sum folds the literal zero and addition constructors.
Its positive source factor is fixed at the actual recursive summand requests
before the family, and its certificate uses the same full output bounds. -/
theorem coefTailSum_source_controls (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (xs : List (CoefTail C D p π))
    (theta : CoefTail C D p π → PacketRequest m n k b → ℝ)
    (hpositive : ∀ x ∈ xs, ∀ R, 0 < theta x R)
    (hfactor : ∀ x ∈ xs, TailFactorTransport x.tail (theta x)) :
    (∀ R, 0 < finiteSumSourceFactor C D p π theta xs R) ∧
      TailFactorTransport (CoefTail.sum xs).tail
        (finiteSumSourceFactor C D p π theta xs) :=
  finiteSumCoefOf_source_controls C D p π xs theta hpositive hfactor

end Hilbert16.IndependentDerivatives
