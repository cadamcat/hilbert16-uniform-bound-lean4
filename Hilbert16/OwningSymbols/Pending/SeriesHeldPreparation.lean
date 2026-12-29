import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Pending.CoefficientHeldPreparation
/-! # Held preparation of the finite coefficients of a band series

Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:245–268,280–304,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols.TailSeries

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/-- Every coefficient of the selected series has a held preparation. -/
def HeldPreparation (x : TailSeries C D i hi) : Prop := ∀ a, (x.coef a).HeldPreparation

theorem zero_heldPreparation : (zero C D i hi).HeldPreparation :=
  fun _ => CoefTail.zero_heldPreparation

theorem later_heldPreparation {x : CoefTail C D (⟨i.val + 1, hi⟩ : Fin m) 0}
    (kept : x.HeldPreparation) : (later x).HeldPreparation := by
  intro a
  by_cases zero : a = 0
  · simp only [later, dif_pos zero]
    exact CoefTail.cast_heldPreparation kept
  · simp only [later, dif_neg zero]
    exact CoefTail.zero_heldPreparation

theorem constant_heldPreparation (c : ℂ) : (constant C D i hi c).HeldPreparation :=
  later_heldPreparation (CoefTail.const_heldPreparation c)

end Hilbert16.OwningSymbols.TailSeries
