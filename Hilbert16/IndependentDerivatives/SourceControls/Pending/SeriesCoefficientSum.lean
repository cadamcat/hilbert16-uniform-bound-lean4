import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.AlgebraSourceTransport
import Hilbert16.IndependentDerivatives.SourceControls.ArithmeticBackstep
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.ElementaryBackstep
import Hilbert16.IndependentDerivatives.SourceControls.InstalledSumTransport
import Hilbert16.IndependentDerivatives.SourceControls.SeriesSourceControls
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
/-! # Source controls for coefficient operations in band series

Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,356–402,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}

/- Induct on the original list. The empty fold uses factor one and the
installed zero supplier. At a cons use the exact head supplier and induction
hypothesis, taking the minimum at the two actual summand requests via
coefTailAdd_factorTransport. No uniform factor for an infinite list is used. -/
/-- A finite sum of actual coefficient tails retains their source controls. -/
theorem coefTailFiniteSum_source_controls {p : Fin m} {π : Space p.val}
    (xs : List (CoefTail C D p π)) (hxs : ∀ x ∈ xs, CoefTailSourceControls x) :
    CoefTailSourceControls (CoefTail.sum xs) := by
  induction xs with
  | nil =>
    exact ⟨fun _ => 1, fun _ => zero_lt_one, coefTailZero_factorTransport C D p π,
      zeroTail_backstep C D p π⟩
  | cons x xs ih =>
    rcases hxs x List.mem_cons_self with ⟨theta₁, hpos₁, hfac₁, hb₁⟩
    rcases ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)) with ⟨theta₂, hpos₂, hfac₂, hb₂⟩
    refine ⟨fun R =>
        min (theta₁ (summandRequest x.tail.atlas (CoefTail.sum xs).tail.atlas R))
          (theta₂ (summandRequest x.tail.atlas (CoefTail.sum xs).tail.atlas R)),
      fun R => lt_min (hpos₁ _) (hpos₂ _),
      coefTailAdd_factorTransport x (CoefTail.sum xs) theta₁ theta₂ hfac₁ hfac₂,
      sumTail_backstep _ _ hb₁ hb₂⟩

end Hilbert16.IndependentDerivatives
