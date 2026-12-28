import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.Tails
/-! # Source factors for the literal constant-tail bounds

Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The common precision and reserve are copied from the differentiated input.
Every source list is empty, so source retention is vacuous.
Proof sketch: construct the output certificate; simplify `1 * B.sourcePrecision`
for common precision and use reflexivity for the reserve inequality. Eliminate
the source index with `Fin.elim0` after unfolding `constTailBoundsOf`.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,403–489. -/
theorem constTailBoundsOf_factor_output (C : PacketCore Tag F n b)
    (p : Fin m) (π : Space p.val) (c : ℂ)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R)
    {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) (back : R.backstep ≤ W.backstep) :
    TailSourceFactorOutput B
      (constTailBoundsOf C p π c R hR A E B back).toTailLabelBoundsOn 1 := by
  refine {
    factor_nonnegative := zero_le_one
    common_precision := by
      rw [one_mul]
      exact le_rfl
    reserve_dominates := ⟨B.joinReserve, le_rfl, B.joinReserve_lt_one,
      fun _ _ _ _ _ _ _ _ q => Fin.elim0 q⟩
    sources_retained := ?_ }
  intro i sign j α ha word hw direction q
  exact Fin.elim0 q

end Hilbert16.IndependentDerivatives
