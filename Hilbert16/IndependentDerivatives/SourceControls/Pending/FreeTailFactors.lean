import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.FreeTail
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Tails
/-! # Source factors of the constant free-node tail

Source: 04-calculus.tex:101–127,356–363.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The literal free-tail bounds select the input common precision and reserve.
For the factor certificate, use one_mul on the copied common precision and
reflexivity on the reserve. Every source index is in Fin 0, so eliminate it.
The remaining metadata equalities are literal projections.
Source: 04-calculus.tex:101–127,356–363. -/
theorem freeTailBoundsOf_factor_output {C : PacketCore Tag F n b} {i : Fin m}
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l))
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i 0 R)
    (W : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) (back : R.backstep ≤ W.backstep) :
    TailSourceFactorOutput B
        (freeTailBoundsOf slot l hl V R hR W A E B back).toTailLabelBoundsOn 1 ∧
      (freeTailBoundsOf slot l hl V R hR W A E B back).sourcePrecision = B.sourcePrecision ∧
      (freeTailBoundsOf slot l hl V R hR W A E B back).sourceCount = 0 ∧
      (freeTailBoundsOf slot l hl V R hR W A E B back).lossFactor = 0 ∧
      (freeTailBoundsOf slot l hl V R hR W A E B back).lossOffset = 0 := by
  refine ⟨{
    factor_nonnegative := zero_le_one
    common_precision := by
      rw [one_mul]
      exact le_rfl
    reserve_dominates := ⟨B.joinReserve, le_rfl, B.joinReserve_lt_one,
      fun _ _ _ _ _ _ _ _ q => Fin.elim0 q⟩
    sources_retained := fun _ _ _ _ _ _ _ _ q => Fin.elim0 q }, rfl, rfl, rfl, rfl⟩

end Hilbert16.IndependentDerivatives
