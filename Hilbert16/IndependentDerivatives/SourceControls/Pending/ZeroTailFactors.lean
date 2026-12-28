import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.IndependentDerivatives.SourceControls.ZeroTail
import Hilbert16.OwningSymbols.Tails
/-! # Source factors and canonical transitions for the literal zero tail -/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The common precision and reserve are copied from B. Source retention is
vacuous because every source list has count zero. Every transition uses the
literal sourcePrefixTruncation from the original zero-tail construction.
Source: 03-separation.tex:174–204; 04-calculus.tex:101–127,403–489. -/
theorem zeroTailBoundsOf_factor_output (C : PacketCore Tag F n b)
    (p : Fin m) (π : Space p.val) (R : PacketRequest m n k b)
    {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) (back : R.backstep ≤ W.backstep) :
    TailSourceFactorOutput B (zeroTailBoundsOf C p π R A E B back).toTailLabelBoundsOn 1 ∧
      ∀ t ht, ((zeroTailBoundsOf C p π R A E B back).transition t ht).truncation =
        sourcePrefixTruncation (zeroTailAtlasOf C).tree
          t.sign t.band t.prefixValues t.budget := by
  refine ⟨{
    factor_nonnegative := zero_le_one
    common_precision := by
      rw [one_mul]
      exact le_rfl
    reserve_dominates := ⟨B.joinReserve, le_rfl, B.joinReserve_lt_one,
      fun _ _ _ _ _ _ _ _ q => Fin.elim0 q⟩
    sources_retained := ?_ }, ?_⟩
  · intro i sign j α ha word hw direction q
    exact Fin.elim0 q
  · intro t ht
    rfl

end Hilbert16.IndependentDerivatives
