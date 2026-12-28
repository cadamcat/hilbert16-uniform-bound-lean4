import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FormulaBaseSources
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
/-! # Uniform count of the original finite base source indices -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- The index is the finite dependent sum over the literal term positions.
Each fiber has cardinality at most B.sourceCount by B.source_count. Sum this
bound over Fin terms.length, retaining all repeated terms.
Source: 04-calculus.tex:407–452. -/
theorem FormulaBaseSourceData.card_index_le {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {B : UniformPacketBounds A E}
    {i : ι} {sign : Bool} {band : Fin m} {terms : List (FormulaSourceTerm C)}
    {direction : DefectDirection (n + k)}
    (D : FormulaBaseSourceData B i sign band terms direction) :
    Fintype.card D.Index ≤ terms.length * B.sourceCount := by
  have hcount (p : Fin terms.length) : (D.decomposition p).count ≤ B.sourceCount := by
    unfold FormulaBaseSourceData.decomposition
    exact B.source_count i sign band _ _ _ _ _
  calc
    Fintype.card D.Index
        = ∑ p : Fin terms.length, Fintype.card (Fin (D.decomposition p).count) := by
          rw [Fintype.card_sigma]
      _ = ∑ p : Fin terms.length, (D.decomposition p).count := by
          simp only [Fintype.card_fin]
      _ ≤ ∑ _p : Fin terms.length, B.sourceCount := by
          exact Finset.sum_le_sum fun p _ => hcount p
      _ = terms.length * B.sourceCount := by
          rw [Finset.sum_const_nat fun _ _ => rfl, Finset.card_fin]

end Hilbert16.ExponentialMonomial
