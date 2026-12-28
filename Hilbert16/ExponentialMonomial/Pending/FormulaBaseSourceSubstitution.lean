import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FormulaBaseSources
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
/-! # Substitution of the original finite base source sums -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Rewrite each atom defect by the exact_sum of its original base
decomposition, distribute its coefficient over the finite sum, and reindex
the literal list by Fin terms.length. The resulting dependent sum is exactly
D.Index and D.baseIndex; no source, cost or multiplicity is replaced.
Source: 04-calculus.tex:407–452. -/
theorem FormulaBaseSourceData.exact_sum {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {B : UniformPacketBounds A E}
    {i : ι} {sign : Bool} {band : Fin m} {terms : List (FormulaSourceTerm C)}
    {direction : DefectDirection (n + k)}
    (D : FormulaBaseSourceData B i sign band terms direction)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {z : ℂ} (hz : z ∈ (A.test i).admittedRegion B.threshold sign band .band)
    (used : ∀ p : Fin terms.length, (A.test i).SourceDemandAt terms[p].atom z) :
    (terms.map fun t => t.factor.eval v ((A.test i).input z) *
      liftedDefect (t.atom.evaluation (E i)) t.sourceWord direction z).sum =
        ∑ q : D.Index, D.value
          (fun p w => terms[p].factor.eval v ((A.test i).input w)) q z := by
  have hlist :
      (terms.map fun t => t.factor.eval v ((A.test i).input z) *
        liftedDefect (t.atom.evaluation (E i)) t.sourceWord direction z).sum =
      ∑ p : Fin terms.length,
        (terms.get p).factor.eval v ((A.test i).input z) *
          liftedDefect ((terms.get p).atom.evaluation (E i))
            (terms.get p).sourceWord direction z := by
    conv_lhs => rw [← List.ofFn_get terms]
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply]
  rw [hlist]
  trans ∑ p : Fin terms.length, ∑ r : Fin (D.decomposition p).count,
      terms[p].factor.eval v ((A.test i).input z) *
        ((D.decomposition p).source r).value z
  · refine Finset.sum_congr rfl fun p _ => ?_
    have hidx : terms.get p = terms[p] := by
      simp [List.get_eq_getElem, Fin.getElem_fin]
    rw [hidx, (D.decomposition p).exact_sum z ⟨hz, used p⟩, Finset.mul_sum]
  · rw [← Fintype.sum_sigma']
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold FormulaBaseSourceData.value FormulaBaseSourceData.baseIndex
      PacketSourceIndex.term
    rfl

end Hilbert16.ExponentialMonomial
