import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.WordPairExchange
import Hilbert16.PacketCalculus.SourceProductPairs
/-! # The full weighted jet of two finite source expansions -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem probe_list_sum_finset_comm {ι κ : Type} (l : List ι) (s : Finset κ)
    (f : ι → κ → ℂ) :
    (l.map fun x => ∑ i ∈ s, f x i).sum = ∑ i ∈ s, (l.map fun x => f x i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/- Source: 04-calculus.tex:299–309.
Distribute both finite child sums through the outer split-word convolution.
For each actual pair apply wordSplits_weight_pair_exchange and identify the
weight convolution by transitionWeightJet_add on hz. The coefficient functions
are indexed by the attached ORIGINAL sets; no extension or zero default is
needed. Interchange finite list/Finset sums without erasing multiplicities.
-/
/-- Multiplying the two finite weighted expansions gives the full pair jet
sum at the combined exponent, before any retained/omitted filtering.
Source: 04-calculus.tex:299–309. -/
theorem finiteWeightedSourceExpansion_product
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (leftSet rightSet : Finset ℝ)
    (left : leftSet → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (right : rightSet → List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign j).domain) :
    ((wordSplits word).map fun uv =>
      (∑ a ∈ leftSet.attach, ((wordSplits uv.1).map fun vw =>
        transitionWeightJet E sign j a.val vw.1 z * left a vw.2).sum) *
      (∑ c ∈ rightSet.attach, ((wordSplits uv.2).map fun vw =>
        transitionWeightJet E sign j c.val vw.1 z * right c vw.2).sum)).sum =
      ∑ a ∈ leftSet.attach, ∑ c ∈ rightSet.attach,
        polySourceWeightedPairJet E sign j (a.val + c.val) (left a) (right c) word z := by
  simp only [Finset.sum_mul_sum, probe_list_sum_finset_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  rw [wordSplits_weight_pair_exchange word
    (fun w => transitionWeightJet E sign j a.val w z)
    (fun w => transitionWeightJet E sign j c.val w z) (left a) (right c)]
  unfold polySourceWeightedPairJet
  apply list_sum_congr
  intro uv _
  rw [transitionWeightJet_add E sign j a.val c.val uv.1 hz, List.sum_map_mul_left]

end Hilbert16.PacketCalculus.SourceAlgebra
