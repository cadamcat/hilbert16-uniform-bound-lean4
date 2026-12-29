import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCleanedRemainder
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFiberTerms
/-! # The increment of the zero prefixes along every word

The zero prefix of a band minus the zero prefix of the next band is, along every word, the remainder of the transition
over the zero child and the positive terms plus the weighted positive children: the weight of the zero child has no
derivatives (`PositiveAnalytic.zero_prefix_sub_next_zero`). With the cleaned transitions of the members and their weighted
positive children at half the least positive child exponent, the increment is exponentially small at a gap fixed by the
trees, for every member and every word up to the request's longest (`PositiveAnalytic.zero_prefix_increment_words`).
Source: `03-separation.tex:132–147`; `04-calculus.tex:245–313,494–499`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The zero prefix of a band minus the zero prefix of the next band is the remainder over the zero child and a set of
nonzero children plus their weighted children, along every word. -/
theorem zero_prefix_sub_next_zero {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation K T) (sign : Bool) (j : Fin m) (Mb : ℝ) (P : Finset ℝ) (hP : (0 : ℝ) ∉ P)
    (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (Ev.raw sign ⟨j.castSucc, 0⟩).jet w z - (Ev.raw sign ⟨⟨j.val + 1, by omega⟩, 0⟩).jet w z =
      transitionRemainderJet Ev ⟨sign, j, 0, Mb⟩ (insert 0 P) w z +
        ∑ c ∈ P, ((wordSplits w).map fun qp => transitionWeightJet Ev sign j c qp.1 z *
          (Ev.raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum := by
  classical
  rw [← child_zero_zero j]
  unfold transitionRemainderJet
  rw [Finset.sum_insert hP]
  have h0 := wordSplits_transitionWeightJet_zero Ev sign j w z
    (fun w => (Ev.raw sign (PacketLabel.child j 0 0)).jet w z)
  dsimp only at h0 ⊢
  rw [h0]
  ring

variable {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {O R' : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

end Hilbert16.CleanRoom.PositiveAnalytic
