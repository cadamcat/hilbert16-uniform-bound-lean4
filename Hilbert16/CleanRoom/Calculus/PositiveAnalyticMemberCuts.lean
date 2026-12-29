import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
/-! # Weighted children and parents from uniform transitions at chosen cuts

A packet's raw at a prefix is its transition remainder over a finite set of children plus the
weighted children of that set. The weighted child of an exponent `c` is therefore the difference
of the remainders over a set without `c` and over the same set with `c`. So two uniform
transitions of the packet at the prefix, whose cuts differ by the single child `c`, bound that
weighted child on the admitted owning fringe by the sum of their two exponential bounds, and a
parent is bounded by one remainder and its weighted children. On the fringe the scale is
positive, so bounds at budgets above a rate are bounds at that rate.
Source: `03-separation.tex:132–147`; `04-calculus.tex:101–109,280–313`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Evaluation

variable {R' : PacketRequest m n k b} {Tst : PacketTest F n b R'} {C' : PacketCore Tag F n b}
  (E : PacketEvaluation C' Tst)

/-- A parent is its remainder over a set of children plus the weighted children of the set. -/
theorem raw_jet_eq_remainder_add (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ)
    (T : Finset ℝ) (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (E.raw sign ⟨j.castSucc, α⟩).jet w z =
      transitionRemainderJet E ⟨sign, j, α, M⟩ T w z +
        ∑ c ∈ T, ((wordSplits w).map fun qp => transitionWeightJet E sign j c qp.1 z *
          (E.raw sign (PacketLabel.child j α c)).jet qp.2 z).sum := by
  unfold transitionRemainderJet
  ring

end Evaluation

section Family

variable {R' : PacketRequest m n k b} {ι : Type} {famT : ControlledPacketTests F b R' ι}
  {C' : PacketCore Tag F n b} {E : ∀ q, PacketEvaluation C' (famT.test q)}

/-- The scale of a band is positive on its fringe. -/
theorem scale_re_pos_of_fringe (q : ι) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((famT.test q).geometry.room sign j).fringe) :
    0 < (((famT.test q).geometry.determination sign j).scale j z).re :=
  (famT.test q).geometry.scale_re_positive (le_refl j)
    (((famT.test q).geometry.room sign j).belowSide_subset_domain
      (((famT.test q).geometry.room sign j).fringe_subset_belowSide hz))

/-- **A parent from a cut.** At a uniform transition, the parent is bounded on the fringe by the
transition's bound plus the weighted children of its cut. -/
theorem parent_norm_le_of_cut {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    {H : RateThreshold m} {K : ℝ} (U : UniformTransition famT E ⟨sign, j, α, M⟩ H K)
    (q : ι) (w : List (ComplexDerivativeSlot (n + k))) (hw : w ∈ R'.derivatives) {z : ℂ}
    (hz : z ∈ ((famT.test q).geometry.room sign j).fringe)
    (hr : (famT.test q).InWindow H z.re) :
    ‖((E q).raw sign ⟨j.castSucc, α⟩).jet w z‖ ≤
      K * Real.exp (-M * (((famT.test q).geometry.determination sign j).scale j z).re) +
        ∑ c ∈ U.truncation.terms,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E q) sign j c qp.1 z *
            ((E q).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ := by
  rw [raw_jet_eq_remainder_add (E q) sign j α M U.truncation.terms w z]
  exact (norm_add_le _ _).trans (add_le_add (uniformTransition_remainder_estimate U q w hw hz hr)
    (norm_sum_le _ _))

end Family

end Hilbert16.CleanRoom.PositiveAnalytic
