import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberTransitions
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Weighted children and parents from uniform transitions at chosen cuts

A packet's raw at a prefix is its transition remainder over a finite set of children plus the
weighted children of that set. The weighted child of an exponent `c` is therefore the difference
of the remainders over a set without `c` and over the same set with `c`. So two uniform
transitions of the packet at the prefix, whose cuts differ by the single child `c`, bound that
weighted child on the admitted owning fringe by the sum of their two exponential bounds, and a
parent is bounded by one remainder and its weighted children. On the fringe the scale is
positive, so bounds at budgets above a rate are bounds at that rate.
Source: `03-separation.tex:132–147`; `04-calculus.tex:101–109,280–313`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Evaluation

variable {R' : PacketRequest m n k b} {Tst : PacketTest F n b R'} {C' : PacketCore Tag F n b}
  (E : PacketEvaluation C' Tst)

/-- The weighted child of an exponent outside a set of children is the remainder over the set
minus the remainder over the set with that child; the budgets do not enter the remainders. -/
theorem weightedChild_eq_sub (sign : Bool) (j : Fin m) (α : Space j.val) (M₁ M₂ : ℝ)
    {T₁ : Finset ℝ} {c : ℝ} (hc : c ∉ T₁) (w : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((wordSplits w).map fun qp => transitionWeightJet E sign j c qp.1 z *
      (E.raw sign (PacketLabel.child j α c)).jet qp.2 z).sum =
    transitionRemainderJet E ⟨sign, j, α, M₁⟩ T₁ w z -
      transitionRemainderJet E ⟨sign, j, α, M₂⟩ (insert c T₁) w z := by
  have hsd : insert c T₁ \ T₁ = {c} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · rintro rfl
      exact ⟨Or.inl rfl, hc⟩
  have h := transitionRemainderJet_enlarge E ⟨sign, j, α, M₁⟩ (Finset.subset_insert c T₁) w z
  dsimp only at h
  rw [hsd, Finset.sum_singleton] at h
  have h2 : transitionRemainderJet E ⟨sign, j, α, M₂⟩ (insert c T₁) w z =
      transitionRemainderJet E ⟨sign, j, α, M₁⟩ (insert c T₁) w z := rfl
  rw [h2, h]
  ring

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

/-- Two exponential bounds at budgets above a rate give one bound at that rate where the scale is
nonnegative. -/
theorem exp_bounds_le_rate {K₁ K₂ M₁ M₂ β Z : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (h₁ : β ≤ M₁)
    (h₂ : β ≤ M₂) (hZ : 0 ≤ Z) :
    K₁ * Real.exp (-M₁ * Z) + K₂ * Real.exp (-M₂ * Z) ≤ (K₁ + K₂) * Real.exp (-β * Z) := by
  have e₁ : Real.exp (-M₁ * Z) ≤ Real.exp (-β * Z) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have e₂ : Real.exp (-M₂ * Z) ≤ Real.exp (-β * Z) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have := add_le_add (mul_le_mul_of_nonneg_left e₁ hK₁) (mul_le_mul_of_nonneg_left e₂ hK₂)
  linarith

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

/-- **A weighted child from two cuts.** Two uniform transitions at one prefix whose cuts differ
by the single child `c` bound the weighted child of `c` on the fringe, where both are ready, by
the sum of their exponential bounds. -/
theorem weightedChild_norm_le_of_cuts {sign : Bool} {j : Fin m} {α : Space j.val}
    {M₁ M₂ : ℝ} {H₁ H₂ : RateThreshold m} {K₁ K₂ : ℝ}
    (U₁ : UniformTransition famT E ⟨sign, j, α, M₁⟩ H₁ K₁)
    (U₂ : UniformTransition famT E ⟨sign, j, α, M₂⟩ H₂ K₂) {c : ℝ}
    (hc : c ∉ U₁.truncation.terms) (h₂ : U₂.truncation.terms = insert c U₁.truncation.terms)
    (q : ι) (w : List (ComplexDerivativeSlot (n + k))) (hw : w ∈ R'.derivatives) {z : ℂ}
    (hz : z ∈ ((famT.test q).geometry.room sign j).fringe)
    (hr₁ : (famT.test q).InWindow H₁ z.re) (hr₂ : (famT.test q).InWindow H₂ z.re) :
    ‖((wordSplits w).map fun qp => transitionWeightJet (E q) sign j c qp.1 z *
      ((E q).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ ≤
      K₁ * Real.exp (-M₁ * (((famT.test q).geometry.determination sign j).scale j z).re) +
      K₂ * Real.exp (-M₂ * (((famT.test q).geometry.determination sign j).scale j z).re) := by
  rw [weightedChild_eq_sub (E q) sign j α M₁ M₂ hc w z, ← h₂]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact uniformTransition_remainder_estimate U₁ q w hw hz hr₁
  · exact uniformTransition_remainder_estimate U₂ q w hw hz hr₂

/-- **A weighted child at a rate.** With both budgets at least `β` the weighted child of `c` is at
most the sum of the two constants times `exp (-β Z)`. -/
theorem weightedChild_norm_le_rate {sign : Bool} {j : Fin m} {α : Space j.val}
    {M₁ M₂ : ℝ} {H₁ H₂ : RateThreshold m} {K₁ K₂ : ℝ}
    (U₁ : UniformTransition famT E ⟨sign, j, α, M₁⟩ H₁ K₁)
    (U₂ : UniformTransition famT E ⟨sign, j, α, M₂⟩ H₂ K₂) {c β : ℝ}
    (hc : c ∉ U₁.truncation.terms) (h₂ : U₂.truncation.terms = insert c U₁.truncation.terms)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hβ₁ : β ≤ M₁) (hβ₂ : β ≤ M₂)
    (q : ι) (w : List (ComplexDerivativeSlot (n + k))) (hw : w ∈ R'.derivatives) {z : ℂ}
    (hz : z ∈ ((famT.test q).geometry.room sign j).fringe)
    (hr₁ : (famT.test q).InWindow H₁ z.re) (hr₂ : (famT.test q).InWindow H₂ z.re) :
    ‖((wordSplits w).map fun qp => transitionWeightJet (E q) sign j c qp.1 z *
      ((E q).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ ≤
      (K₁ + K₂) * Real.exp (-β * (((famT.test q).geometry.determination sign j).scale j z).re) :=
  (weightedChild_norm_le_of_cuts U₁ U₂ hc h₂ q w hw hz hr₁ hr₂).trans
    (exp_bounds_le_rate hK₁ hK₂ hβ₁ hβ₂ (scale_re_pos_of_fringe q hz).le)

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

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.weightedChild_norm_le_rate
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.parent_norm_le_of_cut
