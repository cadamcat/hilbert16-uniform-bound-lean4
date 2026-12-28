import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundSupport
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveSupport
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorsWithinBasic
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Factors occurring in complete finite terminal expansions -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m d k : ℕ}

/-- Zero-prefix children and all children of factors in the original terms. -/
def deepChildFactorSet (K : BandChildren m d) (terms : List (TaylorTerm m d)) :
    Finset (Fin m × Space (d + 1)) :=
  backgroundChildFactorSet K ∪ (termFactors terms).biUnion fun f =>
    (K.kids f.1 f.2).image fun a => (f.1, Fin.snoc f.2 a)

/-- The original complete finite atlas product uses only paid children. -/
theorem BandExpansion.factorProduct_factorsWithin_deep (K : BandChildren m d)
    (terms : List (TaylorTerm m d)) (τ : TaylorTerm m d) (hτ : τ ∈ terms) :
    TaylorSeries.FactorsWithin (deepChildFactorSet K terms) (factorProduct K τ) := by
  have hfold : ∀ fs : List (Fin m × Space d), (∀ f ∈ fs, f ∈ termFactors terms) →
      TaylorSeries.FactorsWithin (deepChildFactorSet K terms)
        (fs.foldr (fun f acc => TaylorSeries.mul (factorSeries K f.1 f.2) acc) TaylorSeries.one) := by
    intro fs
    induction fs with
    | nil => intro _; exact (TaylorSeries.factorsWithin_basic _).1
    | cons f fs ih =>
      intro hfs
      apply (TaylorSeries.factorsWithin_basic _).2.2.2.1 _ _ ?_
        (ih fun g hg => hfs g (List.mem_cons_of_mem f hg))
      intro p hp g hg
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      simp only [TaylorTerm.factor, List.mem_singleton] at hg
      subst g
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f, hfs f List.mem_cons_self, Finset.mem_image.mpr ⟨a, Finset.mem_toList.mp ha, rfl⟩⟩)
  exact hfold τ.factors (fun f hf => mem_termFactors hτ hf)

/-- At the terminal band no later-rate series introduces other factors,
even when the cutoff is nonpositive. -/
theorem BandExpansion.positiveExpansion_factorsWithin_terminal (F : FlagSignature m k)
    (K : BandChildren m d) (hm : d + 1 = m) (M : ℝ) (τ : TaylorTerm m d) :
    TaylorSeries.FactorsWithin (backgroundChildFactorSet K) (positiveExpansion F K M τ) := by
  have hl : ∀ l : Fin m, ¬d < l.val := fun l => by have := l.isLt; omega
  have hnil : ((List.finRange m).flatMap fun l =>
      if d < l.val then TaylorSeries.smul (-(τ.rate l : ℂ)) (rateDifference F K M l) else []) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro l _
    exact ite_eq_right (hl l)
  rw [positiveExpansion, hnil, TaylorSeries.expTrunc_nil, TaylorSeries.mulTrunc]
  exact (TaylorSeries.factorsWithin_basic _).2.2.2.2.1 M _
    ((TaylorSeries.factorsWithin_basic _).2.2.2.1 _ _
      (backgroundProduct_factorsWithin K M τ (List.finRange m)) (TaylorSeries.factorsWithin_basic _).1)

/-- The full shifted series before the last cutoff, using the original
adjustment for the minimum of the finite factor product. -/
def BandExpansion.fullTermSeries (F : FlagSignature m k) (K : BandChildren m d)
    (hd : d < m) (M : ℝ) (τ : TaylorTerm m d) : TaylorSeries m (d + 1) :=
  let factors := factorProduct K τ
  let M' := M - τ.rate ⟨d, hd⟩ - min 0 (TaylorSeries.minExponent factors)
  TaylorSeries.shift (τ.rate ⟨d, hd⟩) (TaylorSeries.mul [(0, baseTerm τ)]
    (TaylorSeries.mul factors (positiveExpansion F K M' τ)))

theorem BandExpansion.expandTerm_eq_truncate_fullTermSeries (F : FlagSignature m k)
    (K : BandChildren m d) (hd : d < m) (M : ℝ) (τ : TaylorTerm m d) :
    expandTerm F K hd M τ = TaylorSeries.truncate M (fullTermSeries F K hd M τ) := rfl

/-- Every coefficient of the full terminal term, including the discarded
ones, stays in the original set of paid atlas-child domains. -/
theorem BandExpansion.fullTermSeries_factorsWithin_terminal (F : FlagSignature m k)
    (K : BandChildren m d) (terms : List (TaylorTerm m d)) (hd : d < m)
    (hm : d + 1 = m) (M : ℝ) (τ : TaylorTerm m d) (hτ : τ ∈ terms) :
    TaylorSeries.FactorsWithin (deepChildFactorSet K terms) (fullTermSeries F K hd M τ) := by
  apply (TaylorSeries.factorsWithin_basic _).2.2.2.2.2.1
  apply (TaylorSeries.factorsWithin_basic _).2.2.2.1
  · apply (TaylorSeries.factorsWithin_basic _).2.2.2.2.2.2 _ _
    intro f hf
    simp [baseTerm] at hf
  · apply (TaylorSeries.factorsWithin_basic _).2.2.2.1
    · exact factorProduct_factorsWithin_deep K terms τ hτ
    · intro p hp f hf
      exact Finset.mem_union_left _ (positiveExpansion_factorsWithin_terminal F K hm _ τ p hp f hf)

end Hilbert16.ExponentialMonomial
