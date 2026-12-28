import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundSystemData
import Hilbert16.ExponentialMonomial.ScaleCoefficientTermData
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # Fixed factors in finite expansions of the actual scale coefficients -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Every atlas factor in a finite series belongs to one fixed set.
Source: 04-calculus.tex:291–313,315–346. -/
def TaylorSeries.FactorsWithin {m d : ℕ} (D : Finset (Fin m × Space d))
    (x : TaylorSeries m d) : Prop :=
  ∀ p ∈ x, ∀ f ∈ p.2.factors, f ∈ D

/-- The supplied zero-prefix child lists used by factor-free coefficient
terms. Other entries are empty in this finite datum and are never queried
in the factor-free expansion; no nonzero-prefix tree is represented here.
Source: 04-calculus.tex:141–158,315–346. -/
def zeroPrefixCoefficientChildren {m d : ℕ} (children : Fin m → Finset ℝ) :
    BandChildren m d where
  -- Original supplied lists at prefix zero; source: 04-calculus.tex:141–158.
  kids := fun l α => if α = 0 then children l else ∅

/-- All retained rows and columns of the ORIGINAL coefficient terms, expanded
at a later finite cutoff using the SAME supplied child lists. No member,
point, derivative word or representative is used to choose this list.
Source: 04-calculus.tex:315–346,356–385. -/
def coefficientExpansionTerms {m k : ℕ} (F : FlagSignature m k) (j : Fin m)
    (children : Fin m → Finset ℝ) (cutoff : ℝ) :
    List (TaylorTerm m (j.val + 1)) :=
  (Finset.univ.filter fun i : Fin m => j ≤ i).toList.flatMap fun i =>
    (Finset.univ.toList : List (Fin m)).flatMap fun q =>
      (scaleCoefficientTerms F j.val i q).flatMap fun τ =>
        (BandExpansion.expandTerm F (zeroPrefixCoefficientChildren children)
          j.isLt cutoff τ).map Prod.snd

end Hilbert16.ExponentialMonomial
