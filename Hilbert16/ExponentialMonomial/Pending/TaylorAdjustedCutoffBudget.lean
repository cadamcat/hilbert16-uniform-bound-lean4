import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # The positive-series cutoff fits the actual atlas-child budget -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem list_foldr_min_one_ge {L : ℝ} (xs : List ℝ)
    (h₁ : L ≤ 1) (hall : ∀ x ∈ xs, L ≤ x) : L ≤ xs.foldr min 1 := by
  induction xs with
  | nil => simpa using h₁
  | cons x xs ih =>
    simp only [List.foldr_cons]
    apply le_min
    · exact hall x (by simp)
    · apply ih
      intro y hy
      exact hall y (by simp [hy])

/- Source: 04-calculus.tex:292–303,315–346.
Let L be the sum of the actual atlasChildLower values. Each is <=0 and
coreChildren_bound makes L a lower bound of the full finite factor product.
Its minExponent folds min with1; hence L<=min0(minExponent factors), also
when the finite factor product is empty. Thus the adjusted cutoff is at
most M-termLower, which is at most M+coreKidShift. Keep the finite children
cutoff T arbitrary; no equality of minima across cutoffs is assumed.
-/
/-- The adjusted cutoff used for the positive background/rate series never
exceeds the actual deeper budget supplied by the global support lower bound.
Source: 04-calculus.tex:292–303,315–346. -/
theorem BandExpansion.adjustedCutoff_le_coreBudget
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (M T : ℝ) (τ : TaylorTerm m d) :
    let factors := τ.factors.foldr
      (fun f acc => TaylorSeries.mul
        (BandExpansion.factorSeries (coreChildren C sign d hd T) f.1 f.2) acc)
      TaylorSeries.one
    M - τ.rate ⟨d, hd⟩ - min 0 (TaylorSeries.minExponent factors) ≤
      M + coreKidShift C sign d hd τ := by
  let factors := τ.factors.foldr
    (fun f acc => TaylorSeries.mul
      (BandExpansion.factorSeries (coreChildren C sign d hd T) f.1 f.2) acc)
    TaylorSeries.one
  change M - τ.rate ⟨d, hd⟩ - min 0 (TaylorSeries.minExponent factors) ≤
    M + coreKidShift C sign d hd τ
  let lower : Fin m × Space d → ℝ := fun f =>
    atlasChildLower C sign d hd f.1 f.2
  have hlower_nonpos : ∀ f, lower f ≤ 0 := by
    intro f
    dsimp [lower, atlasChildLower]
    rw [Finset.fold_min_le]
    exact Or.inl le_rfl
  have hsum_nonpos : ∀ fs : List (Fin m × Space d), (fs.map lower).sum ≤ 0 := by
    intro fs
    induction fs with
    | nil => simp
    | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hf := hlower_nonpos f
      linarith
  have hprod : TaylorSeries.LowerBound ((τ.factors.map lower).sum) factors := by
    dsimp [factors, lower]
    exact BandExpansion.factors_lowerBound (coreChildren C sign d hd T)
      (fun l α => atlasChildLower C sign d hd l α)
      (fun l α c hc => coreChildren_bound C sign d hd T l α c hc) τ.factors
  have hmin : (τ.factors.map lower).sum ≤ TaylorSeries.minExponent factors := by
    unfold TaylorSeries.minExponent
    exact list_foldr_min_one_ge (xs := factors.map Prod.fst)
      (by have := hsum_nonpos τ.factors; dsimp [lower] at this ⊢; linarith)
      (by
        intro e he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        exact hprod p hp)
  have hcut :
      min 0 ((τ.factors.map lower).sum + τ.rate ⟨d, hd⟩) ≤
        τ.rate ⟨d, hd⟩ + min 0 (TaylorSeries.minExponent factors) := by
    by_cases hy : TaylorSeries.minExponent factors ≤ 0
    · rw [min_eq_right hy]
      calc
        min 0 ((τ.factors.map lower).sum + τ.rate ⟨d, hd⟩) ≤
            (τ.factors.map lower).sum + τ.rate ⟨d, hd⟩ := min_le_right _ _
        _ ≤ TaylorSeries.minExponent factors + τ.rate ⟨d, hd⟩ :=
          add_le_add hmin le_rfl
        _ = τ.rate ⟨d, hd⟩ + TaylorSeries.minExponent factors := add_comm _ _
    · have hy0 : 0 ≤ TaylorSeries.minExponent factors := le_of_not_ge hy
      rw [min_eq_left hy0]
      calc
        min 0 ((τ.factors.map lower).sum + τ.rate ⟨d, hd⟩) ≤
            (τ.factors.map lower).sum + τ.rate ⟨d, hd⟩ := min_le_right _ _
        _ ≤ τ.rate ⟨d, hd⟩ + 0 := by linarith [hsum_nonpos τ.factors]
  unfold coreKidShift termLower
  dsimp [lower] at hsum_nonpos hmin hcut
  linarith [hcut]

end Hilbert16.ExponentialMonomial
