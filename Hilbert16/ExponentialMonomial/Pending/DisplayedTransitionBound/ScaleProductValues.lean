import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScaleProductCoefficients
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueAppend
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueSmul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueTruncate
import Hilbert16.ExponentialMonomial.Pending.TaylorTermValueMul
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
/-! # Exact values of positive coefficients as products of retained scales -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {m k d : ℕ} {F : FlagSignature m k}

/-- The scale list is fixed by the coefficient expression, before any
valuation or family is selected. It retains every dependent scale occurrence. -/
theorem TaylorTerm.ScaleProduct.exists_scale_list {τ : TaylorTerm m (d + 1)} (hτ : ScaleProduct F d τ) :
    ∃ L : List (Fin m), (∀ l ∈ L, d < l.val ∧ l ∉ Set.range F.freeNode) ∧
      ∀ (v : TermValuation m (d + 1)),
        (∀ l : Fin m, d < l.val → l ∉ Set.range F.freeNode →
          (BandExpansion.dependentScale F l : TaylorTerm m (d + 1)).value v = v.scale l) →
        τ.value v = τ.coeff * (τ.factors.map v.factor).prod * (L.map v.scale).prod := by
  induction hτ with
  | one =>
      refine ⟨[], by simp, ?_⟩
      intro v _
      simp [TaylorTerm.one, TaylorTerm.value]
  | factor l α =>
      refine ⟨[], by simp, ?_⟩
      intro v _
      simp [TaylorTerm.factor, TaylorTerm.value]
  | dependent l hd hl =>
      refine ⟨[l], by simpa using And.intro hd hl, ?_⟩
      intro v hv
      simpa [BandExpansion.dependentScale] using hv l hd hl
  | @smul c τ hτ ih =>
      obtain ⟨L, hL, hval⟩ := ih
      refine ⟨L, hL, ?_⟩
      intro v hv
      have hmul : (TaylorTerm.smul c τ).value v = c * τ.value v := by
        simp only [TaylorTerm.value, TaylorTerm.smul]
        ring
      rw [hmul, hval v hv]
      simp only [TaylorTerm.smul]
      ring
  | @mul τ σ hτ hσ ihτ ihσ =>
      obtain ⟨L, hL, hvalL⟩ := ihτ
      obtain ⟨N, hN, hvalN⟩ := ihσ
      refine ⟨L ++ N, ?_, ?_⟩
      · intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact hL l hl
        · exact hN l hl
      · intro v hv
        rw [TaylorTerm.value_mul, hvalL v hv, hvalN v hv]
        simp only [TaylorTerm.mul, List.map_append, List.prod_append]
        ring

end Hilbert16.ExponentialMonomial
