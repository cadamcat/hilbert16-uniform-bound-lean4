import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Pending.TaylorCoreFactorCoefficients
import Hilbert16.ExponentialMonomial.Pending.TaylorFactorProductCoefficients
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}

/- Source: 04-calculus.tex:245–277,315–346.
Apply foldr_mul_coefficients_eq with L(f)=atlasChildLower at each original
factor occurrence. These bounds are nonpositive and supplied by
coreChildren_bound. The required factor cutoff M-e-sum(L)=M-termLower is
at most M+coreKidShift, hence at most both T1,T2. Use factorSeries_coeffAt_stable
and unfold coefficientValue. No factor positivity or list-order equality.
-/
/-- factorProduct coefficients stable.
Source: 04-calculus.tex:245–277,315–346. -/
theorem BandExpansion.factorProduct_coefficients_stable
    (C : PacketCore Tag F n b) (sign : Bool) (hd : d < m)
    (τ : TaylorTerm m d) (M T1 T2 : ℝ)
    (hT1 : M + coreKidShift C sign d hd τ ≤ T1)
    (hT2 : M + coreKidShift C sign d hd τ ≤ T2)
    (v : TermValuation m (d + 1)) :
    TaylorSeries.CoefficientsEqBelow v (M - τ.rate ⟨d, hd⟩)
      (BandExpansion.factorProduct (coreChildren C sign d hd T1) τ)
      (BandExpansion.factorProduct (coreChildren C sign d hd T2) τ) := by
  let L : Fin m × Space d → ℝ := fun f => atlasChildLower C sign d hd f.1 f.2
  have hsum : (τ.factors.map L).sum + τ.rate ⟨d, hd⟩ =
      termLower C sign d hd τ := rfl
  have hcut : M - τ.rate ⟨d, hd⟩ - (τ.factors.map L).sum =
      M - termLower C sign d hd τ := by
    rw [← hsum]
    ring
  have hcut_le : M - termLower C sign d hd τ ≤ M + coreKidShift C sign d hd τ := by
    unfold coreKidShift
    have hmin : min 0 (termLower C sign d hd τ) ≤ termLower C sign d hd τ :=
      min_le_right _ _
    linarith
  have hT1' : M - termLower C sign d hd τ ≤ T1 := hcut_le.trans hT1
  have hT2' : M - termLower C sign d hd τ ≤ T2 := hcut_le.trans hT2
  have hL : ∀ f ∈ τ.factors, L f ≤ 0 := by
    intro f hf
    unfold L atlasChildLower
    rw [Finset.fold_min_le]
    exact Or.inl le_rfl
  have hx : ∀ f ∈ τ.factors,
      TaylorSeries.LowerBound (L f)
        (BandExpansion.factorSeries (coreChildren C sign d hd T1) f.1 f.2) := by
    intro f hf
    exact BandExpansion.factorSeries_lowerBound _ f.1 f.2 (L f)
      (coreChildren_bound C sign d hd T1 f.1 f.2)
  have hy : ∀ f ∈ τ.factors,
      TaylorSeries.LowerBound (L f)
        (BandExpansion.factorSeries (coreChildren C sign d hd T2) f.1 f.2) := by
    intro f hf
    exact BandExpansion.factorSeries_lowerBound _ f.1 f.2 (L f)
      (coreChildren_bound C sign d hd T2 f.1 f.2)
  have hxy : ∀ f ∈ τ.factors,
      TaylorSeries.CoefficientsEqBelow v
        (M - τ.rate ⟨d, hd⟩ - (τ.factors.map L).sum)
        (BandExpansion.factorSeries (coreChildren C sign d hd T1) f.1 f.2)
        (BandExpansion.factorSeries (coreChildren C sign d hd T2) f.1 f.2) := by
    intro f hf c hc
    have hc' : c < M - termLower C sign d hd τ := by
      rw [← hcut]
      exact hc
    have hc1 : c < T1 := lt_of_lt_of_le hc' hT1'
    have hc2 : c < T2 := lt_of_lt_of_le hc' hT2'
    unfold TaylorSeries.coefficientValue
    rw [BandExpansion.factorSeries_coeffAt_stable C sign hd T1 T2 c hc1 hc2 f.1 f.2]
  have hprod := TaylorSeries.foldr_mul_coefficients_eq v τ.factors L
    (fun f => BandExpansion.factorSeries (coreChildren C sign d hd T1) f.1 f.2)
    (fun f => BandExpansion.factorSeries (coreChildren C sign d hd T2) f.1 f.2)
    (M - τ.rate ⟨d, hd⟩) hL hx hy hxy
  simpa [BandExpansion.factorProduct] using hprod

end Hilbert16.ExponentialMonomial
