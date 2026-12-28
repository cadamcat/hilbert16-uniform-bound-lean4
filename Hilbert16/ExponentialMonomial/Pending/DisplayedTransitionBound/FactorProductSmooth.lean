import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BaseTermUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueMul
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueOne
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Values and smoothness of the finite factor product -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem BandExpansion.factorProduct_value {d : ℕ} (K : BandChildren m d)
    (τ : TaylorTerm m d) (v : TermValuation m (d + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (BandExpansion.factorProduct K τ) =
      (τ.factors.map fun f => TaylorSeries.value v Z (BandExpansion.factorSeries K f.1 f.2)).prod := by
  have hfold : ∀ fs : List (Fin m × Space d),
      TaylorSeries.value v Z (fs.foldr
        (fun f acc => TaylorSeries.mul (BandExpansion.factorSeries K f.1 f.2) acc)
        TaylorSeries.one) =
      (fs.map fun f => TaylorSeries.value v Z (BandExpansion.factorSeries K f.1 f.2)).prod := by
    intro fs
    induction fs with
    | nil => simp [TaylorSeries.value_one]
    | cons f fs ih => simp only [List.foldr_cons, TaylorSeries.value_mul, ih, List.map_cons, List.prod_cons]
  exact hfold τ.factors

theorem BandExpansion.factorSeries_factorsWithin {d : ℕ} (K : BandChildren m d)
    (U : Finset (Fin m × Space (d + 1))) (l : Fin m) (α : Space d)
    (hfac : ∀ a ∈ K.kids l α, (l, Fin.snoc α a) ∈ U) :
    TaylorSeries.FactorsWithin U (BandExpansion.factorSeries K l α) := by
  intro p hp f hf
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  simp only [TaylorTerm.factor, List.mem_singleton] at hf
  subst f
  exact hfac a (Finset.mem_toList.mp ha)

theorem TaylorRoom.factorProduct_value_smooth
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m} (hnext : j.val + 1 < m)
    (s : CurrentRoom C sign j) {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ terms)
    (K : BandChildren m j.val) (τ : TaylorTerm m j.val)
    (hfac : ∀ f ∈ τ.factors, ∀ a ∈ K.kids f.1 f.2,
      (f.1, Fin.snoc f.2 a) ∈ termFactors terms) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue j x)
      (BandExpansion.factorProduct K τ)) (s.domain ∩ S.domain) := by
  have hfun : (fun x => TaylorSeries.value (S.valuation x) (s.scaleValue j x)
      (BandExpansion.factorProduct K τ)) =
      fun x => (τ.factors.map fun f => TaylorSeries.value (S.valuation x) (s.scaleValue j x)
        (BandExpansion.factorSeries K f.1 f.2)).prod := by
    funext x
    exact BandExpansion.factorProduct_value K τ _ _
  rw [hfun]
  apply list_prod_contDiffOn_local
  intro f hf
  exact TaylorRoom.series_value_smooth s S _
    (BandExpansion.factorSeries_factorsWithin K _ f.1 f.2 (hfac f hf))

theorem TaylorRoom.factorList_value_smooth
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}
    {terms : List (TaylorTerm m j.val)} (S : TaylorRoom C sign j terms)
    (τ : TaylorTerm m j.val) (hfac : ∀ f ∈ τ.factors, f ∈ termFactors terms) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (τ.factors.map fun f => (S.valuation x).factor f).prod)
      S.domain := by
  apply list_prod_contDiffOn_local
  intro f hf
  have hfun : (fun x => (S.valuation x).factor f) = fun x => S.factorValue x ⟨f, hfac f hf⟩ := by
    funext x
    simp [TaylorRoom.valuation, hfac f hf]
  rw [hfun]
  exact S.factorValue_smooth _

end Hilbert16.ExponentialMonomial
