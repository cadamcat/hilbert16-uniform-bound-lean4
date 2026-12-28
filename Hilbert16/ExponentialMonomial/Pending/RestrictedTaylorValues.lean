import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CommonTaylorRooms
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
/-! # Restriction of Taylor values without changing the valuation -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Restricting the factor list enlarges the domain and realizes the smaller
sum in the original room's valuation. For the domain use mem_domain. For the
value unfold the attached sum and factor products; every smaller factor is
in the larger factor set, so both valuations select the same representative.
The equality is pointwise for all ambient inputs, hence preserves all jets.
Source: 04-calculus.tex:291–308,315–346. -/
theorem TaylorRoom.restrictTerms_spec {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {band : Fin m} {terms : List (TaylorTerm m band.val)}
    (S : TaylorRoom C sign band terms) (subterms : List (TaylorTerm m band.val))
    (hfac : termFactors subterms ⊆ termFactors terms) :
    S.domain ⊆ (S.restrictTerms subterms hfac).domain ∧
      ∀ x : ComplexSpace (n + k),
        (S.restrictTerms subterms hfac).value x =
          (subterms.map fun τ => τ.value (S.valuation x)).sum := by
  constructor
  · intro x hx
    have hx' := (TaylorRoom.mem_domain S x).mp hx
    apply (TaylorRoom.mem_domain (S.restrictTerms subterms hfac) x).mpr
    refine ⟨hx'.1, ?_⟩
    intro f
    exact hx'.2 ⟨f.1, hfac f.2⟩
  · intro x
    let R' := S.restrictTerms subterms hfac
    rw [TaylorRoom.value_eq_seriesValue R' x]
    have hterm : ∀ τ ∈ subterms,
        TaylorTerm.value (R'.valuation x) τ = TaylorTerm.value (S.valuation x) τ := by
      intro τ hτ
      have hfactor : ∀ f ∈ τ.factors,
          (R'.valuation x).factor f = (S.valuation x).factor f := by
        intro f hf
        have hf' : f ∈ termFactors subterms := mem_termFactors hτ hf
        simp [R', TaylorRoom.valuation, TaylorRoom.factorValue,
          TaylorRoom.restrictTerms, hf', hfac hf']
      have hmap : τ.factors.map (R'.valuation x).factor =
          τ.factors.map (S.valuation x).factor :=
        List.map_congr_left fun f hf => hfactor f hf
      have hbg : (R'.valuation x).background = (S.valuation x).background := rfl
      have hscale : (R'.valuation x).scale = (S.valuation x).scale := rfl
      simp only [TaylorTerm.value, hmap, hbg, hscale]
    calc
      TaylorSeries.value (R'.valuation x) 0 (subterms.map fun τ => (0, τ)) =
          (subterms.map fun τ => TaylorTerm.value (R'.valuation x) τ).sum := by
        simp [TaylorSeries.value, TaylorSeries.weight, Function.comp_def]
      _ = (subterms.map fun τ => TaylorTerm.value (S.valuation x) τ).sum := by
        congr 1
        exact List.map_congr_left fun τ hτ => hterm τ hτ

end Hilbert16.ExponentialMonomial
