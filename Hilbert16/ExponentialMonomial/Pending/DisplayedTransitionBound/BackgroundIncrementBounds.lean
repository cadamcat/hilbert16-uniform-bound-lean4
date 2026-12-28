import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.BackgroundPositiveRoomJet
import Hilbert16.ExponentialMonomial.Pending.BackgroundRoomRealization
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.MasterChildRoom
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Deep background increments in common Taylor rooms -/

noncomputable section

open Classical Set Filter
open scoped Topology BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The positive increment and the filtered atlas series have the same value. -/
theorem BandExpansion.backgroundIncrement_value_eq_positive
    {d : ℕ} (K : BandChildren m d) (l : Fin m)
    (v : TermValuation m (d + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (BandExpansion.backgroundIncrement K l) =
      TaylorSeries.value v Z (atlasChildSeries l 0 ((K.kids l 0).filter fun a => 0 < a)) := by
  have hlist (xs : List ℝ) (f : ℝ → ℂ) :
      ((xs.filter fun a => decide (0 < a)).map f).sum =
        (xs.map fun a => if 0 < a then f a else 0).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih => by_cases ha : 0 < a <;> simp [ha, ih]
  simp only [TaylorSeries.value, BandExpansion.backgroundIncrement, atlasChildSeries,
    List.map_map, Function.comp_def, factorTerm_value_local]
  rw [hlist, Finset.sum_map_toList, Finset.sum_map_toList, Finset.sum_filter]

/-- A deep background transition controls the positive increment in any
matching pair of current and next-band rooms containing its positive children. -/
theorem backgroundIncrement_deep_subJetBound_nonterminal
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hnext : t.band.val + 1 < m) (idx : ι) {z : ℂ}
    (hz : z ∈ ((A.test idx).geometry.room t.sign t.band).fringe)
    (hBready : (A.test idx).InWindow B.threshold z.re)
    (s : CurrentRoom C t.sign t.band)
    (hs : s.lift = (E idx).lift t.sign t.band)
    (hxs : (A.test idx).input z ∈ s.domain)
    {terms : List (TaylorTerm m (t.band.val + 1))}
    (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms)
    (hSdom : (A.test idx).input z ∈ S.domain)
    (hSlift : S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩)
    (l : Fin m)
    (hsub : TaylorSeries.FactorsWithin (termFactors terms)
      (atlasChildSeries l 0
        (((deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids l 0).filter fun a => 0 < a)))
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ R.derivatives) :
    let M_deep := max 0 t.budget + displayedTransitionDepth C γ t
    let K_deep := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    SubJetBound (fun x => backgroundRoomIncrement hnext l s S.room x -
        TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
          (BandExpansion.backgroundIncrement K_deep l))
      ((A.test idx).input z) word
      (B.constant * Real.exp (-M_deep *
        (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro M_deep K_deep u hu
  let P := displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l
  have hkids : K_deep.kids l 0 = P.truncation.terms := by
    dsimp [K_deep, deepChildren]
    rw [dite_eq_right (not_not.mpr rfl)]
  obtain ⟨s₀, S₀, hs₀, hS₀, hxs₀, hxS₀, -, -⟩ :=
    backgroundTransition_exists_room_realization l t.sign t.band M_deep B.threshold B.constant
      P idx hnext ⟨hz, hBready⟩
  have hjet := backgroundTransition_positive_jet_eq_rooms l t.sign t.band M_deep
    B.threshold B.constant P idx hnext ⟨hz, hBready⟩ s₀ hs₀ hxs₀ S₀ hS₀ hxS₀ u
  let U := s.domain ∩ S.domain ∩ s₀.domain ∩ S₀.domain
  have hU : IsOpen U := ((s.domain_open.inter S.domain_open).inter s₀.domain_open).inter S₀.domain_open
  have hxU : (A.test idx).input z ∈ U := ⟨⟨⟨hxs, hSdom⟩, hxs₀⟩, hxS₀⟩
  have hev : (fun x => backgroundRoomIncrement hnext l s S.room x -
      TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
        (BandExpansion.backgroundIncrement K_deep l)) =ᶠ[𝓝 ((A.test idx).input z)]
      (fun x => (C.background t.sign t.band l).value (s₀.background l) x -
        (C.background t.sign ⟨t.band.val + 1, hnext⟩ l).value (S₀.room.background l) x -
        TaylorSeries.value (S₀.valuation x) (s₀.scaleValue t.band x)
          (atlasChildSeries l 0 (P.truncation.terms.filter fun a => 0 < a))) := by
    filter_upwards [hU.mem_nhds hxU] with x hx
    have hcur := CurrentRoom.background_overlap s s₀ (hs.trans hs₀.symm) l ⟨hx.1.1.1, hx.1.2⟩
    have hnxt := CurrentRoom.background_overlap S.room S₀.room (hSlift.trans hS₀.symm) l
      ⟨((S.mem_domain x).mp hx.1.1.2).1, ((S₀.mem_domain x).mp hx.2).1⟩
    have hscale := CurrentRoom.scaleValue_overlap s s₀ (hs.trans hs₀.symm) t.band
      ⟨hx.1.1.1, hx.1.2⟩
    have hsub' : TaylorSeries.FactorsWithin (termFactors terms)
        (atlasChildSeries l 0 (P.truncation.terms.filter fun a => 0 < a)) := by
      simpa only [← hkids] using hsub
    have hsub₀ : TaylorSeries.FactorsWithin (termFactors (atlasChildTerms l (0 : Space t.band.val) P.truncation.terms))
        (atlasChildSeries l 0 (P.truncation.terms.filter fun a => 0 < a)) := by
      simpa only [decide_eq_true_eq] using
        factorsWithin_atlasChildSeries_filter l (0 : Space t.band.val) P.truncation.terms (fun a => decide (0 < a))
    have hvalue := TaylorRoom.series_value_overlap S S₀ (hSlift.trans hS₀.symm)
      hsub' hsub₀ hscale ⟨hx.1.1.2, hx.2⟩
    dsimp [backgroundRoomIncrement]
    rw [hcur, hnxt, BandExpansion.backgroundIncrement_value_eq_positive, hkids, hvalue]
  rw [(complexIndependentJet_eventuallyEq hev u).self_of_nhds, ← hjet]
  exact P.estimate idx u (h_src.2.2.1 (R.derivatives_sublist word hword u hu)) z ⟨hz, hBready⟩

end Hilbert16.ExponentialMonomial
