import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.AtlasChildSeries
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.CoefficientExpansionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.Pending.BackgroundIncrementUniformJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepBackgroundExponential
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepBackgroundTaylor
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.TaylorExponentialPolynomialValue
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.Pending.TaylorSeriesValueSmul
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorPolynomialSeries
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Complete finite polynomial approximation of background exponentials -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Actual background exponentials are approximated by complete finite
polynomials in the deep children. The two errors keep their separate rates. -/
theorem backgroundExponential_deepPolynomial_uniformOrder
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E) (c : ℂ) :
    ∃ (H : RateThreshold m) (D1 : ℝ), 0 ≤ D1 ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (M : ℝ) (N0 : ℕ), ∃ (N : ℕ) (D2 : ℝ), N0 ≤ N ∧
        R.derivatives.sup List.length ≤ N ∧ 1 ≤ D2 ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hnext : t.band.val + 1 < m) (idx : ι)
        (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain → ∀ l : Fin m,
        let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
        TaylorSeries.FactorsWithin (termFactors terms)
          (atlasChildSeries l 0 ((kids.kids l 0).filter fun a => 0 < a)) →
        let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
        SubJetBound (fun x => Complex.exp (c * backgroundRoomIncrement hnext l s S.room x) -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
            (TaylorSeries.exponentialPolynomial N
              (TaylorSeries.smul c (BandExpansion.backgroundIncrement kids l))))
          ((A.test idx).input z) word
          (D1 * Real.exp (-(max 0 t.budget + displayedTransitionDepth C γ t) * u) +
            D2 * Real.exp (-M * u)) := by
  obtain ⟨H, D1, hD1, hH, hreplace⟩ := backgroundExponential_deep_replacement_uniform
    C γ scaleCoeff scaleRep h_src A E B c
  obtain ⟨_, _, hinc⟩ := backgroundRoomIncrement_uniform_jets B.toUniformPacketBounds
  refine ⟨H, D1, hD1, hH, ?_⟩
  intro M N0
  obtain ⟨N, D2, hN0, hrN, hD2, htaylor⟩ :=
    deepBackgroundIncrement_taylor_uniformOrder C γ scaleCoeff scaleRep h_src A E B c M N0
  refine ⟨N, D2, hN0, hrN, hD2, ?_⟩
  intro t ht hnext idx word hw z hz hb hr s hs hxs terms S hS hxS l kids hsub u
  have he := hreplace t ht hnext idx word hw z hz hb hr s hs hxs terms S hS hxS l hsub
  have hp := htaylor t ht hnext idx word hw z hz hb s hs hxs terms S hS hxS l hsub
  let f := fun x => c * backgroundRoomIncrement hnext l s S.room x
  let g := fun x => c * TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
    (BandExpansion.backgroundIncrement kids l)
  let U := s.domain ∩ S.domain
  have hU : IsOpen U := s.domain_open.inter S.domain_open
  have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxS⟩
  have hi := (hinc idx t.sign t.band hnext l s S.room z hs hS hxs
    (((S.mem_domain _).mp hxS).1) hz hb.2).1
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U := contDiffOn_const.mul
    (hi.mono fun x hx => ⟨hx.1, ((S.mem_domain x).mp hx.2).1⟩)
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g U := contDiffOn_const.mul
    (BandExpansion.backgroundIncrement_room_smooth hnext s S kids l hsub)
  have hsum := subJetBound_add hU (hf.cexp.sub hg.cexp)
    (hg.cexp.sub (exponentialTaylor_smooth hg N)) hxU he hp
  have heq : (fun x => Complex.exp (f x) - Complex.exp (g x) +
      (Complex.exp (g x) - exponentialTaylor N (g x))) =
      fun x => Complex.exp (f x) - exponentialTaylor N (g x) := by funext x; ring
  rw [heq] at hsum
  simpa only [TaylorSeries.exponentialPolynomial_value, TaylorSeries.value_smul] using hsum

end Hilbert16.ExponentialMonomial
