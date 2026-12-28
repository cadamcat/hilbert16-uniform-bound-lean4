import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundProduct
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveSupport
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Terminal positive expansions approximate the actual background multiplier -/

noncomputable section

open Classical Set
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- At the last band, the actual positive multiplier is approximated by the
original positiveExpansion, including every finite product cutoff. -/
theorem terminalPositiveExpansion_error_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) (M eta : ℝ) (hM : 0 < M)
    (heta : 0 < eta) (hetaM : eta < M) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (H : RateThreshold m) (D D1 D2 : ℝ), 0 ≤ D ∧ 0 ≤ D1 ∧ 0 ≤ D2 ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)),
          S.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ S.domain →
        let f := fun x => Complex.exp (∑ l, (τ.background l : ℂ) *
          ((C.background t.sign t.band l).value (S.room.background l) x -
            (terminalChildValuation C t.sign hm x).background l))
        let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
        SubJetBound f ((A.test idx).input z) word D ∧
        SubJetBound (fun x => f x - TaylorSeries.value (terminalChildValuation C t.sign hm x)
          (S.room.scaleValue t.band x) (BandExpansion.positiveExpansion F kids M τ))
          ((A.test idx).input z) word
          (D1 * Real.exp (-(max 0 t.budget + displayedTransitionDepth C γ t) * u) +
            D2 * Real.exp (-(M - eta) * u)) := by
  intro kids
  obtain ⟨H, D, D1, D2, hD, hD1, hD2, hH, hprod⟩ :=
    terminalBackgroundProduct_error_uniform C γ scaleCoeff scaleRep h_src A E B t ht hm τ
      M eta hM heta hetaM (List.finRange m)
  refine ⟨H, D, D1, D2, hD, hD1, hD2, hH, ?_⟩
  intro idx word hw z hz hb hr S hS hxS
  have heq (a : Fin m → ℂ) : ((List.finRange m).map fun l => Complex.exp (a l)).prod =
      Complex.exp (∑ l, a l) := by
    simp only [List.finRange, List.map_ofFn, Function.comp_def, List.prod_ofFn]
    exact (Complex.exp_sum _ _).symm
  simpa only [heq, BandExpansion.positiveExpansion_terminal F kids hm M hM] using
    hprod idx word hw z hz hb hr S hS hxS

end Hilbert16.ExponentialMonomial
