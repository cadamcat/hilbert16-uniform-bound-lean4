import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BaseTermGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BaseTermMargin
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Uniform quarter-phase bounds for all next-band base terms -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Uniform background jets and the fixed source-child side guard bound
all base terms by one quarter of the owning phase on a numerical tail.
Source: 04-calculus.tex:46–77,299–307. -/
theorem displayedBaseTerm_fringe_subJetBound_numerical
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      CommonFar A H ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (τ : TaylorTerm m t.band.val), τ ∈ displayedTerms C γ t.sign t.band t.prefixValues →
        ∀ (hnext : t.band.val + 1 < m) (idx : ι)
          (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
        SubJetBound (fun x => (BandExpansion.baseTerm τ).value (S.valuation x))
          ((A.test idx).input z) word
          (D * Real.exp ((1 / 4 : ℝ) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  have side : 2 * (displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives + 1) / (1 / 4 : ℝ) ≤
        Q.minimumSideWeight := by
    rw [show ∀ x : ℝ, 2 * (x + 1) / (1 / 4 : ℝ) = 8 * (x + 1) by intro x; ring]
    exact (eight_mul_sourceChildConst_le_sideNeed F C γ scaleCoeff R K).trans hside
  exact displayedBaseTerm_fringe_subJetBound_at_margin_numerical C γ scaleCoeff scaleRep h_src A E B
    (1 / 4) (by norm_num) side

/-- Uniform background jets and the fixed source-child side guard bound
all base terms by one quarter of the owning phase. -/
theorem displayedBaseTerm_fringe_subJetBound
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (τ : TaylorTerm m t.band.val), τ ∈ displayedTerms C γ t.sign t.band t.prefixValues →
        ∀ (hnext : t.band.val + 1 < m) (idx : ι)
          (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
        SubJetBound (fun x => (BandExpansion.baseTerm τ).value (S.valuation x))
          ((A.test idx).input z) word
          (D * Real.exp ((1 / 4 : ℝ) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  obtain ⟨H, D, positive, numerical, bounds⟩ :=
    displayedBaseTerm_fringe_subJetBound_numerical C γ scaleCoeff scaleRep h_src A E B K hside
  exact ⟨H, D, positive, numerical.expressions, bounds⟩

#print axioms displayedBaseTerm_fringe_subJetBound_numerical

end Hilbert16.ExponentialMonomial
