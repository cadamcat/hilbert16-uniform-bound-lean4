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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalIncrementSmooth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveExpansion
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # The actual terminal positive multiplier on current representatives -/

noncomputable section

open Classical Set
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

def terminalRoomMultiplier (C : PacketCore Tag F n b) {sign : Bool} {j : Fin m}
    (hm : j.val + 1 = m) (τ : TaylorTerm m j.val) (s : CurrentRoom C sign j)
    (x : ComplexSpace (n + k)) : ℂ :=
  Complex.exp (∑ l, (τ.background l : ℂ) * ((C.background sign j l).value (s.background l) x -
    (terminalChildValuation C sign hm x).background l))

theorem terminalRoomMultiplier_smooth
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val)
    (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (terminalRoomMultiplier C hm τ S.room)
      (S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)) := by
  apply ContDiffOn.cexp
  apply ContDiffOn.sum
  intro l _
  exact contDiffOn_const.mul
    (terminalBackgroundIncrement_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm l S).2

/-- All requested jets of the actual terminal multiplier have a common
constant bound, independent of every family member and representative. -/
theorem terminalRoomMultiplier_uniform_bound
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)),
          S.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ S.domain →
        SubJetBound (terminalRoomMultiplier C hm τ S.room) ((A.test idx).input z) word D := by
  obtain ⟨H, D, _, _, hD, _, _, hH, hpositive⟩ := terminalPositiveExpansion_error_uniform
    C γ scaleCoeff scaleRep h_src A E B t ht hm τ 1 (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨H, D, hD, hH, fun idx word hw z hz hb hr S hs hx =>
    (hpositive idx word hw z hz hb hr S hs hx).1⟩

end Hilbert16.ExponentialMonomial
