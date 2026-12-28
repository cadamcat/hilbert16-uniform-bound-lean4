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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FixedWeightUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBaseTerm
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # The extracted weight and terminal ordinary base term -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The terminal base term costs no phase loss, so its product with the
extracted weight retains any prescribed positive weight loss. -/
theorem terminalWeightedBase_fringe_subJetBound_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (τ : TaylorTerm m t.band.val) (eta : ℝ) (heta : 0 < eta) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ Q.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        B.threshold.Ready (A.test idx).path z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ s.domain →
        SubJetBound (fun x => TaylorSeries.weight (s.scaleValue t.band x) (τ.rate t.band) *
          (BandExpansion.baseTerm τ).value (terminalChildValuation C t.sign hm x))
          ((A.test idx).input z) word
          (D * Real.exp (-(τ.rate t.band - eta) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  obtain ⟨Db, hDb, hsmooth, hbase⟩ := terminalBaseTerm_jets_bounded C γ scaleCoeff scaleRep h_src A E B t ht hm τ
  obtain ⟨H, Dw, hDw, hH, hweight⟩ := fixedWeight_fringe_subJetBound_uniform A E B t.sign t.band (τ.rate t.band) eta heta
  let r := Q.derivatives.sup List.length
  let D := (2 : ℝ) ^ r * Dw * Db
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hDw) hDb
  refine ⟨H, D, hD, hH, ?_⟩
  intro idx word hw z hz hb hr s hs hxs
  let U := s.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
  have hU : IsOpen U := s.domain_open.inter
    (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
  have hxO := ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1
  have hxU : (A.test idx).input z ∈ U := ⟨hxs, hxO⟩
  have hWs : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => TaylorSeries.weight (s.scaleValue t.band x) (τ.rate t.band)) U :=
    (scaledExponential_smooth s (-(τ.rate t.band : ℂ)) t.band).mono inter_subset_left
  have hh := subJetBound_mul hU hWs (hsmooth.mono inter_subset_right) hxU
    (hweight idx word hw z hz hb hr s hs hxs) (hbase word hw _ hxO)
  refine hh.mono ?_
  calc
    _ = ((2 : ℝ) ^ word.length * Dw * Db) *
        Real.exp (-(τ.rate t.band - eta) * (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) := by ring
    _ ≤ D * _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Finset.le_sup hw)) (zero_le_one.trans hDw)) (zero_le_one.trans hDb))
      (Real.exp_nonneg _)

end Hilbert16.ExponentialMonomial
