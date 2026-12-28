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
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DecayingExponentialTaylor
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScalarSubJetBound
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalIncrementDecay
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalIncrementSmooth
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Uniform scalar Taylor approximation of terminal background increments -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One threshold gives arbitrary Taylor decay for the exponentials of both
actual and deep terminal increments, with order chosen before all inputs. -/
theorem terminalBackgroundIncrement_taylor_uniformOrder
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (l : Fin m) (c : ℂ) :
    let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ H : RateThreshold m,
      CommonFar A H ∧
      ∀ (M : ℝ) (N0 : ℕ), ∃ (N : ℕ) (D : ℝ), N0 ≤ N ∧
        R.derivatives.sup List.length ≤ N ∧ 1 ≤ D ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)),
          S.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ S.domain →
        let f := fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x)
          (S.room.scaleValue t.band x) (BandExpansion.backgroundIncrement kids l)
        let g := fun x => (C.background t.sign t.band l).value (S.room.background l) x -
          (terminalChildValuation C t.sign hm x).background l
        let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
        SubJetBound (fun x => Complex.exp (c * f x) - exponentialTaylor N (c * f x))
          ((A.test idx).input z) word (D * Real.exp (-M * u)) ∧
        SubJetBound (fun x => Complex.exp (c * g x) - exponentialTaylor N (c * g x))
          ((A.test idx).input z) word (D * Real.exp (-M * u)) := by
  intro kids
  obtain ⟨sigma, H, D0, hsigma, hD0, hH, hdecay⟩ :=
    terminalBackgroundIncrement_decay_uniform C γ scaleCoeff scaleRep h_src A E B t ht hm l
  let Dj := max 1 (‖c‖ * D0)
  have hDj : 1 ≤ Dj := le_max_left _ _
  refine ⟨H, hH, ?_⟩
  intro M N0
  obtain ⟨N, D, hN0, hrN, hD, hTaylor⟩ :=
    exponentialTaylor_subJetBound_of_decay_uniformOrder sigma M hsigma
      (R.derivatives.sup List.length) N0 Dj hDj
  refine ⟨N, D, hN0, hrN, hD, ?_⟩
  intro idx word hw z hz hb hr S hS hxS f g u
  let U := S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
  have hU : IsOpen U := S.domain_open.inter
    (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
  have hxU : (A.test idx).input z ∈ U :=
    ⟨hxS, ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1⟩
  have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
  obtain ⟨hfs, hgs⟩ := terminalBackgroundIncrement_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm l S
  obtain ⟨hf, hg⟩ := hdecay idx word hw z hz hb hr S hS hxS
  have hscale : ∀ (v : ComplexSpace (n + k) → ℂ), ContDiffOn ℝ (⊤ : ℕ∞) v U →
      SubJetBound v ((A.test idx).input z) word (D0 * Real.exp (-sigma * u)) →
      SubJetBound (fun x => c * v x) ((A.test idx).input z) word (Dj * Real.exp (-sigma * u)) := by
    intro v hvs hv
    exact (subJetBound_scalar_mul hU hvs hxU c hv).mono (by
      calc
        _ = (‖c‖ * D0) * Real.exp (-sigma * u) := by ring
        _ ≤ Dj * Real.exp (-sigma * u) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  exact ⟨hTaylor hU (contDiffOn_const.mul hfs) hxU (Finset.le_sup hw) hu (hscale f hfs hf),
    hTaylor hU (contDiffOn_const.mul hgs) hxU (Finset.le_sup hw) hu (hscale g hgs hg)⟩

end Hilbert16.ExponentialMonomial
