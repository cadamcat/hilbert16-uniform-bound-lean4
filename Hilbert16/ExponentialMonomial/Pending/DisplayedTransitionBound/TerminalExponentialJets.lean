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
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScalarSubJetBound
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalBackgroundTaylor
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalIncrementDecay
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalIncrementSmooth
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Bounded jets of actual terminal background exponentials -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Exponential decay of the terminal increment gives a constant jet bound
for its scalar exponential, before all family members and representatives. -/
theorem terminalBackgroundExponential_jets_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m)
    (l : Fin m) (c : ℂ) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)),
          S.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ S.domain →
        SubJetBound (fun x => Complex.exp (c *
          ((C.background t.sign t.band l).value (S.room.background l) x -
            (terminalChildValuation C t.sign hm x).background l))) ((A.test idx).input z) word D := by
  obtain ⟨sigma, H, D0, hsigma, hD0, hH, hdecay⟩ :=
    terminalBackgroundIncrement_decay_uniform C γ scaleCoeff scaleRep h_src A E B t ht hm l
  let Dj := max 1 (‖c‖ * D0)
  have hDj : 1 ≤ Dj := le_max_left _ _
  let r := R.derivatives.sup List.length
  let D := max 1 ((r.factorial : ℝ) * Dj ^ r * Real.exp Dj)
  refine ⟨H, D, le_max_left _ _, hH, ?_⟩
  intro idx word hw z hz hb hr S hS hxS
  let U := S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
  have hU : IsOpen U := S.domain_open.inter
    (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
  have hxU : (A.test idx).input z ∈ U :=
    ⟨hxS, ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1⟩
  let f := fun x => (C.background t.sign t.band l).value (S.room.background l) x -
    (terminalChildValuation C t.sign hm x).background l
  have hf := (terminalBackgroundIncrement_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm l S).2
  have hu : 0 ≤ (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re :=
    fringe_diagonal_real_nonneg idx t.sign t.band hz
  have he1 : Real.exp (-sigma * (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hj : SubJetBound (fun x => c * f x) ((A.test idx).input z) word Dj := by
    have hh := subJetBound_scalar_mul hU hf hxU c (hdecay idx word hw z hz hb hr S hS hxS).2
    refine hh.mono ?_
    calc
      _ ≤ ‖c‖ * (D0 * 1) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left he1 (zero_le_one.trans hD0)) (norm_nonneg c)
      _ ≤ Dj := by simpa only [mul_one] using le_max_right (1 : ℝ) (‖c‖ * D0)
  have he := subJetBound_exp hU (contDiffOn_const.mul hf) hxU hDj hj
  have hnorm : ‖Complex.exp (c * f ((A.test idx).input z))‖ ≤ Real.exp Dj := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hj.value_le)
  refine he.mono (le_trans ?_ (le_max_right _ _))
  exact mul_le_mul (mul_le_mul (by exact_mod_cast Nat.factorial_le (Finset.le_sup hw))
    (pow_le_pow_right₀ hDj (Finset.le_sup hw)) (by positivity) (by positivity))
    hnorm (norm_nonneg _) (by positivity)

end Hilbert16.ExponentialMonomial
