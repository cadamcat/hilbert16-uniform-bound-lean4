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
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepBackgroundIncrementUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FringePhaseThreshold
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ScalarSubJetBound
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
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
/-! # Exponential replacement preserves terminal deep transition depth -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Substitution of a terminal deep background series in a scalar exponential
retains the full deep transition rate for every requested independent jet. -/
theorem terminalBackgroundExponential_deep_replacement_uniform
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
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (S : TaylorRoom C t.sign t.band (displayedTerms C γ t.sign t.band t.prefixValues)),
          S.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ S.domain →
        SubJetBound (fun x => Complex.exp (c *
          ((C.background t.sign t.band l).value (S.room.background l) x -
            (terminalChildValuation C t.sign hm x).background l)) -
          Complex.exp (c * TaylorSeries.value (terminalChildValuation C t.sign hm x)
            (S.room.scaleValue t.band x) (BandExpansion.backgroundIncrement kids l)))
          ((A.test idx).input z) word
          (D * Real.exp (-(max 0 t.budget + displayedTransitionDepth C γ t) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro kids
  obtain ⟨sigma, Hd, Dg, hsigma, hDg, hHd, hdecay⟩ :=
    terminalBackgroundIncrement_decay_uniform C γ scaleCoeff scaleRep h_src A E B t ht hm l
  let C0 := ‖c‖ * B.constant
  have hC0 : 0 ≤ C0 := mul_nonneg (norm_nonneg c) B.constant_positive.le
  obtain ⟨Hp, hHp, hphase⟩ := owningFringe_phase_ge_uniform A C0
  let H : RateThreshold m := ⟨Hd.comparisons ++ Hp.comparisons⟩
  let Dj := max 1 (‖c‖ * Dg)
  have hDj : 1 ≤ Dj := le_max_left _ _
  let r := R.derivatives.sup List.length
  let De := (r.factorial : ℝ) * Dj ^ r * Real.exp Dj
  let D := (2 : ℝ) ^ r * De * (r.factorial : ℝ) * C0 * Real.exp 1
  have hD : 0 ≤ D := by dsimp [D, De]; positivity
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHd e he
    · exact hHp e he
  · intro idx word hw z hz hb hr S hS hxS
    have hrd : Hd.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrp : Hp.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    let T := max 0 t.budget + displayedTransitionDepth C γ t
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    let x0 := (A.test idx).input z
    let g0 := fun x => TaylorSeries.value (terminalChildValuation C t.sign hm x)
      (S.room.scaleValue t.band x) (BandExpansion.backgroundIncrement kids l)
    let f0 := fun x => (C.background t.sign t.band l).value (S.room.background l) x -
      (terminalChildValuation C t.sign hm x).background l
    let g := fun x => c * g0 x
    let f := fun x => c * f0 x
    let U := S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
    have hU : IsOpen U := S.domain_open.inter
      (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
    have hxU : x0 ∈ U := ⟨hxS, ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1⟩
    obtain ⟨hg0, hf0⟩ := terminalBackgroundIncrement_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm l S
    have hg : ContDiffOn ℝ (⊤ : ℕ∞) g U := contDiffOn_const.mul hg0
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U := contDiffOn_const.mul hf0
    have hu : 0 ≤ u := fringe_diagonal_real_nonneg idx t.sign t.band hz
    have he1 : Real.exp (-sigma * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hgj : SubJetBound g x0 word Dj := by
      have hh := subJetBound_scalar_mul hU hg0 hxU c (hdecay idx word hw z hz hb hrd S hS hxS).1
      refine hh.mono ?_
      calc
        _ ≤ ‖c‖ * (Dg * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left he1 (zero_le_one.trans hDg)) (norm_nonneg c)
        _ ≤ Dj := by simpa only [mul_one] using le_max_right (1 : ℝ) (‖c‖ * Dg)
    have hbase : SubJetBound (fun x => Complex.exp (g x)) x0 word De := by
      apply (subJetBound_exp hU hg hxU hDj hgj).mono
      have hnorm : ‖Complex.exp (g x0)‖ ≤ Real.exp Dj := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hgj.value_le)
      exact mul_le_mul (mul_le_mul (by exact_mod_cast Nat.factorial_le (Finset.le_sup hw))
        (pow_le_pow_right₀ hDj (Finset.le_sup hw)) (by positivity) (by positivity))
        hnorm (norm_nonneg _) (by positivity)
    let delta := C0 * Real.exp (-T * u)
    have herr0 := backgroundIncrement_deep_subJetBound_terminal C γ scaleCoeff scaleRep h_src A E B
      t ht hm idx hz hb S hxS hS l hw
    have herr : SubJetBound (fun x => f x - g x) x0 word delta := by
      have heq : (fun x => f x - g x) = fun x => c * (f0 x - g0 x) := by
        funext x; dsimp [f, g]; ring
      rw [heq]
      exact (subJetBound_scalar_mul hU (hf0.sub hg0) hxU c herr0).mono
        (le_of_eq (by dsimp [delta, C0]; ring))
    have hT : 2 ≤ T := displayedDeepBudget_ge_two C γ t
    have hCu : C0 ≤ u := hphase idx t.sign t.band z hz hrp
    have hdelta : 0 ≤ delta := mul_nonneg hC0 (Real.exp_nonneg _)
    have hdelta1 : delta ≤ 1 := by
      have hCe : C0 ≤ Real.exp C0 := by linarith [Real.add_one_le_exp C0]
      calc
        delta ≤ Real.exp C0 * Real.exp (-T * u) := mul_le_mul_of_nonneg_right hCe (Real.exp_nonneg _)
        _ = Real.exp (C0 - T * u) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hbound := subJetBound_exponential_difference hU hf hg hxU hdelta hdelta1 hbase herr
    refine hbound.mono ?_
    calc
      _ ≤ (2 : ℝ) ^ word.length * De * (word.length.factorial : ℝ) * delta * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdelta1) (by dsimp [De]; positivity)
      _ = ((2 : ℝ) ^ word.length * De * (word.length.factorial : ℝ) * C0 * Real.exp 1) *
          Real.exp (-T * u) := by dsimp [delta]; ring
      _ ≤ D * Real.exp (-T * u) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        have hlen : word.length ≤ r := Finset.le_sup hw
        dsimp [D, De]
        gcongr <;> first | exact hlen | norm_num

end Hilbert16.ExponentialMonomial
