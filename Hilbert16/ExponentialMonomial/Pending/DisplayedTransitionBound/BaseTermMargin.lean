import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedGrowthNumerical
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.BaseTermGrowth
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Uniform next-band base terms at an explicitly paid phase margin -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Uniform background jets control next-band base terms at every
explicitly paid owning-phase margin on a numerical rate-and-gap tail.
Source: 04-calculus.tex:46–77,299–307,317–354. -/
theorem displayedBaseTerm_fringe_subJetBound_at_margin_numerical
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (eta : ℝ) (heta : 0 < eta)
    (hside : 2 * (displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives + 1) / eta ≤
        Q.minimumSideWeight) :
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
          (D * Real.exp (eta *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  obtain ⟨Kb, hKb⟩ := B.background_jets
  let G := Real.log (max 1 Kb)
  have hG : 0 ≤ G := Real.log_nonneg (le_max_left _ _)
  have hexpG : Real.exp G = max 1 Kb := Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))
  let a := displayedRequestConst F C γ
    (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives
  have ha : 0 ≤ a := displayedRequestConst_nonneg F C γ _ _
  obtain ⟨Hm, hHm, hmargin⟩ := next_phase_growth_at_margin_numerical B.toUniformPacketBounds a ha
    eta heta hside
  let Hg := displayedGrowthThreshold A
  let H : RateThreshold m := ⟨Hg.comparisons ++ Hm.comparisons⟩
  let D := Real.exp (a * (G + 2))
  have hD : 1 ≤ D := Real.one_le_exp (mul_nonneg ha (by linarith))
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact displayedGrowthThreshold_commonFar A e he
    · exact hHm e he
  · intro t ht τ hτ hnext idx word hw z hz hb hr terms S hS hxS
    have hrg : Hg.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have hrm : Hm.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_right _ he)
    let jN : Fin m := ⟨t.band.val + 1, hnext⟩
    let Y := (((A.test idx).geometry.determination t.sign jN).scale jN z).re
    let u := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    have hzN := (fringe_subset_next_belowSide (A.test idx).geometry hnext hz).1
    have hY : 0 ≤ Y := zero_le_one.trans (displayedGrowth_point A idx hzN hrg).1
    let c : ℂ := Complex.exp ((a * Y : ℝ) : ℂ)
    have hlog : logPlusNorm c = a * Y := by
      dsimp only [c, logPlusNorm]
      rw [Complex.norm_exp, Complex.ofReal_re, max_eq_right (Real.one_le_exp (mul_nonneg ha hY)), Real.log_exp]
    have hgrowth : logPlusNorm c ≤ a * Y + a * (A.test idx).path.enteringExceptional jN := by
      rw [hlog]
      exact le_add_of_nonneg_right (mul_nonneg ha ((A.test idx).path.enteringExceptional_nonnegative jN))
    have hphase := hmargin idx t.sign t.band hnext z hz hb hrm c hgrowth
    rw [hlog] at hphase
    intro v hv
    have hvR := R.derivatives_sublist word hw v hv
    have hbg : ∀ l w, w.Sublist v →
        ‖((E idx).background t.sign jN l).jet w z‖ ≤ Real.exp G := by
      intro l w hwv
      rw [hexpG]
      exact (hKb idx t.sign jN l w (h_src.2.2.1 (R.derivatives_sublist v hvR w hwv)) z hzN hb).trans
        (le_max_right _ _)
    have hpoint := displayedBaseTerm_jet_growth C γ scaleCoeff A E t ht τ hτ hnext idx hvR hz hrg
      S hxS hS hG hbg
    calc
      _ ≤ Real.exp (a * (G + Y + 1)) := hpoint
      _ ≤ D * Real.exp (eta * u) := by
        dsimp only [D]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith

/-- Uniform background jets control next-band base terms at every
explicitly paid owning-phase margin. -/
theorem displayedBaseTerm_fringe_subJetBound_at_margin
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (eta : ℝ) (heta : 0 < eta)
    (hside : 2 * (displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives + 1) / eta ≤
        Q.minimumSideWeight) :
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
          (D * Real.exp (eta *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  obtain ⟨H, D, positive, numerical, bounds⟩ :=
    displayedBaseTerm_fringe_subJetBound_at_margin_numerical C γ scaleCoeff scaleRep h_src A E B
      eta heta hside
  exact ⟨H, D, positive, numerical.expressions, bounds⟩

#print axioms displayedBaseTerm_fringe_subJetBound_at_margin_numerical

end Hilbert16.ExponentialMonomial
