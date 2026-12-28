import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.NonterminalTransition
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalTransition
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # A common bound for all displayed transition remainders -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A finite request has one threshold and one nonnegative prefactor for
all its terminal and nonterminal differentiated transition remainders. -/
theorem displayedTransitions_error_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (t : TransitionRequest m), t ∈ R.transitions →
        ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ‖transitionRemainderJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E idx))
          t (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
            t.sign t.band t.prefixValues t.budget).terms word z‖ ≤
          D * Real.exp (-t.budget *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) := by
  have hex (q : {t // t ∈ R.transitions}) :
      ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
        (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
        ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))),
          word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives →
          ∀ z ∈ ((A.test idx).geometry.room q.1.sign q.1.band).fringe,
          (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
          ‖transitionRemainderJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E idx))
            q.1 (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
              q.1.sign q.1.band q.1.prefixValues q.1.budget).terms word z‖ ≤
            D * Real.exp (-q.1.budget *
              (((A.test idx).geometry.determination q.1.sign q.1.band).scale q.1.band z).re) := by
    obtain ⟨t, ht⟩ := q
    by_cases hnext : t.band.val + 1 < m
    · exact displayedNonterminalTransition_error_uniform C γ scaleCoeff scaleRep h_src A E B
        K hG hside t ht hnext
    · have hm : t.band.val + 1 = m := by have := t.band.isLt; omega
      obtain ⟨H, D, hD, hH, hbound⟩ := displayedTerminalTransition_error_uniform
        C γ scaleCoeff scaleRep h_src A E B t ht hm
      refine ⟨H, D, hD, hH.expressions, ?_⟩
      intro idx word hw z hz hb hr
      refine (hbound idx word hw z hz hb hr).trans (mul_le_mul_of_nonneg_left ?_ hD)
      apply Real.exp_le_exp.mpr
      have hu := fringe_diagonal_real_nonneg idx t.sign t.band hz
      nlinarith
  choose Hs Ds hDs hHs hbound using hex
  let H : RateThreshold m := ⟨R.transitions.attach.flatMap fun q => (Hs q).comparisons⟩
  let D := (R.transitions.attach.map Ds).sum
  have hD : 0 ≤ D := List.sum_nonneg fun c hc => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
    exact hDs q
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    obtain ⟨q, _, he⟩ := List.mem_flatMap.mp he
    exact hHs q e he
  · intro t ht idx word hw z hz hb hr
    let q : {t // t ∈ R.transitions} := ⟨t, ht⟩
    have hq : q ∈ R.transitions.attach := List.mem_attach R.transitions q
    have hrq : (Hs q).Ready (A.test idx).path z.re := fun e he =>
      hr e (List.mem_flatMap.mpr ⟨q, hq, he⟩)
    have hle : Ds q ≤ D := List.single_le_sum (fun c hc => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      exact hDs v) _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact (hbound q idx word hw z hz hb hrq).trans
      (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _))

end Hilbert16.ExponentialMonomial
