import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ParentAndChildrenJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RemainderExpansionJets
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalDeepRaisedBridge
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalDeepTermExpansion
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalFactorBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalSourceTerm
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Uniform differentiated remainders of terminal transitions -/

noncomputable section

open Classical Set

namespace Hilbert16.ExponentialMonomial

open Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Summing the original finite terms gives a uniform terminal transition
estimate with half a unit of exponent to spare. -/
theorem displayedTerminalTransition_error_uniform
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hm : t.band.val + 1 = m) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      CommonFar A H ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ (displayedMergeRequest F C γ scaleCoeff scaleRep R Q).derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ‖transitionRemainderJet (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E idx))
          t (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
            t.sign t.band t.prefixValues t.budget).terms word z‖ ≤
          D * Real.exp (-(t.budget + (1 / 2 : ℝ)) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) := by
  let terms := displayedTerms C γ t.sign t.band t.prefixValues
  let M := (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
    t.sign t.band t.prefixValues t.budget).cutoff
  let kids := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
  let Err := fun (S : TaylorRoom C t.sign t.band terms) (τ : TaylorTerm m t.band.val)
      (x : ComplexSpace (n + k)) => τ.value (S.valuation x) -
        TaylorSeries.value (terminalChildValuation C t.sign hm x) (S.room.scaleValue t.band x)
          (BandExpansion.expandTerm F kids t.band.isLt M τ)
  have hsmooth : ∀ (S : TaylorRoom C t.sign t.band terms) (ts : List (TaylorTerm m t.band.val)),
      (∀ τ ∈ ts, τ ∈ terms) → ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => (ts.map fun τ => Err S τ x).sum)
        (S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)) := by
    intro S ts
    induction ts with
    | nil => intro _; simpa using (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : ComplexSpace (n + k) => (0 : ℂ)) _)
    | cons τ ts ih =>
      intro hts
      have hτ := terminalTermDeepExpansion_error_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm τ
        (hts τ List.mem_cons_self) M S
      simpa only [List.map_cons, List.sum_cons] using hτ.add
        (ih fun σ hσ => hts σ (List.mem_cons_of_mem τ hσ))
  have hsum : ∀ ts : List (TaylorTerm m t.band.val), (∀ τ ∈ ts, τ ∈ terms) →
      ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
        CommonFar A H ∧
        ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
          ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
          (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
          ∀ (S : TaylorRoom C t.sign t.band terms),
            S.room.lift = (E idx).lift t.sign t.band → (A.test idx).input z ∈ S.domain →
          SubJetBound (fun x => (ts.map fun τ => Err S τ x).sum) ((A.test idx).input z) word
            (D * Real.exp (-(t.budget + (1 / 2 : ℝ)) *
              (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
    intro ts
    induction ts with
    | nil =>
      intro _
      refine ⟨⟨[]⟩, 0, le_rfl, ?_, ?_⟩
      · intro e he; simp at he
      · intro idx word hw z hz hb hr S hS hxS
        simpa using subJetBound_const 0 ((A.test idx).input z) word
    | cons τ ts ih =>
      intro hts
      have hτ := hts τ List.mem_cons_self
      have hts' : ∀ σ ∈ ts, σ ∈ terms := fun σ hσ => hts σ (List.mem_cons_of_mem τ hσ)
      have hmargin : t.budget + 1 ≤ M := by
        change t.budget + 1 ≤ max 0 t.budget + 1
        linarith [le_max_right (0 : ℝ) t.budget]
      obtain ⟨Hτ, Dτ, hDτ, hHτ, hboundτ⟩ := terminalTermDeepExpansion_error_uniform
        C γ scaleCoeff scaleRep h_src A E B t ht hm τ hτ M hmargin
      obtain ⟨Hs, Ds, hDs, hHs, hbounds⟩ := ih hts'
      let H : RateThreshold m := ⟨Hτ.comparisons ++ Hs.comparisons⟩
      refine ⟨H, Dτ + Ds, add_nonneg hDτ hDs, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hHτ e he
        · exact hHs e he
      · intro idx word hw z hz hb hr S hS hxS
        have hrτ : Hτ.Ready (A.test idx).path z.re := fun v hv => hr v (List.mem_append_left _ hv)
        have hrs : Hs.Ready (A.test idx).path z.re := fun v hv => hr v (List.mem_append_right _ hv)
        let U := S.domain ∩ (ordinaryProjection ⁻¹' Q.ordinary.larger)
        have hU : IsOpen U := S.domain_open.inter
          (Q.ordinary.larger_open.preimage (ordinaryProjectionCLM n k).continuous)
        have hxU : (A.test idx).input z ∈ U :=
          ⟨hxS, ordinaryProjection_input_mem (A.test idx) t.sign t.band hz.1⟩
        have hhead := terminalTermDeepExpansion_error_smooth C γ scaleCoeff scaleRep h_src A E B t ht hm τ hτ M S
        have hAdd := subJetBound_add hU hhead (hsmooth S ts hts') hxU
          (hboundτ idx word hw z hz hb hrτ S hS hxS) (hbounds idx word hw z hz hb hrs S hS hxS)
        simpa only [List.map_cons, List.sum_cons, add_mul] using hAdd
  obtain ⟨H, D, hD, hH, hbound⟩ := hsum terms (fun _ h => h)
  refine ⟨H, D, hD, hH, ?_⟩
  intro idx word hw z hz hb hr
  have hwR : word ∈ R.derivatives := hw
  obtain ⟨S, hxS, hS, hSjets⟩ := exists_displayedParent_commonRoom
    C γ scaleCoeff scaleRep h_src (E idx) t ht hz (B.coverage idx z hb)
  rw [displayedTransitionRemainderJet_eq_terminal C γ scaleCoeff scaleRep h_src (E idx) t ht hm hz (B.coverage idx z hb) S hxS hS hSjets word]
  have hfun : (fun x : ComplexSpace (n + k) =>
      (terms.map fun τ =>
        let T := M + coreKidShift C t.sign t.band.val t.band.isLt τ
        let K := coreChildren C t.sign t.band.val t.band.isLt T
        τ.value (S.valuation x) - TaylorSeries.value (terminalChildValuation C t.sign hm x)
          (S.room.scaleValue t.band x) (TaylorSeries.truncate M
            (TaylorSeries.shift (τ.rate t.band) (TaylorSeries.mul [(0, BandExpansion.baseTerm τ)]
              (TaylorSeries.mul (BandExpansion.factorProduct K τ) (BandExpansion.positiveExpansion F K T τ)))))).sum) =
      fun x => (terms.map fun τ => Err S τ x).sum := by
    funext x
    apply congrArg List.sum
    apply List.map_congr_left
    intro τ hτ
    dsimp only
    rw [terminalRaisedSource_value_eq_deepExpansion C γ scaleCoeff scaleRep h_src A E B t ht hm
      _ _ τ hτ M le_rfl]
  rw [hfun]
  exact hbound idx word hwR z hz hb hr S hS hxS word (List.Sublist.refl word)

#print axioms displayedTerminalTransition_error_uniform

end Hilbert16.ExponentialMonomial
