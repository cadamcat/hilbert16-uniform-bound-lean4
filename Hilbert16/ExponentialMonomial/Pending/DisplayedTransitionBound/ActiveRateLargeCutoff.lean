import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateOccurrence
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.ActiveRateStepUniform
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepChildFactorSet
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.DeepRateArgumentError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.RateArgumentOccurrence
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Descending dependent rate approximations above the paid cutoff loss -/

noncomputable section

open Classical Set Filter
open scoped Topology

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every contributing rate difference has the original source-paid
cutoff decay, with any positive additional loss. The proof descends only
along nonzero flag edges; free rate differences vanish exactly. All
constants and thresholds precede members, points, words and common rooms. -/
theorem activeRateDifference_uniform_of_source_count
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hnext : t.band.val + 1 < m)
    (τ : TaylorTerm m t.band.val) (M : ℝ) (N0 : ℕ) (hparent : τ.factors.length ≤ N0)
    (hbound : ∀ (a : ℝ) (σ : TaylorTerm m (t.band.val + 1)),
      (a, σ) ∈ BandExpansion.positiveExpansion F
        (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) M τ → σ.coeff ≠ 0 →
      τ.factors.length + σ.factors.length ≤ N0)
    (eta : ℝ) (heta : 0 < eta)
    (hM : (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta < M)
    (hdepth : M ≤ max 0 t.budget + displayedTransitionDepth C γ t)
    (hside : 2 * (|K| + 1) / eta ≤ Q.minimumSideWeight)
    (l : Fin m) (hl : BandExpansion.ActiveRate F τ l)
    (epsilon : ℝ) (heps : 0 < epsilon)
    (hgap : epsilon < M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta) :
    let Kd := deepChildren C γ scaleCoeff scaleRep h_src A E B t ht
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
      ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
        ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
          (A.test idx).input z ∈ s.domain →
        ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
          (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
          S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
          (A.test idx).input z ∈ S.domain →
        deepChildFactorSet Kd (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
        SubJetBound (fun x => s.scaleValue l x - S.room.scaleValue l x -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.rateDifference F Kd M l))
          ((A.test idx).input z) word
          (D * Real.exp (-(M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta - epsilon) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
  intro Kd
  let G := M - (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta
  let Good := fun (l : Fin m) (a : ℝ) (H : RateThreshold m) (D : ℝ) =>
    ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
      ∀ z ∈ ((A.test idx).geometry.room t.sign t.band).fringe,
      (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
      ∀ (s : CurrentRoom C t.sign t.band), s.lift = (E idx).lift t.sign t.band →
        (A.test idx).input z ∈ s.domain →
      ∀ (terms : List (TaylorTerm m (t.band.val + 1)))
        (S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩ terms),
        S.room.lift = (E idx).lift t.sign ⟨t.band.val + 1, hnext⟩ →
        (A.test idx).input z ∈ S.domain →
      deepChildFactorSet Kd (displayedTerms C γ t.sign t.band t.prefixValues) ⊆ termFactors terms →
      SubJetBound (fun x => s.scaleValue l x - S.room.scaleValue l x -
        TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.rateDifference F Kd M l))
        ((A.test idx).input z) word
        (D * Real.exp (-a * (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re))
  have hall : ∀ l : Fin m, BandExpansion.ActiveRate F τ l →
      ∀ epsilon : ℝ, 0 < epsilon → epsilon < G →
      ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
        (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
        Good l (G - epsilon) H D := by
    intro l
    apply (measure fun l : Fin m => m - l.val).wf.induction l
    intro l ih hl eps hpos hgap
    by_cases hfree : l ∈ Set.range F.freeNode
    · refine ⟨⟨[]⟩, 0, le_rfl, by simp, ?_⟩
      intro idx word hw z hz hb hr s hs hxs terms S hSlift hxS hD
      obtain ⟨a, rfl⟩ := hfree
      have hev : (fun x => s.scaleValue (F.freeNode a) x - S.room.scaleValue (F.freeNode a) x -
          TaylorSeries.value (S.valuation x) (s.scaleValue t.band x)
            (BandExpansion.rateDifference F Kd M (F.freeNode a))) =ᶠ[𝓝 ((A.test idx).input z)]
          (fun _ => 0) := by
        filter_upwards [(s.domain_open.inter S.domain_open).mem_nhds ⟨hxs, hxS⟩] with x hx
        rw [s.free_rate_difference S.room a x ⟨hx.1, ((S.mem_domain x).mp hx.2).1⟩,
          BandExpansion.rateDifference, ite_eq_left (Set.mem_range_self a)]
        simp [TaylorSeries.value]
      intro v hv
      rw [(complexIndependentJet_eventuallyEq hev v).self_of_nhds]
      simpa only [zero_mul, norm_zero] using (subJetBound_const (0 : ℂ) ((A.test idx).input z) word) v hv
    · let J := {q : Fin m // l < q ∧ F.coefficient l q ≠ 0}
      have hqs : ∀ q : J, ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
          (∀ e ∈ H.comparisons, ∃ v ∈ A.threshold.comparisons, e.1 = v.1) ∧
          Good q.val (G - eps / 2) H D := by
        intro q
        have hrel : (measure fun l : Fin m => m - l.val).rel q.val l := by
          change m - q.val.val < m - l.val
          have hh := q.property.1
          have hi := l.isLt
          omega
        exact ih q.val hrel (BandExpansion.ActiveRate.later hl hfree q.property.1 q.property.2)
          (eps / 2) (by linarith) (by linarith)
      choose Hq Dq hDq hHq hq using hqs
      let Hlater : RateThreshold m := ⟨(Finset.univ.toList : List J).flatMap fun q => (Hq q).comparisons⟩
      let Dlater := ∑ q : J, Dq q
      have hDlater : 0 ≤ Dlater := Finset.sum_nonneg fun q _ => hDq q
      let Da := (∑ q ∈ Finset.univ.filter (l < ·), ‖(F.coefficient l q : ℂ)‖) * Dlater + B.constant
      have hDa : 0 ≤ Da := add_nonneg
        (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hDlater) B.constant_positive.le
      have hcost : 0 ≤ (2 * (N0 : ℝ) + 1 - (τ.factors.length : ℝ)) * eta := by
        have hp : (τ.factors.length : ℝ) ≤ (N0 : ℝ) := Nat.cast_le.mpr hparent
        apply mul_nonneg _ heta.le
        linarith [show (0 : ℝ) ≤ (N0 : ℝ) from Nat.cast_nonneg N0]
      obtain ⟨Hs, Ds, hDs, hHs, hstep⟩ := activeRateDifference_step_uniform_of_argument_error
        C γ scaleCoeff scaleRep h_src A E B K hG t ht hnext τ M N0 hparent hbound
        l hl hfree eta heta hM hside (G - eps / 2) (eps / 8) (eps / 8) (eps / 2) Da
        (by linarith) (by linarith) (by linarith) (by linarith) hDa (by dsimp [G]; linarith)
      let H : RateThreshold m := ⟨Hs.comparisons ++ Hlater.comparisons⟩
      refine ⟨H, Ds, hDs, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hHs e he
        · obtain ⟨q, _, he⟩ := List.mem_flatMap.mp he
          exact hHq q e he
      · intro idx word hw z hz hb hr s hs hxs terms S hSlift hxS hD
        have hrs : Hs.Ready (A.test idx).path z.re := fun e he => hr e (List.mem_append_left _ he)
        have hrd : ∀ q : J, (Hq q).Ready (A.test idx).path z.re := by
          intro q e he
          exact hr e (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), he⟩))
        have hdiff : ∀ q, l < q → F.coefficient l q ≠ 0 → SubJetBound
            (fun x => s.scaleValue q x - S.room.scaleValue q x -
              TaylorSeries.value (S.valuation x) (s.scaleValue t.band x) (BandExpansion.rateDifference F Kd M q))
            ((A.test idx).input z) word
            (Dlater * Real.exp (-(G - eps / 2) *
              (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re)) := by
          intro q hlq hcq
          let qJ : J := ⟨q, hlq, hcq⟩
          have hh := hq qJ idx word hw z hz hb (hrd qJ) s hs hxs terms S hSlift hxS hD
          exact hh.mono (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun q _ => hDq q) (Finset.mem_univ qJ)) (Real.exp_nonneg _))
        have harg := deepRateArgument_error_of_later_errors C γ scaleCoeff scaleRep h_src A E B
          t ht hnext M l (G - eps / 2) Dlater (by dsimp [G]; linarith)
          idx word hw z hz hb s hs hxs S hSlift hxS hD hdiff
        have hh := hstep idx word hw z hz hb hrs s hs hxs terms S hSlift hxS hD harg
        have heq : G - eps / 2 - eps / 2 = G - eps := by ring
        simpa only [heq] using hh
  exact hall l hl epsilon heps hgap

end Hilbert16.ExponentialMonomial
