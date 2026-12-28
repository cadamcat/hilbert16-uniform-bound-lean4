import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundWeightEnvelope
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedBackgroundChildrenWeighted
import Hilbert16.ExponentialMonomial.Pending.DisplayedDeepBackgroundChildRequest
import Hilbert16.ExponentialMonomial.Pending.DisplayedSideQuarterMargin
import Hilbert16.ExponentialMonomial.Pending.PrefixTruncationSourceContainment
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.Separation.CollarDefects
/-! # Uniform finite tails of actual deep background expansions -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

private theorem listSum_nonneg {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact add_nonneg (h a (by simp)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem listMap_mul_right_sum {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, add_mul]

private theorem flatMap_sum_ge_mem {α : Type} (l : List α) (f : α → List ℝ) (a : α)
    (ha : a ∈ l) (hnn : ∀ b ∈ l, ∀ x ∈ f b, 0 ≤ x) :
    (f a).sum ≤ (l.flatMap f).sum := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
    rw [List.flatMap_cons, List.sum_append]
    rw [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact le_add_of_nonneg_right (listSum_nonneg fun x hx => by
        obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
        exact hnn c (List.mem_cons_of_mem _ hc) x hx)
    · have hhead : 0 ≤ (f b).sum :=
        listSum_nonneg fun x hx => hnn b (by simp) x hx
      exact le_trans (ih ha fun c hc => hnn c (List.mem_cons_of_mem _ hc))
        (le_add_of_nonneg_left hhead)

private theorem map_word_sum_le_flatMap {α β : Type} (as : List α) (bs : List β) (b0 : β)
    (hb0 : b0 ∈ bs) (f : α → β → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    (as.map fun a => f a b0).sum ≤ (as.flatMap fun a => bs.map fun b => f a b).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append]
    refine add_le_add ?_ ih
    exact List.single_le_sum
      (fun x hx => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
        exact hf a b) _ (List.mem_map.mpr ⟨b0, hb0, rfl⟩)

private theorem backgroundChildWeightFactor_nonneg {m n k : ℕ} (F : FlagSignature m k)
    (j : Fin m) (a B K : ℝ) (word : List (ComplexDerivativeSlot (n + k))) :
    0 ≤ polySourceChildWeightFactor F j a B K word := by
  unfold polySourceChildWeightFactor
  refine listSum_nonneg ?_
  intro x hx
  obtain ⟨qp, _, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (transitionWeightJetFactor_nonneg F j qp.1 a B _) (Real.exp_nonneg _)

private theorem toList_map_sum_eq_finset_sum (s : Finset ℝ) (f : ℝ → ℝ) :
    (s.toList.map f).sum = ∑ a ∈ s, f a :=
  Finset.sum_map_toList s f

private theorem backgroundWeightFactor_sum_le_envelope {Tag : Type} {m n k : ℕ}
    (F : FlagSignature m k) {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (R : PacketRequest m n k b) (Bweight K : ℝ) (t : TransitionRequest m)
    (ht : t ∈ R.transitions) (l : Fin m) (J : Finset ℝ)
    (hJ : J ⊆ (sourcePrefixTruncation (C.backgroundAtlas l).tree t.sign t.band 0
      (max 0 t.budget + displayedTransitionDepth C γ t)).terms)
    (word : List (ComplexDerivativeSlot (n + k))) (hword : word ∈ R.derivatives) :
    (∑ a ∈ J, polySourceChildWeightFactor F t.band a Bweight |K| word) ≤
      displayedBackgroundWeightEnvelope F C γ R Bweight K := by
  let M : ℝ := max 0 t.budget + displayedTransitionDepth C γ t
  let terms := (sourcePrefixTruncation (C.backgroundAtlas l).tree t.sign t.band 0 M).terms
  let fac : ℝ → ℝ := fun a => polySourceChildWeightFactor F t.band a Bweight |K| word
  have hfac : ∀ a, 0 ≤ fac a := fun a =>
    backgroundChildWeightFactor_nonneg F t.band a Bweight |K| word
  have hJsum : (∑ a ∈ J, fac a) ≤ ∑ a ∈ terms, fac a :=
    Finset.sum_le_sum_of_subset_of_nonneg hJ fun a _ _ => hfac a
  let block (t' : TransitionRequest m) (l' : Fin m) : List ℝ :=
    (sourcePrefixTruncation (C.backgroundAtlas l').tree t'.sign t'.band 0
      (max 0 t'.budget + displayedTransitionDepth C γ t')).terms.toList.flatMap fun a =>
        R.derivatives.toList.map fun w =>
          polySourceChildWeightFactor F t'.band a Bweight |K| w
  let row (t' : TransitionRequest m) : List ℝ :=
    (List.finRange m).flatMap fun l' => block t' l'
  have hblock_nn : ∀ t' l' x, x ∈ block t' l' → 0 ≤ x := by
    intro t' l' x hx
    obtain ⟨a, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    exact backgroundChildWeightFactor_nonneg F t'.band a Bweight |K| w
  have hrow_nn : ∀ t' x, x ∈ row t' → 0 ≤ x := by
    intro t' x hx
    obtain ⟨l', _, hx⟩ := List.mem_flatMap.mp hx
    exact hblock_nn t' l' x hx
  have hterms : (terms.toList.map fac).sum ≤ (block t l).sum := by
    simpa [block, fac, terms, M] using
      map_word_sum_le_flatMap terms.toList R.derivatives.toList word
        (Finset.mem_toList.mpr hword)
        (fun a w => polySourceChildWeightFactor F t.band a Bweight |K| w)
        (fun a w => backgroundChildWeightFactor_nonneg F t.band a Bweight |K| w)
  have hblock_row : (block t l).sum ≤ (row t).sum :=
    flatMap_sum_ge_mem (List.finRange m) (block t) l (List.mem_finRange l)
      fun l' _ x hx => hblock_nn t l' x hx
  have hrow_all : (row t).sum ≤ (R.transitions.flatMap row).sum :=
    flatMap_sum_ge_mem R.transitions row t ht fun t' _ x hx => hrow_nn t' x hx
  have hall : (R.transitions.flatMap row).sum ≤
      displayedBackgroundWeightEnvelope F C γ R Bweight K := by
    unfold displayedBackgroundWeightEnvelope
    change (R.transitions.flatMap row).sum ≤ 1 + (R.transitions.flatMap row).sum
    exact le_add_of_nonneg_left zero_le_one
  have hfin : (∑ a ∈ terms, fac a) ≤ (block t l).sum := by
    rw [← toList_map_sum_eq_finset_sum]
    exact hterms
  exact hJsum.trans (hfin.trans (hblock_row.trans (hrow_all.trans hall)))

/-- The weighted-child estimate sums over every actual sub-tail with a>=L.
Choose its threshold/Bweight and the canonical finite weight envelope. Actual
truncation containment bounds all prefactors by that envelope. Since ReZ>=0,
replace each exp(-(a-1/2)*ReZ) by exp(-(L-1/2)*ReZ), then use norm_sum_le.
The one constant works for all members, points, cutoffs and finite sub-tails.
Source: 04-calculus.tex:291–308. -/
theorem displayedBackgroundTail_weighted_bound {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E
      (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hnext : t.band.val + 1 < m) (l : Fin m) (L : ℝ) (J : Finset ℝ),
        J ⊆ (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B
          t ht l).truncation.terms → (∀ a ∈ J, L ≤ a) →
        ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A.test idx).geometry.room t.sign t.band).fringe →
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ‖∑ a ∈ J, ((wordSplits word).map fun qp =>
          transitionWeightJet (E idx) t.sign t.band a qp.1 z *
            ((E idx).backgroundRaw l t.sign (PacketLabel.child t.band 0 a)).jet qp.2 z).sum‖ ≤
          D * Real.exp (-(L - (1 / 2 : ℝ)) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨Hg, hHgExpr, hGat⟩ := hG
  have heta : (0 : ℝ) < 1 / 4 := by norm_num
  have hmargin : 2 * (|K| + 1) / (1 / 4 : ℝ) ≤ Q.minimumSideWeight := by
    have hcoe : 2 * (|K| + 1) / (1 / 4 : ℝ) = 8 * (|K| + 1) := by
      rw [div_eq_mul_inv, inv_div, div_one]
      ring
    rw [hcoe]
    exact (eight_mul_abs_growth_le_displayedSideNeed F C γ scaleCoeff R K).trans hside
  obtain ⟨Hn, hHnExpr, hphase⟩ :=
    next_phase_growth_at_margin B.toUniformPacketBounds |K| (abs_nonneg K) (1 / 4) heta hmargin
  obtain ⟨Bweight, _hBweight, hweight⟩ :=
    transitionWeightJet_family_small_loss B (1 / 4) heta
  let Hloss := transitionWeightLossThreshold A (1 / 4)
  let H : RateThreshold m := ⟨Hg.comparisons ++ Hn.comparisons ++ Hloss.comparisons⟩
  let D : ℝ := displayedBackgroundWeightEnvelope F C γ R Bweight K
  have hD : 0 ≤ D := by
    unfold D displayedBackgroundWeightEnvelope
    exact le_trans zero_le_one (le_add_of_nonneg_right (listSum_nonneg fun x hx => by
      obtain ⟨t', ht', hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨l', _, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨a, _, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      exact backgroundChildWeightFactor_nonneg F t'.band a Bweight |K| w))
  refine ⟨H, D, hD, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hHgExpr e he
      · exact hHnExpr e he
    · exact transitionWeightLossThreshold_expressions A (1 / 4) e he
  · intro t ht hnext l L J hJ hL idx word hword z hz hBready hHready
    let U := displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l
    have hJsource : J ⊆ (sourcePrefixTruncation (C.backgroundAtlas l).tree t.sign t.band 0
        (max 0 t.budget + displayedTransitionDepth C γ t)).terms :=
      hJ.trans (prefixTruncation_terms_subset_source _ _ _ _ _ U.truncation U.truncation_terms)
    have hsumFactor :=
      backgroundWeightFactor_sum_le_envelope F C γ R Bweight K t ht l J hJsource word hword
    let S : ℝ := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    have hS : 0 ≤ S := fringe_diagonal_real_nonneg idx t.sign t.band hz
    have hReadyHg : Hg.Ready (A.test idx).path z.re :=
      fun e he => hHready e (List.mem_append_left _ (List.mem_append_left _ he))
    have hReadyHn : Hn.Ready (A.test idx).path z.re :=
      fun e he => hHready e (List.mem_append_left _ (List.mem_append_right _ he))
    have hReadyLoss : Hloss.Ready (A.test idx).path z.re :=
      fun e he => hHready e (List.mem_append_right _ he)
    have hbelow : z ∈ ((A.test idx).geometry.room t.sign t.band).belowSide :=
      BandRoom.fringe_subset_belowSide _ hz
    let term : ℝ → ℂ := fun a =>
      ((wordSplits word).map fun qp =>
        transitionWeightJet (E idx) t.sign t.band a qp.1 z *
          ((E idx).backgroundRaw l t.sign (PacketLabel.child t.band 0 a)).jet qp.2 z).sum
    have hpoint : ∀ a ∈ J, ‖term a‖ ≤
        polySourceChildWeightFactor F t.band a Bweight |K| word *
          Real.exp (-(a - (1 / 2 : ℝ)) * S) := by
      intro a ha
      have hreq := displayedDeepBackgroundChild_requested C γ scaleCoeff scaleRep h_src A E B
        t ht l hnext (hJ ha)
      have hfringe := displayedDeepBackgroundChild_fringe C γ scaleCoeff scaleRep h_src A E B
        t ht l (hJ ha)
      let next : Fin m := ⟨t.band.val + 1, hnext⟩
      let α : Space next.val := Fin.snoc (0 : Space t.band.val) a
      have hlabel : (⟨next.castSucc, α⟩ : PacketLabel m) =
          PacketLabel.child t.band (0 : Space t.band.val) a := by
        change _ = (⟨next.castSucc, Fin.snoc (0 : Space t.band.val) a⟩ : PacketLabel m)
        rfl
      have hzNext := fringe_subset_next_belowSide (A.test idx).geometry hnext hz
      have hscaleNext : 0 ≤
          (((A.test idx).geometry.determination t.sign next).scale next z).re :=
        ((A.test idx).geometry.scale_re_positive (le_refl next) hzNext.1.1).le
      have hent : 0 ≤ (A.test idx).path.enteringExceptional next :=
        (A.test idx).path.enteringExceptional_nonnegative next
      have hwordQ : word ∈ Q.derivatives := h_src.2.2.1 hword
      have hsplit : ∀ qp ∈ wordSplits word,
          ‖transitionWeightJet (E idx) t.sign t.band a qp.1 z *
            ((E idx).backgroundRaw l t.sign (PacketLabel.child t.band 0 a)).jet qp.2 z‖ ≤
            transitionWeightJetFactor F t.band qp.1 a Bweight (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp |K| * Real.exp (-(a - (1 / 2 : ℝ)) * S) := by
        intro qp hqp
        have hsub := wordSplits_sublist word qp hqp
        have hqp1 : qp.1 ∈ Q.derivatives :=
          Q.derivatives_sublist word hwordQ qp.1 hsub.1
        have hqp2 : qp.2 ∈ R.derivatives :=
          R.derivatives_sublist word hword qp.2 hsub.2
        have hwt := hweight idx t.sign t.band a qp.1 hqp1 z hbelow hBready.2 hReadyLoss
        have hraw := hGat.background_raw_growth idx t.sign next α l hreq qp.2 hqp2 z
          hzNext.1 ⟨hBready.1, hReadyHg⟩
          ⟨_, hfringe, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩
        rw [hlabel] at hraw
        have hup : logPlusNorm (((E idx).backgroundRaw l t.sign
            (PacketLabel.child t.band 0 a)).jet qp.2 z) ≤
            |K| * (((A.test idx).geometry.determination t.sign next).scale next z).re +
              |K| * (A.test idx).path.enteringExceptional next := by
          refine (hraw.trans ?_)
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_right (le_abs_self K) hscaleNext
          · exact mul_le_mul_of_nonneg_right (le_abs_self K) hent
        have hchildLog := hphase idx t.sign t.band hnext z hz hBready.2 hReadyHn _ hup
        have hchild : ‖((E idx).backgroundRaw l t.sign (PacketLabel.child t.band 0 a)).jet
            qp.2 z‖ ≤ Real.exp ((1 / 4 : ℝ) * S + |K|) :=
          Hilbert16.Separation.norm_le_exp_of_logPlusNorm_le hchildLog
        have hWf : 0 ≤ transitionWeightJetFactor F t.band qp.1 a Bweight
            (((m : ℝ) + 1) * Real.exp 1) :=
          transitionWeightJetFactor_nonneg _ _ _ _ _ _
        rw [norm_mul]
        refine (mul_le_mul hwt hchild (norm_nonneg _)
          (mul_nonneg hWf (Real.exp_nonneg _))).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        have hexp : -(a - (1 / 4 : ℝ)) * S + ((1 / 4 : ℝ) * S + |K|) =
            |K| + -(a - (1 / 2 : ℝ)) * S := by ring
        rw [hexp, Real.exp_add, ← mul_assoc]
      calc
        ‖term a‖ ≤ ((wordSplits word).map fun qp =>
            ‖transitionWeightJet (E idx) t.sign t.band a qp.1 z *
              ((E idx).backgroundRaw l t.sign (PacketLabel.child t.band 0 a)).jet qp.2 z‖).sum :=
          norm_list_sum_le_map _ _
        _ ≤ ((wordSplits word).map fun qp =>
            transitionWeightJetFactor F t.band qp.1 a Bweight (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp |K| * Real.exp (-(a - (1 / 2 : ℝ)) * S)).sum :=
          List.sum_le_sum hsplit
        _ = polySourceChildWeightFactor F t.band a Bweight |K| word *
            Real.exp (-(a - (1 / 2 : ℝ)) * S) := by
          rw [polySourceChildWeightFactor]
          exact listMap_mul_right_sum (wordSplits word)
            (fun qp => transitionWeightJetFactor F t.band qp.1 a Bweight
              (((m : ℝ) + 1) * Real.exp 1) * Real.exp |K|)
            (Real.exp (-(a - (1 / 2 : ℝ)) * S))
    have hmono : ∀ a ∈ J,
        polySourceChildWeightFactor F t.band a Bweight |K| word *
          Real.exp (-(a - (1 / 2 : ℝ)) * S) ≤
        polySourceChildWeightFactor F t.band a Bweight |K| word *
          Real.exp (-(L - (1 / 2 : ℝ)) * S) := by
      intro a ha
      have hfac := backgroundChildWeightFactor_nonneg F t.band a Bweight |K| word
      have hord : -(a - (1 / 2 : ℝ)) * S ≤ -(L - (1 / 2 : ℝ)) * S := by
        have hLa : (L - (1 / 2 : ℝ)) * S ≤ (a - (1 / 2 : ℝ)) * S :=
          mul_le_mul_of_nonneg_right (by linarith [hL a ha]) hS
        linarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hord) hfac
    calc
      ‖∑ a ∈ J, term a‖ ≤ ∑ a ∈ J, ‖term a‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ J, polySourceChildWeightFactor F t.band a Bweight |K| word *
          Real.exp (-(a - (1 / 2 : ℝ)) * S) := Finset.sum_le_sum hpoint
      _ ≤ ∑ a ∈ J, polySourceChildWeightFactor F t.band a Bweight |K| word *
          Real.exp (-(L - (1 / 2 : ℝ)) * S) := Finset.sum_le_sum hmono
      _ = (∑ a ∈ J, polySourceChildWeightFactor F t.band a Bweight |K| word) *
          Real.exp (-(L - (1 / 2 : ℝ)) * S) := by
        rw [Finset.sum_mul]
      _ ≤ D * Real.exp (-(L - (1 / 2 : ℝ)) * S) :=
        mul_le_mul_of_nonneg_right hsumFactor (Real.exp_nonneg _)

end Hilbert16.ExponentialMonomial
