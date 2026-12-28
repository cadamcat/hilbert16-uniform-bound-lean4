import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.Pending.DisplayedDeepBackgroundChildRequest
import Hilbert16.ExponentialMonomial.Pending.DisplayedSideQuarterMargin
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Growth of actual deep background children on the owning fringe -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

/-- Actual deep zero-prefix child jets spend one quarter of the current phase.
Extract hG's threshold and use displayedDeepBackgroundChild_requested at the
ACTUAL child. fringe_subset_next_belowSide supplies its next-band growth domain.
Replace K by |K| using nonnegative next phase/entering term. Apply the existing
next_phase_growth_at_margin with eta=1/4 and the displayed side bound, then
concatenate thresholds with their original expression provenance.
Source: 04-calculus.tex:141–158,299–308; 03-separation.tex:142–155. -/
theorem displayedDeepBackgroundChildren_fringe_growth {Tag : Type} {m n k : ℕ}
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
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ u ∈ A.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hnext : t.band.val + 1 < m) (l : Fin m) (a : ℝ),
        a ∈ (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B
          t ht l).truncation.terms →
        ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A.test idx).geometry.room t.sign t.band).fringe →
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        logPlusNorm (((E idx).backgroundRaw l t.sign
          (PacketLabel.child t.band 0 a)).jet word z) ≤
          (1 / 4 : ℝ) *
            (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re + |K| := by
  obtain ⟨Hg, hHg, hG_at⟩ := hG
  have heta_pos : 0 < (1 / 4 : ℝ) := by norm_num
  have hsideMargin : 2 * (|K| + 1) / (1 / 4 : ℝ) ≤ Q.minimumSideWeight := by
    have h8 : 2 * (|K| + 1) / (1 / 4 : ℝ) = 8 * (|K| + 1) := by ring
    rw [h8]
    exact (eight_mul_abs_growth_le_displayedSideNeed F C γ scaleCoeff R K).trans hside
  obtain ⟨Hm, hHm, hmarginGrowth⟩ :=
    next_phase_growth_at_margin B.toUniformPacketBounds |K| (abs_nonneg K)
      (1 / 4 : ℝ) heta_pos hsideMargin
  let H : RateThreshold m := ⟨Hg.comparisons ++ Hm.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHg e he
    · exact hHm e he
  · intro t ht hnext l a ha idx word hword z hz hreadyB hreadyH
    have hreadyHg : Hg.Ready (A.test idx).path z.re := by
      intro e he
      exact hreadyH e (List.mem_append_left _ he)
    have hreadyHm : Hm.Ready (A.test idx).path z.re := by
      intro e he
      exact hreadyH e (List.mem_append_right _ he)
    let jNext : Fin m := ⟨t.band.val + 1, hnext⟩
    have hreq : RequestedBackgroundLabel
        (displayedSourceRequest F C γ scaleCoeff scaleRep R)
        t.sign jNext (Fin.snoc (0 : Space t.band.val) a) l :=
      displayedDeepBackgroundChild_requested C γ scaleCoeff scaleRep h_src A E B
        t ht l hnext ha
    have hzNext := fringe_subset_next_belowSide (A.test idx).geometry hnext hz
    have hraw := hG_at.background_raw_growth idx t.sign jNext
      (Fin.snoc (0 : Space t.band.val) a) l hreq word hword z hzNext.1 ⟨hreadyB.1, hreadyHg⟩
      ⟨_, displayedDeepBackgroundChild_fringe C γ scaleCoeff scaleRep h_src A E B
          t ht l ha,
        rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩
    have hscale_pos : 0 < (((A.test idx).geometry.determination t.sign jNext).scale jNext z).re :=
      (A.test idx).geometry.scale_re_positive le_rfl hzNext.1.1
    have henter_nonneg : 0 ≤ (A.test idx).path.enteringExceptional jNext :=
      (A.test idx).path.enteringExceptional_nonnegative jNext
    have hK_le_abs : K ≤ |K| := le_abs_self K
    have hsum_nonneg : 0 ≤ (((A.test idx).geometry.determination t.sign jNext).scale jNext z).re +
        (A.test idx).path.enteringExceptional jNext :=
      add_nonneg hscale_pos.le henter_nonneg
    have hK_bound :
        K * (((A.test idx).geometry.determination t.sign jNext).scale jNext z).re +
          K * (A.test idx).path.enteringExceptional jNext ≤
        |K| * (((A.test idx).geometry.determination t.sign jNext).scale jNext z).re +
          |K| * (A.test idx).path.enteringExceptional jNext := by
      calc
        K * (((A.test idx).geometry.determination t.sign jNext).scale jNext z).re +
            K * (A.test idx).path.enteringExceptional jNext =
          K * ((((A.test idx).geometry.determination t.sign jNext).scale jNext z).re +
            (A.test idx).path.enteringExceptional jNext) := by ring
        _ ≤ |K| * ((((A.test idx).geometry.determination t.sign jNext).scale jNext z).re +
            (A.test idx).path.enteringExceptional jNext) :=
          mul_le_mul_of_nonneg_right hK_le_abs hsum_nonneg
        _ = |K| * (((A.test idx).geometry.determination t.sign jNext).scale jNext z).re +
            |K| * (A.test idx).path.enteringExceptional jNext := by ring
    have hgrowthNext :
        logPlusNorm (((E idx).backgroundRaw l t.sign
          (PacketLabel.child t.band 0 a)).jet word z) ≤
        |K| * (((A.test idx).geometry.determination t.sign jNext).scale jNext z).re +
          |K| * (A.test idx).path.enteringExceptional jNext :=
      hraw.trans hK_bound
    exact hmarginGrowth idx t.sign t.band hnext z hz hreadyB.2 hreadyHm _ hgrowthNext

end Hilbert16.ExponentialMonomial
