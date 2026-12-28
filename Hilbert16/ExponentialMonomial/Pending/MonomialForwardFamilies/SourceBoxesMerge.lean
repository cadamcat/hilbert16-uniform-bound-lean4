import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedHistoryHeldCuts
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.SourceLabelsMergeSubset
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.SourceUsesMergeSubset
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.RoomCut
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem boxesMin_le_seed {α : Type} (f : α → ℝ) (a : ℝ) :
    ∀ xs : List α, (xs.map f).foldr min a ≤ a
  | [] => le_rfl
  | _ :: xs => (min_le_right _ _).trans (boxesMin_le_seed f a xs)

private theorem boxesMin_le_mem {α : Type} (f : α → ℝ) (a : ℝ) (x : α) :
    ∀ xs : List α, x ∈ xs → (xs.map f).foldr min a ≤ f x
  | [], hx => by cases hx
  | y :: ys, hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (boxesMin_le_mem f a x ys hx)

private theorem boxesMin_above {α : Type} (f : α → ℝ) (a r : ℝ) :
    ∀ xs : List α, r ≤ a → (∀ x ∈ xs, r ≤ f x) → r ≤ (xs.map f).foldr min a
  | [], h, _ => h
  | x :: xs, h, hx =>
      le_min (hx x List.mem_cons_self)
        (boxesMin_above f a r xs h (fun y hy => hx y (List.mem_cons_of_mem x hy)))

/-- Both boxes of the source cut of a merged working request equal the base boxes.
Proof sketch: `displayedSourceUses_merge_subset` and
`displayedOutputLabels_merge` put each new room use in the old list.
Thus the old minimum radius is at most the new one, by induction using
`le_min`. The room components of `hRQ` put both boxes of `Q` inside the old
cut balls, hence inside the new cut balls. Each new intersection equals the
corresponding box by `Set.Subset.antisymm`. Source: 03-separation.tex:91–98;
04-calculus.tex:299–306,315–354. -/
theorem displayedSourceBoxes_merge
    (F : FlagSignature m k) (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (R Q : PacketRequest m n k b)
    (hRQ : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q) :
    (displayedSourceRequest F C γ scaleCoeff scaleRep
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)).ordinary.smaller = Q.ordinary.smaller ∧
    (displayedSourceRequest F C γ scaleCoeff scaleRep
      (displayedMergeRequest F C γ scaleCoeff scaleRep R Q)).ordinary.larger = Q.ordinary.larger := by
  classical
  let M := displayedMergeRequest F C γ scaleCoeff scaleRep R Q
  have hUses : ∀ u ∈ displayedRoomUses F C γ scaleCoeff M,
      u ∈ displayedRoomUses F C γ scaleCoeff R := by
    intro u hu
    unfold displayedRoomUses at hu ⊢
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (displayedSourceUses_merge_subset F C γ scaleCoeff scaleRep R Q u hu)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
      exact List.mem_append_right _ (List.mem_map.mpr ⟨p,
        by simpa only [M, displayedOutputLabels_merge] using hp, rfl⟩)
  have hρ : displayedRequestRadius F C γ scaleCoeff scaleRep R ≤
      displayedRequestRadius F C γ scaleCoeff scaleRep M := by
    unfold displayedRequestRadius
    apply boxesMin_above
    · exact boxesMin_le_seed _ _ _
    · intro u hu
      exact boxesMin_le_mem _ _ u _ (hUses u hu)
  rcases hRQ with ⟨_, _, _, _, _, _, _, _, _, _, _, hsmall, hlarge, _⟩
  constructor
  · change Q.ordinary.smaller ∩ Metric.ball (fun j => (b j : ℂ))
        (displayedRequestRadius F C γ scaleCoeff scaleRep M) = Q.ordinary.smaller
    apply Set.Subset.antisymm Set.inter_subset_left
    intro x hx
    have hx' := hsmall hx
    change x ∈ R.ordinary.smaller ∩ Metric.ball (fun j => (b j : ℂ))
      (displayedRequestRadius F C γ scaleCoeff scaleRep R) at hx'
    exact ⟨hx, Metric.ball_subset_ball hρ hx'.2⟩
  · change Q.ordinary.larger ∩ Metric.ball (fun j => (b j : ℂ))
        (2 * displayedRequestRadius F C γ scaleCoeff scaleRep M) = Q.ordinary.larger
    apply Set.Subset.antisymm Set.inter_subset_left
    intro x hx
    have hx' := hlarge hx
    change x ∈ R.ordinary.larger ∩ Metric.ball (fun j => (b j : ℂ))
      (2 * displayedRequestRadius F C γ scaleCoeff scaleRep R) at hx'
    exact ⟨hx, Metric.ball_subset_ball (by linarith) hx'.2⟩

end Hilbert16.ExponentialMonomial
