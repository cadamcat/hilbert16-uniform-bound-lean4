import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.NumericalWeightThreshold
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-!
# Uniform weighted background children at their canonical budgets

Source: 04-calculus.tex:101–109,141–158,299–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Hilbert16.CleanRoom
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The finite Leibniz prefactor of a weighted background child. -/
def frameBackgroundChildWeightFactor (F : FlagSignature m k) (j : Fin m)
    (a B D : ℝ) (word : List (ComplexDerivativeSlot (n + k))) : ℝ :=
  ((wordSplits word).map fun uv =>
    transitionWeightJetFactor F j uv.1 a B (((m : ℝ) + 1) * Real.exp 1) * D).sum

/-- One finite constant bounds every canonical background child count and Leibniz prefactor. -/
theorem frameBackgroundChild_finite_bounds (R : PacketRequest m n k b) (B D : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m),
        t ∈ R.transitions →
          ((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms.card : ℝ) ≤ M ∧
          ∀ a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms,
            ∀ word ∈ R.derivatives, frameBackgroundChildWeightFactor F j a B D word ≤ M := by
  classical
  let I : Finset (Fin m × Bool × Fin m × TransitionRequest m) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ R.transitions.toFinset))
  let f : Fin m × Bool × Fin m × TransitionRequest m → ℝ := fun x =>
    ((sourcePrefixTruncation (C.backgroundAtlas x.1).tree x.2.1 x.2.2.1 0
      x.2.2.2.budget).terms.card : ℝ) +
      ∑ a ∈ (sourcePrefixTruncation (C.backgroundAtlas x.1).tree x.2.1 x.2.2.1 0
        x.2.2.2.budget).terms, ∑ word ∈ R.derivatives,
          |frameBackgroundChildWeightFactor F x.2.2.1 a B D word|
  have hfnn : ∀ x, 0 ≤ f x := fun x => add_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let M : ℝ := 1 + ∑ x ∈ I, f x
  refine ⟨M, le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hfnn x), ?_⟩
  intro l sign j t ht
  have hI : (l, sign, j, t) ∈ I :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mpr ht⟩⟩⟩
  have hfle : f (l, sign, j, t) ≤ M :=
    (Finset.single_le_sum (fun x _ => hfnn x) hI).trans (le_add_of_nonneg_left zero_le_one)
  constructor
  · exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans hfle
  · intro a ha word hw
    have hword : |frameBackgroundChildWeightFactor F j a B D word| ≤
        ∑ w ∈ R.derivatives, |frameBackgroundChildWeightFactor F j a B D w| :=
      Finset.single_le_sum (f := fun w => |frameBackgroundChildWeightFactor F j a B D w|)
        (fun _ _ => abs_nonneg _) hw
    have hchild : (∑ w ∈ R.derivatives, |frameBackgroundChildWeightFactor F j a B D w|) ≤
        ∑ a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms,
          ∑ w ∈ R.derivatives, |frameBackgroundChildWeightFactor F j a B D w| :=
      Finset.single_le_sum (f := fun a =>
        ∑ w ∈ R.derivatives, |frameBackgroundChildWeightFactor F j a B D w|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ha
    exact (le_abs_self _).trans (hword.trans (hchild.trans
      ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hfle)))

private theorem sum_map_mul_right {α : Type} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

variable (R X : PacketRequest m n k b)
  (hprep : (frameBackgroundSourceRequest C R).Refines X)
  {ι : Type} (T : ControlledPacketTests F b X ι)
  (E : ∀ i, PacketEvaluation C (T.test i))
  (K : ℝ) (hK : 0 ≤ K)
  (hgrowth : PacketLabelGrowth T E (frameBackgroundSourceRequest C R) K)

include hprep hK hgrowth in
/-- Every canonical background child above the budget has a uniform exponentially decaying weighted jet
on the admitted fringe. Source: 04-calculus.tex:46–77,95–158,288–313. -/
theorem frameBackgroundChildren_weighted_bound_with_terminal_tail
    (Bctx : DifferentiatedPacketBounds T E)
    (hside : 4 * (K + 1) / frameBackgroundMargin C R ≤ X.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      (m = 1 → CommonFar T H) ∧
      ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m),
        t ∈ R.transitions → t.Matches sign j 0 → ∀ a ∈
          (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms,
          t.budget < a → ∀ i (word : List (ComplexDerivativeSlot (n + k))),
            word ∈ R.derivatives → ∀ z ∈ ((T.test i).geometry.room sign j).fringe,
              (T.test i).InWindow Bctx.threshold z.re → H.Ready (T.test i).path z.re →
              ‖((wordSplits word).map fun uv => transitionWeightJet (E i) sign j a uv.1 z *
                ((E i).backgroundRaw l sign (PacketLabel.child j 0 a)).jet uv.2 z).sum‖ ≤
                D * Real.exp (-t.budget *
                  (((T.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨Hchild, Dchild, hDchild, hchildExpr, terminal, hchild⟩ :=
    frameBackgroundChildren_fringe_norm_with_terminal_tail R X T E K hK hgrowth hprep
      Bctx.toUniformPacketBounds hside
  let δ := frameBackgroundMargin C R
  have hδ : 0 < δ := (frameBackgroundMargin_spec C R).1
  obtain ⟨B, _, hweight⟩ := transitionWeightJet_family_small_loss Bctx (δ / 2)
    (div_pos hδ (by norm_num))
  obtain ⟨D, hD, hfinite⟩ := frameBackgroundChild_finite_bounds (C := C) R B Dchild
  let Hweight := transitionWeightLossThreshold T (δ / 2)
  let H : RateThreshold m := ⟨Hchild.comparisons ++ Hweight.comparisons⟩
  have hRX : R.Refines X := (frameBackgroundSourceRequest_refines C R).trans hprep
  refine ⟨H, D, hD, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hchildExpr e he
    · exact transitionWeightLossThreshold_expressions T (δ / 2) e he
  · intro oneBand d hd
    have mem : d ∈ Hchild.comparisons ++ Hweight.comparisons := hd
    rw [terminal oneBand, List.nil_append] at mem
    exact transitionWeightLossThreshold_commonFar T (δ / 2) d mem
  · intro l sign j t ht matchAt a ha habove i word hw z hz hb hr
    have hrchild : Hchild.Ready (T.test i).path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hrweight : Hweight.Ready (T.test i).path z.re :=
      fun e he => hr e (List.mem_append_right _ he)
    let S := (((T.test i).geometry.determination sign j).scale j z).re
    have hS : 0 ≤ S := packetTestScale_nonneg (T.test i) sign j z hz.1
    have hterm : ∀ uv ∈ wordSplits word,
        ‖transitionWeightJet (E i) sign j a uv.1 z *
          ((E i).backgroundRaw l sign (PacketLabel.child j 0 a)).jet uv.2 z‖ ≤
          (transitionWeightJetFactor F j uv.1 a B (((m : ℝ) + 1) * Real.exp 1) * Dchild) *
            Real.exp ((δ - a) * S) := by
      intro uv huv
      have hsub := wordSplits_sublist word uv huv
      have hleft := R.derivatives_sublist word hw uv.1 hsub.1
      have hright := R.derivatives_sublist word hw uv.2 hsub.2
      have hwt := hweight i sign j a uv.1 (hRX.2.2.1 hleft) z
        (BandRoom.fringe_subset_belowSide _ hz) hb.2 hrweight
      have hch := hchild l sign j t ht matchAt a ha i uv.2 hright z hz hb hrchild
      rw [norm_mul]
      calc
        _ ≤ (transitionWeightJetFactor F j uv.1 a B (((m : ℝ) + 1) * Real.exp 1) *
              Real.exp (-(a - δ / 2) * S)) *
            (Dchild * Real.exp (δ / 2 * S)) :=
          mul_le_mul hwt hch (norm_nonneg _) (mul_nonneg
            (transitionWeightJetFactor_nonneg F j uv.1 a B (((m : ℝ) + 1) * Real.exp 1))
            (Real.exp_nonneg _))
        _ = (transitionWeightJetFactor F j uv.1 a B (((m : ℝ) + 1) * Real.exp 1) * Dchild) *
            (Real.exp (-(a - δ / 2) * S) * Real.exp (δ / 2 * S)) := by ring
        _ = (transitionWeightJetFactor F j uv.1 a B (((m : ℝ) + 1) * Real.exp 1) * Dchild) *
            Real.exp ((δ - a) * S) := by
          rw [← Real.exp_add]
          congr 2
          ring
    have hsum := (norm_list_sum_le_map (wordSplits word) fun uv =>
      transitionWeightJet (E i) sign j a uv.1 z *
        ((E i).backgroundRaw l sign (PacketLabel.child j 0 a)).jet uv.2 z).trans
      (list_sum_le_sum_map (wordSplits word) _ _ hterm)
    have hgap := ((frameBackgroundMargin_spec C R).2.2 l sign j t ht a ha).1 habove
    have hexp : Real.exp ((δ - a) * S) ≤ Real.exp (-t.budget * S) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [δ]; linarith) hS)
    have hfactor : 0 ≤ frameBackgroundChildWeightFactor F j a B Dchild word := by
      unfold frameBackgroundChildWeightFactor
      apply List.sum_nonneg
      intro v hv
      obtain ⟨uv, _, rfl⟩ := List.mem_map.mp hv
      exact mul_nonneg (transitionWeightJetFactor_nonneg F j uv.1 a B
        (((m : ℝ) + 1) * Real.exp 1)) (zero_le_one.trans hDchild)
    calc
      _ ≤ ((wordSplits word).map fun uv =>
          (transitionWeightJetFactor F j uv.1 a B (((m : ℝ) + 1) * Real.exp 1) * Dchild) *
            Real.exp ((δ - a) * S)).sum := hsum
      _ = frameBackgroundChildWeightFactor F j a B Dchild word * Real.exp ((δ - a) * S) :=
        sum_map_mul_right _ _ _
      _ ≤ frameBackgroundChildWeightFactor F j a B Dchild word * Real.exp (-t.budget * S) :=
        mul_le_mul_of_nonneg_left hexp hfactor
      _ ≤ D * Real.exp (-t.budget * S) :=
        mul_le_mul_of_nonneg_right ((hfinite l sign j t ht).2 a ha word hw) (Real.exp_nonneg _)

include hprep hK hgrowth in
/-- Every retained background child has a uniform weighted bound above the requested budget. -/
theorem frameBackgroundChildren_weighted_bound
    (Bctx : DifferentiatedPacketBounds T E)
    (hside : 4 * (K + 1) / frameBackgroundMargin C R ≤ X.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m),
        t ∈ R.transitions → t.Matches sign j 0 → ∀ a ∈
          (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms,
          t.budget < a → ∀ i (word : List (ComplexDerivativeSlot (n + k))),
            word ∈ R.derivatives → ∀ z ∈ ((T.test i).geometry.room sign j).fringe,
              (T.test i).InWindow Bctx.threshold z.re → H.Ready (T.test i).path z.re →
              ‖((wordSplits word).map fun uv => transitionWeightJet (E i) sign j a uv.1 z *
                ((E i).backgroundRaw l sign (PacketLabel.child j 0 a)).jet uv.2 z).sum‖ ≤
                D * Real.exp (-t.budget *
                  (((T.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨H, D, hD, hprov, _, bound⟩ :=
    frameBackgroundChildren_weighted_bound_with_terminal_tail R X hprep T E K hK hgrowth Bctx hside
  exact ⟨H, D, hD, hprov, bound⟩

end Hilbert16.FramePolynomial
