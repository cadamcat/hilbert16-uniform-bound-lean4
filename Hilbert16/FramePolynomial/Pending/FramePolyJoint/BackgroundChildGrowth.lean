import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundTerminalChildren
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-!
# Background child growth on the parent fringe

Source: 03-separation.tex:142–155; 04-calculus.tex:288–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A child added to a positive truncation has the fixed positive budget and zero margins. -/
theorem frameBackgroundMargin_added (R : PacketRequest m n k b)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ R.transitions)
    (P : PrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget)
    (hP : 0 < P.cutoff) (a : ℝ)
    (ha : a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms \
      P.terms) :
    0 < a ∧ t.budget < a ∧ frameBackgroundMargin C R ≤ a - t.budget ∧
      frameBackgroundMargin C R ≤ a := by
  have hmem := Finset.mem_sdiff.mp ha
  have hchild := ((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0
    t.budget).exact_terms a).mp hmem.1 |>.1
  have hcut : P.cutoff ≤ a := le_of_not_gt fun hlt =>
    hmem.2 ((P.exact_terms a).mpr ⟨hchild, hlt⟩)
  have hpos := hP.trans_le hcut
  have habove := P.deeper.trans_le hcut
  have hmargin := (frameBackgroundMargin_spec C R).2.2 l sign j t ht a hmem.1
  exact ⟨hpos, habove, hmargin.1 habove, hmargin.2 hpos⟩

variable (R X : PacketRequest m n k b)
  {ι : Type} (T : ControlledPacketTests F b X ι)
  (E : ∀ i, PacketEvaluation C (T.test i))
  (K : ℝ) (hK : 0 ≤ K)
  (hgrowth : PacketLabelGrowth T E (frameBackgroundSourceRequest C R) K)

include hK hgrowth in
/-- Nonterminal background children have half the fixed margin on their admitted parent fringe.
Source: 04-calculus.tex:46–77,95–158,288–313. -/
theorem frameBackgroundChildren_fringe_growth
    (Bctx : UniformPacketBounds T E)
    (hside : 4 * (K + 1) / frameBackgroundMargin C R ≤ X.minimumSideWeight) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m),
        t ∈ R.transitions → t.Matches sign j 0 → ∀ (hj : j.val + 1 < m) a,
          a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms →
          ∀ i (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
            ∀ z ∈ ((T.test i).geometry.room sign j).fringe,
              (T.test i).InWindow Bctx.threshold z.re → H.Ready (T.test i).path z.re →
              logPlusNorm (((E i).backgroundRaw l sign (PacketLabel.child j 0 a)).jet word z) ≤
                (frameBackgroundMargin C R / 2) *
                  (((T.test i).geometry.determination sign j).scale j z).re + K := by
  obtain ⟨Hown, hownExpr, hown⟩ := hgrowth
  have hδ := (frameBackgroundMargin_spec C R).1
  have heta : 0 < frameBackgroundMargin C R / 2 := div_pos hδ (by norm_num)
  have hDemand : 2 * (K + 1) / (frameBackgroundMargin C R / 2) ≤ X.minimumSideWeight := by
    calc
      _ = 4 * (K + 1) / frameBackgroundMargin C R := by
        field_simp [ne_of_gt hδ]
        <;> ring
      _ ≤ _ := hside
  obtain ⟨Hphase, hphaseExpr, hphase⟩ :=
    next_phase_growth_at_margin Bctx K hK _ heta hDemand
  let H : RateThreshold m := ⟨Hown.comparisons ++ Hphase.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hownExpr e he
    · exact hphaseExpr e he
  · intro l sign j t ht matchAt hj a ha i word hw z hz hb hr
    have hownReady : Hown.Ready (T.test i).path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hphaseReady : Hphase.Ready (T.test i).path z.re :=
      fun e he => hr e (List.mem_append_right _ he)
    have hbelow := (fringe_subset_next_belowSide (T.test i).geometry hj hz).1
    have hg := hown.background_raw_growth i sign ⟨j.val + 1, hj⟩
      (Fin.snoc (0 : Space j.val) a) l
      (frameBackgroundSourceRequest_child_requested C R l sign j t ht matchAt a ha hj)
      word hw z hbelow ⟨hb.1,hownReady⟩
      ⟨_,frameBackgroundSourceRequest_child_use C R l sign j t ht matchAt a ha,
        rfl,rfl,rfl,Or.inr (Or.inl ⟨rfl,rfl⟩),hz⟩
    exact hphase i sign j hj z hz hb.2 hphaseReady _ hg

include hK hgrowth in
/-- Terminal and nonterminal children share one finite prefactor and half-margin growth
on the admitted fringe. Source: 04-calculus.tex:46–77,95–158,288–313. -/
theorem frameBackgroundChildren_fringe_norm_with_terminal_tail
    (hprep : (frameBackgroundSourceRequest C R).Refines X)
    (Bctx : UniformPacketBounds T E)
    (hside : 4 * (K + 1) / frameBackgroundMargin C R ≤ X.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      (m = 1 → H.comparisons = []) ∧
      ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m),
        t ∈ R.transitions → t.Matches sign j 0 → ∀ a ∈
          (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms,
          ∀ i (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
            ∀ z ∈ ((T.test i).geometry.room sign j).fringe,
              (T.test i).InWindow Bctx.threshold z.re → H.Ready (T.test i).path z.re →
              ‖((E i).backgroundRaw l sign (PacketLabel.child j 0 a)).jet word z‖ ≤
                D * Real.exp ((frameBackgroundMargin C R / 2) *
                  (((T.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨Dterm, hDterm, hterm⟩ := frameBackgroundTerminalChildren_bounded R X hprep T E
  obtain ⟨H, hprov, terminal, hchild⟩ : ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      (m = 1 → H.comparisons = []) ∧
      ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m),
        t ∈ R.transitions → t.Matches sign j 0 → ∀ (hj : j.val + 1 < m) a,
          a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms →
          ∀ i (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
            ∀ z ∈ ((T.test i).geometry.room sign j).fringe,
              (T.test i).InWindow Bctx.threshold z.re → H.Ready (T.test i).path z.re →
              logPlusNorm (((E i).backgroundRaw l sign (PacketLabel.child j 0 a)).jet word z) ≤
                (frameBackgroundMargin C R / 2) *
                  (((T.test i).geometry.determination sign j).scale j z).re + K := by
    by_cases oneBand : m = 1
    · refine ⟨⟨[]⟩, fun _ h => by simp at h, fun _ => rfl, ?_⟩
      intro l sign j t ht matchAt next
      omega
    · obtain ⟨H, hprov, hchild⟩ := frameBackgroundChildren_fringe_growth R X T E K hK hgrowth Bctx hside
      exact ⟨H, hprov, fun h => (oneBand h).elim, hchild⟩
  let D := Real.exp K + Dterm
  have hD : 1 ≤ D := hDterm.trans (le_add_of_nonneg_left (Real.exp_nonneg _))
  refine ⟨H, D, hD, hprov, terminal, ?_⟩
  intro l sign j t ht matchAt a ha i word hw z hz hb hr
  let S := (((T.test i).geometry.determination sign j).scale j z).re
  have hS : 0 ≤ S := packetTestScale_nonneg (T.test i) sign j z hz.1
  have hδ : 0 ≤ frameBackgroundMargin C R / 2 :=
    (div_pos (frameBackgroundMargin_spec C R).1 (by norm_num)).le
  have hone : 1 ≤ Real.exp (frameBackgroundMargin C R / 2 * S) :=
    Real.one_le_exp (mul_nonneg hδ hS)
  by_cases hj : j.val + 1 < m
  · have hlog := hchild l sign j t ht matchAt hj a ha i word hw z hz hb hr
    calc
      _ ≤ Real.exp (frameBackgroundMargin C R / 2 * S + K) := norm_le_exp_of_logPlusNorm hlog
      _ = Real.exp K * Real.exp (frameBackgroundMargin C R / 2 * S) := by
        rw [Real.exp_add, mul_comm]
      _ ≤ D * Real.exp (frameBackgroundMargin C R / 2 * S) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hDterm))
          (Real.exp_nonneg _)
  · have hlast : j.val + 1 = m := by have := j.isLt; omega
    calc
      _ ≤ Dterm := hterm l sign j t ht hlast a ha i word hw z hz
        (frameBackgroundSourceRequest_child_domain C R hprep (E i) l sign j t ht matchAt a ha hz
          (Bctx.coverage i z hb))
      _ ≤ D := le_add_of_nonneg_left (Real.exp_nonneg _)
      _ ≤ D * Real.exp (frameBackgroundMargin C R / 2 * S) :=
        le_mul_of_one_le_right (zero_le_one.trans hD) hone

include hK hgrowth in
/-- The terminal and nonterminal children share a bound at the prepared fringe. -/
theorem frameBackgroundChildren_fringe_norm
    (hprep : (frameBackgroundSourceRequest C R).Refines X)
    (Bctx : UniformPacketBounds T E)
    (hside : 4 * (K + 1) / frameBackgroundMargin C R ≤ X.minimumSideWeight) :
    ∃ (H : RateThreshold m) (D : ℝ), 1 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m),
        t ∈ R.transitions → t.Matches sign j 0 → ∀ a ∈
          (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms,
          ∀ i (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
            ∀ z ∈ ((T.test i).geometry.room sign j).fringe,
              (T.test i).InWindow Bctx.threshold z.re → H.Ready (T.test i).path z.re →
              ‖((E i).backgroundRaw l sign (PacketLabel.child j 0 a)).jet word z‖ ≤
                D * Real.exp ((frameBackgroundMargin C R / 2) *
                  (((T.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨H, D, hD, hprov, _, bound⟩ :=
    frameBackgroundChildren_fringe_norm_with_terminal_tail R X T E K hK hgrowth hprep Bctx hside
  exact ⟨H, D, hD, hprov, bound⟩

end Hilbert16.FramePolynomial
