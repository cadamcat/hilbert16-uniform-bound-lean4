import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FactorErrors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NonterminalFactorErrorBound
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NonterminalOmittedPairBound
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.OmittedPairs
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ProductRemainders
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderControl
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalFactorErrorBound
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalOmittedPairBound
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalThreshold
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Uniform product source remainders on the actual input family

Source: 04-calculus.tex:46–49,291–309.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.CleanRoom
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

/-- Exact cancellation and the two error bounds control every nonterminal source product. -/
theorem frameSourceNonterminalProduct_bound
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (Cinput : Fin s → ℝ)
    (hG : ∀ e, PacketLabelGrowth
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e)
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) (Cinput e))
    (hside : 4 * (frameSourceChildGrowth A p R (∑ e : Fin s, |Cinput e|) + 1) /
      polySourceMargin A p R ≤ (X.frameOverlay O).minimumSideWeight)
    (f g : PacketPolynomial s)
    (Cf : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Bctx.threshold f)
    (Cg : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Bctx.threshold g) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      (m = 1 → H.comparisons = []) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hj : t.band.val + 1 < m) (α : Space t.band.val) (M : ℝ)
        (hmul : (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawBandDomain A X O hXO T source i t.sign t.band →
        z ∈ frameRawFringeDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        ‖frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj (.mul f g) α M hmul word z‖ ≤
          D * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  by_cases oneBand : m = 1
  · refine ⟨⟨[]⟩, 0, le_rfl, fun _ h => by simp at h, fun _ => rfl, ?_⟩
    intro t ht next
    omega
  · obtain ⟨Hf, Df, hDf, hexpf, hfactor⟩ :=
      frameSourceNonterminalFactorError_bound A p R X O hsrc hXO T context source bands Bctx Cinput hG hside f g Cf Cg
    obtain ⟨Hp, Dp, hDp, hexpp, homitted⟩ :=
      frameSourceNonterminalOmittedPair_bound A p R X O hsrc hXO T context source bands Cinput hG Bctx hside f g
    refine ⟨⟨Hf.comparisons ++ Hp.comparisons⟩, Df + Dp, add_nonneg hDf hDp, ?_, fun h => (oneBand h).elim, ?_⟩
    · intro e he
      change e ∈ Hf.comparisons ++ Hp.comparisons at he
      rcases List.mem_append.mp he with hef | hep
      · exact hexpf e hef
      · exact hexpp e hep
    · intro t ht hj α M hmul i word hword z hz parentD nextD hB hH
      have hHf : Hf.Ready (T.test i).path z.re := by
        intro e he
        exact hH e (List.mem_append.mpr (Or.inl he))
      have hHp : Hp.Ready (T.test i).path z.re := by
        intro e he
        exact hH e (List.mem_append.mpr (Or.inr he))
      have hparent : z ∈ ((T.test i).geometry.room t.sign t.band).domain := hz.1
      have hid := frameSourceNonterminalProduct_remainder A p R X O hsrc hXO T context source bands i
        t ht hj f g α M hmul word z hparent parentD nextD
      have hf := hfactor t ht hj α M hmul i word hword z hz parentD nextD hB hHf
      have hp := homitted t ht hj α M hmul i word hword z hz nextD hB hHp
      calc
        ‖frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hj
            (.mul f g) α M hmul word z‖ =
          ‖frameSourceNonterminalFactorErrorJet A p R X O hsrc hXO T context source bands i t ht hj f g α M
              hmul word z +
            frameSourceNonterminalOmittedPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M
              hmul word z‖ := congrArg norm hid
        _ ≤ ‖frameSourceNonterminalFactorErrorJet A p R X O hsrc hXO T context source bands i t ht hj f g α M
              hmul word z‖ +
            ‖frameSourceNonterminalOmittedPairJet A p R X O hsrc hXO T context source bands i t ht hj f g α M
              hmul word z‖ := norm_add_le _ _
        _ ≤ Df * Real.exp (-M *
              (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) +
            Dp * Real.exp (-M *
              (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
          add_le_add hf hp
        _ = (Df + Dp) * Real.exp (-M *
              (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
          ring



/-- Exact cancellation and the two error bounds control every terminal source product. -/
theorem frameSourceTerminalProduct_bound
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (f g : PacketPolynomial s)
    (Cf : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Bctx.threshold f)
    (Cg : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Bctx.threshold g) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      (∀ base : RateThreshold m,
        PaidByNumericalTail T base Cf.threshold → PaidByNumericalTail T base Cg.threshold →
        (∀ i u, base.Ready (T.test i).path u → Bctx.threshold.Ready (T.test i).path u) →
        PaidByNumericalTail T base H) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m) (α : Space t.band.val) (M : ℝ)
        (hmul : (.mul f g, α, M) ∈ polyTransitionSources A t.sign p t.band
          t.prefixValues t.budget) (i : ι)
        (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        z ∈ frameRawBandDomain A X O hXO T source i t.sign t.band →
        (T.test i).InWindow Bctx.threshold z.re →
        H.Ready (T.test i).path z.re →
        ‖frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast (.mul f g) α M hmul word z‖ ≤
          D * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨Hf, Df, hDf, hexpf, payFactor, hboundf⟩ :=
    frameSourceTerminalFactorError_bound A p R X O hsrc hXO T context source bands Bctx f g Cf Cg
  obtain ⟨Ho, Do, hDo, hexpo, numericalOmitted, hboundo⟩ :=
    frameSourceTerminalOmittedPair_bound A p R X O hsrc hXO T context Bctx f g
  let H : RateThreshold m := ⟨Hf.comparisons ++ Ho.comparisons⟩
  refine ⟨H, Df + Do, add_nonneg hDf hDo, ?_,
    fun base payF payG payCtx =>
      (payFactor base payF payG payCtx).append (PaidByNumericalTail.of_commonFar numericalOmitted), ?_⟩
  · intro e he
    rcases List.mem_append.mp he with hef | heo
    · exact hexpf e hef
    · exact hexpo e heo
  · intro t ht hlast α M hmul i word hword z hz parentD hB hH
    have hHf : Hf.Ready (T.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append.mpr (Or.inl he))
    have hHo : Ho.Ready (T.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append.mpr (Or.inr he))
    have hfactor := hboundf t ht hlast α M hmul i word hword z hz parentD hB hHf
    have homitted := hboundo t ht hlast α M hmul i word hword z hz hB.2 hHo
    have hrem := frameSourceTerminalProduct_remainder A p R X O hsrc hXO T context source bands i
      t ht hlast f g α M hmul word z hz.1 parentD
    calc
      ‖frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i t ht hlast
          (.mul f g) α M hmul word z‖ =
        ‖frameSourceTerminalFactorErrorJet A p R X O hsrc hXO T context source bands i t ht hlast
            f g α M hmul word z +
          frameSourceTerminalOmittedPairJet A p R X O hXO T context i t ht hlast
            f g α M hmul word z‖ := congrArg norm hrem
      _ ≤ ‖frameSourceTerminalFactorErrorJet A p R X O hsrc hXO T context source bands i t ht hlast
            f g α M hmul word z‖ +
          ‖frameSourceTerminalOmittedPairJet A p R X O hXO T context i t ht hlast
            f g α M hmul word z‖ := norm_add_le _ _
      _ ≤ Df * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) +
          Do * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
        add_le_add hfactor homitted
      _ = (Df + Do) * Real.exp (-M *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
        ring



end Hilbert16.FramePolynomial
