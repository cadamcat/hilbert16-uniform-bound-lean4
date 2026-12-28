import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.InputRemainders
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderControl
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalInputRemainders
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalThreshold
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionEvaluations
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionRemainders
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Input remainder controls on the actual recursive source list

Source: 04-calculus.tex:245–313.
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

/-- The input estimates supply a source remainder control with the original family fixed. -/
theorem frameSourceRemainderControl_input
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (Bin : ∀ e, DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e))
    (Cinput : Fin s → ℝ)
    (hG : ∀ e, PacketLabelGrowth
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e)
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) (Cinput e))
    (hside : 4 * (frameSourceChildGrowth A p R (∑ e : Fin s, |Cinput e|) + 1) /
      polySourceMargin A p R ≤ (X.frameOverlay O).minimumSideWeight)
    (base Hbase : RateThreshold m)
    (payCtx : ∀ i u, base.Ready (T.test i).path u → Bctx.threshold.Ready (T.test i).path u)
    (payInput : ∀ i u e, base.Ready (T.test i).path u → (Bin e).threshold.Ready (T.test i).path u)
    (e : Fin s) :
    ∃ W : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Hbase (.input e),
      m = 1 → PaidByNumericalTail T base W.threshold := by
  obtain ⟨Hn, Dn, hDn, hprovn, onlyTerminal, hn⟩ :=
    frameInputNonterminalSource_remainder_bound A p R X O hsrc hXO T context source bands
      Bctx Bin Cinput hG hside
  obtain ⟨Ht, Dt, hDt, hprovt, payTerm, ht⟩ :=
    frameInputTerminalSource_remainder_bound A p R X O hsrc hXO T context source bands Bctx Bin base payInput
  let H : RateThreshold m := ⟨(Bctx.threshold.comparisons ++ Hn.comparisons) ++ Ht.comparisons⟩
  have hprov : ∀ x ∈ H.comparisons,
      ∃ u ∈ T.threshold.comparisons, x.1 = u.1 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact Bctx.threshold_expressions x hx
      · exact hprovn x hx
    · exact hprovt x hx
  have r_ctx (i : ι) (u : ℝ) (hr : H.Ready (T.test i).path u) :
      Bctx.threshold.Ready (T.test i).path u :=
    fun x hx => hr x (List.mem_append_left _ (List.mem_append_left _ hx))
  have r_n (i : ι) (u : ℝ) (hr : H.Ready (T.test i).path u) :
      Hn.Ready (T.test i).path u :=
    fun x hx => hr x (List.mem_append_left _ (List.mem_append_right _ hx))
  have r_t (i : ι) (u : ℝ) (hr : H.Ready (T.test i).path u) :
      Ht.Ready (T.test i).path u :=
    fun x hx => hr x (List.mem_append_right _ hx)
  refine ⟨{
    threshold := H
    constant := Dn + Dt
    constant_nonnegative := add_nonneg hDn hDt
    expressions := hprov
    nonterminal := ?_
    terminal := ?_ }, ?_⟩
  · intro t ht0 hj α M hq i word hw z hz _parent hzNext hbase hr
    have hinput := hn t ht0 hj e α M hq i word hw z hz hzNext ⟨hbase.1,r_ctx i z.re hr⟩ (r_n i z.re hr)
    let tin : TransitionRequest m := ⟨t.sign, t.band, α, M⟩
    have htransport := frameSubNonterminalRemainderJet_input A X O hXO T context source bands
      i tin hj e
      (frameSourceParentPrefixes A p R X hsrc t ht0 (.input e) α M hq)
      (frameSourceChildFringePrefixes A p R X hsrc t ht0 hj (.input e) α M hq)
      word hz.1
    calc
      _ = ‖transitionRemainderJet (source e i) tin
          (sourcePrefixTruncation (A.core e).tree tin.sign tin.band
            tin.prefixValues tin.budget).terms word z‖ := congrArg norm htransport
      _ ≤ _ := hinput.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hDt) (Real.exp_nonneg _))
  · intro t ht0 hlast α M hq i word hw z hz _parent hbase hr
    have hinput := ht t ht0 hlast e α M hq i word hw z hz ⟨hbase.1,r_ctx i z.re hr⟩ (r_t i z.re hr)
    exact hinput.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hDn) (Real.exp_nonneg _))

  · intro oneBand
    have h₀ : PaidByNumericalTail T base Bctx.threshold := PaidByNumericalTail.of_ready_imp payCtx
    have hn' : PaidByNumericalTail T base Hn := by
      apply PaidByNumericalTail.of_commonFar
      intro d hd
      rw [onlyTerminal oneBand] at hd
      simp at hd
    exact (h₀.append hn').append payTerm

end Hilbert16.FramePolynomial
