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
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderControl
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderInduction
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalThreshold
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionAgreement
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Uniform source-truncated transitions on the actual frame polynomial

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
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T context source bands

/-- Control of the actual root source controls the original polynomial transition. -/
theorem framePolyTransition_bound (Hbase : RateThreshold m)
    (Cp : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Hbase p)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (i : ι)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    (z : ℂ) (hz : z ∈ ((T.test i).geometry.room t.sign t.band).fringe)
    (cover : ∀ e, ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).CoverAt
      (source e i).domain (source e i).backgroundRawDomain z)
    (hbase : (T.test i).InWindow Hbase z.re)
    (hready : Cp.threshold.Ready (T.test i).path z.re) :
    ‖transitionRemainderJet (Output i) t
      (sourcePrefixTruncation (framePolyCore A p).tree
        t.sign t.band t.prefixValues t.budget).terms word z‖ ≤
      Cp.constant * Real.exp (-t.budget *
        (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  have parent := frameRawBandDomain_mem A X O hXO T source i t.sign t.band
    (BandRoom.fringe_subset_belowSide _ hz) cover
  have root := polyTransitionSources_self A p t.sign t.band t.prefixValues t.budget
  by_cases hj : t.band.val + 1 < m
  · have nextD := frameRawFringeDomain_mem A X O hXO T source i t.sign t.band hz cover
    rw [framePolyNonterminalTransition_eq_source A p R X O hsrc hXO hRO T context source bands
      i t ht hj word z hz cover]
    exact Cp.nonterminal t ht hj _ _ root i word hw z hz parent nextD hbase hready
  · have last : t.band.val + 1 = m := by omega
    rw [framePolyTerminalTransition_eq_source A p R X O hsrc hXO hRO T context source bands
      i t ht last word z hz cover]
    exact Cp.terminal t ht last _ _ root i word hw z hz parent hbase hready

/-- The actual polynomial has simultaneous differentiated transitions at its canonical
source truncations. Choose the joint comparison list of all inputs
before the member and use the owning fringe for every term.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158,245–313. -/
theorem framePolyUniformTransitions_exists
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (Bin : ∀ e, DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e))
    (Cinput : Fin s → ℝ)
    (hG : ∀ e, PacketLabelGrowth
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e)
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) (Cinput e))
    (hside : 4 * (frameSourceChildGrowth A p R (∑ e : Fin s, |Cinput e|) + 1) /
      polySourceMargin A p R ≤ (X.frameOverlay O).minimumSideWeight) :
    ∀ baseline : RateThreshold m,
      (∀ i u, baseline.Ready (T.test i).path u → Bctx.threshold.Ready (T.test i).path u) →
      (∀ i u e, baseline.Ready (T.test i).path u → (Bin e).threshold.Ready (T.test i).path u) →
    ∃ (H : RateThreshold m) (K : ℝ), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ T.threshold.comparisons, e.1 = u.1) ∧
      (∀ i x, H.Ready (T.test i).path x → Bctx.threshold.Ready (T.test i).path x) ∧
      (m = 1 → PaidByNumericalTail T baseline H) ∧
      ∃ U : ∀ (t : TransitionRequest m) (_ht : t ∈ R.transitions),
        UniformTransition (T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
          Output t H K,
        ∀ t ht, (U t ht).truncation =
          sourcePrefixTruncation (framePolyCore A p).tree
            t.sign t.band t.prefixValues t.budget := by
  intro baseline payCtx payInput
  obtain ⟨Cp, paid⟩ := frameSourceRemainderControl_exists A p R X O hsrc hXO T context source bands
    Bctx Bin Cinput hG hside baseline payCtx payInput p
  let extra := (List.finRange s).flatMap fun e => (Bin e).threshold.comparisons
  let H : RateThreshold m := ⟨Bctx.threshold.comparisons ++ (Cp.threshold.comparisons ++ extra)⟩
  have base (i : ι) (x : ℝ) (hr : H.Ready (T.test i).path x) :
      Bctx.threshold.Ready (T.test i).path x :=
    fun e he => hr e (List.mem_append_left _ he)
  have orig (i : ι) := (T.test i).ownerRegion_weaken_subset
    (PacketRequest.frameOverlay_refines_right hRO)
  have covers (i : ι) (z : ℂ) (time : (T.test i).InWindow H z.re) (e : Fin s) :=
    (Bin e).coverage i z ⟨time.1,fun v hv => time.2 v
      (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨e,List.mem_finRange e,hv⟩)))⟩
  refine ⟨H, Cp.constant, Cp.constant_nonnegative, ?_, base, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with here | later
    · exact Bctx.threshold_expressions e here
    rcases List.mem_append.mp later with here | member
    · exact Cp.expressions e here
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp member
    exact (Bin a).threshold_expressions e ha
  · intro oneBand
    have ctx := PaidByNumericalTail.of_ready_imp (A := T) payCtx
    have inputs : PaidByNumericalTail T baseline ⟨extra⟩ := by
      apply PaidByNumericalTail.of_ready_imp
      intro i u before d hd
      obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hd
      exact payInput i u e before d he
    exact ctx.append ((paid oneBand).append inputs)
  · let U (t : TransitionRequest m) (ht : t ∈ R.transitions) :
        UniformTransition (T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
          Output t H Cp.constant :=
      { truncation := sourcePrefixTruncation (framePolyCore A p).tree
          t.sign t.band t.prefixValues t.budget
        truncation_terms := fun a ha =>
          ((sourcePrefixTruncation (framePolyCore A p).tree
            t.sign t.band t.prefixValues t.budget).exact_terms a).mp ha |>.2
        evaluation := fun i => transitionFormulaEvaluationOn (Output i) t
          (sourcePrefixTruncation (framePolyCore A p).tree t.sign t.band t.prefixValues t.budget).terms
          (fun _ hz => hz.1)
          (fun z hz => framePolyOverlay_parent_domain A p R X O hsrc hXO hRO T context source bands
            i t ht (orig i t.sign t.band .fringe hz.1) (covers i z hz.2))
          (fun c hc z hz => framePolyOverlay_child_domain A p R X O hsrc hXO hRO T context source bands
            i t ht c hc (orig i t.sign t.band .fringe hz.1) (covers i z hz.2))
        estimate := fun i word hw z hz =>
          framePolyTransition_bound A p R X O hsrc hXO hRO T context source bands
            Bctx.threshold Cp t ht i word hw z (orig i t.sign t.band .fringe hz.1) (covers i z hz.2)
            ⟨hz.2.1,base i _ hz.2.2⟩
            (fun v hv => hz.2.2 v (List.mem_append_right _ (List.mem_append_left _ hv))) }
    exact ⟨U, fun _ _ => rfl⟩

end Hilbert16.FramePolynomial
