import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderControl
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderInduction
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalJetAgreement
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionEvaluations
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TransitionRemainders
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-!
# Actual polynomial transitions at the root source truncation

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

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

/-- The ordinary-terminal evaluation before forgetting the transition closure. -/
def framePolyClosureEvaluation (i : ι) :
    PacketEvaluation (polyOrdinaryTerminalCore A p)
      ((T.test i).weaken (PacketRequest.frameOverlay_refines_right
        ((polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R)).trans
          (hsrc.trans hXO)))) := by
  let Rc := polyTransitionClosure A p R
  let S := polyOrdinarySourceRequest A p Rc
  have hSX : S.Refines (X.frameOverlay O) := frameOverlay_refines_left hsrc hXO
  have hRX : (Rc.frameOverlay O).Refines (X.frameOverlay O) :=
    PacketRequest.frameOverlay_mono_left O ((polyOrdinarySourceRequest_refines A p Rc).trans hsrc)
  exact polyOrdinaryEvaluationOn A p Rc hRX Set.Subset.rfl (fun _ h => h)
    hSX.1 hSX.2.2.2.1 hSX.2.2.2.2.2.2.2.2.2.2.2.2.1
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)) (context i)
    (fun e => source e i) (fun e => bands e i)

local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T context source bands

/-- The extra parent label in the closure pays the representative
on the selected fringe. Source: 04-calculus.tex:95–109,245–313. -/
theorem framePolyOverlay_parent_domain (i : ι) (t : TransitionRequest m)
    (ht : t ∈ R.transitions) {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room t.sign t.band).fringe)
    (cover : ∀ e, ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).CoverAt
      (source e i).domain (source e i).backgroundRawDomain z) :
    z ∈ (Output i).domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ :=
  framePolyOverlay_main A p R X O hsrc hXO hRO (T.test i) (context i)
    (fun e => source e i) (fun e => bands e i) cover
    (Or.inl ⟨t.band,t.prefixValues,rfl,
      Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem ht)),
      BandRoom.fringe_subset_belowSide _ hz⟩)

/-- Each child keeps its occurrence on the parent fringe at this same
point. Source: 04-calculus.tex:95–109,141–158,288–313. -/
theorem framePolyOverlay_child_domain (i : ι) (t : TransitionRequest m)
    (ht : t ∈ R.transitions) (c : ℝ)
    (hc : c ∈ (sourcePrefixTruncation (framePolyCore A p).tree
      t.sign t.band t.prefixValues t.budget).terms)
    {z : ℂ} (hz : z ∈ ((T.test i).geometry.room t.sign t.band).fringe)
    (cover : ∀ e, ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).CoverAt
      (source e i).domain (source e i).backgroundRawDomain z) :
    z ∈ (Output i).domain t.sign (PacketLabel.child t.band t.prefixValues c) := by
  let v : PacketDomainUse m := ⟨t.sign,PacketLabel.child t.band t.prefixValues c,
    none,t.band,.fringe⟩
  have member : v ∈ polyTransitionUses A p R := List.mem_flatMap.mpr ⟨t,ht,
    List.mem_map.mpr ⟨c,Finset.mem_toList.mpr hc,rfl⟩⟩
  exact framePolyOverlay_main A p R X O hsrc hXO hRO (T.test i) (context i)
    (fun e => source e i) (fun e => bands e i) cover
    (Or.inr ⟨v,List.mem_append_right _ member,rfl,rfl,rfl,Or.inr (Or.inl ⟨rfl,rfl⟩),hz⟩)

/-- On their common domains, actual output raws and the actual input polynomial have the same jets. -/
theorem framePolyOverlay_raw_jet_of_mem (i : ι) (sign : Bool) (j : Fin m)
    (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈ X.labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ frameRawBandDomain A X O hXO T source i sign j)
    (hzout : z ∈ (Output i).domain sign ⟨j.castSucc, α⟩) :
    ((Output i).raw sign ⟨j.castSucc, α⟩).jet word z =
      (frameSubBandEvaluation A X O hXO T context source bands i sign j p α hα).jet word z := by
  let V := frameSubBandEvaluation A X O hXO T context source bands i sign j p α hα
  have hfun : (framePolyCore A p).raw sign ⟨j.castSucc, α⟩ =
      (polyRawFamily A p).raw sign ⟨j.castSucc, α⟩ :=
    polyOrdinaryTerminalRaw_nonterminal A p sign ⟨j.castSucc, α⟩ (Nat.ne_of_lt j.isLt)
  have hlift : ((Output i).raw sign ⟨j.castSucc, α⟩).lift = V.lift := by
    calc
      _ = (Output i).lift sign j := (Output i).raw_lift sign j α
      _ = (context i).lift sign j := rfl
      _ = V.lift := (frameSubBandEvaluation_lift A X O hXO T context source bands
        i sign j p α hα).symm
  exact liftedEvaluation_jet_agree_fun hfun ((Output i).raw sign ⟨j.castSucc, α⟩) V
    hlift rfl z hzout hz word

/-- The actual nonterminal transition is the root source remainder on the original inputs. -/
theorem framePolyNonterminalTransition_eq_source (i : ι)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hj : t.band.val + 1 < m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room t.sign t.band).fringe)
    (cover : ∀ e, ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).CoverAt
      (source e i).domain (source e i).backgroundRawDomain z) :
    transitionRemainderJet (Output i) t
      (sourcePrefixTruncation (framePolyCore A p).tree
        t.sign t.band t.prefixValues t.budget).terms word z =
      frameSourceNonterminalRemainderJet A p R X O hsrc hXO T context source bands i
        t ht hj p t.prefixValues t.budget
        (polyTransitionSources_self A p t.sign t.band t.prefixValues t.budget) word z := by
  unfold transitionRemainderJet frameSourceNonterminalRemainderJet frameSubNonterminalRemainderJet
  apply congrArg₂ (· - ·)
  · exact framePolyOverlay_raw_jet_of_mem A p R X O hsrc hXO hRO T context source bands i
      t.sign t.band t.prefixValues _ word z
      (frameRawBandDomain_mem A X O hXO T source i t.sign t.band
        (BandRoom.fringe_subset_belowSide _ hz) cover)
      (framePolyOverlay_parent_domain A p R X O hsrc hXO hRO T context source bands i t ht hz cover)
  · rw [← Finset.sum_attach (sourcePrefixTruncation (framePolyCore A p).tree
      t.sign t.band t.prefixValues t.budget).terms]
    apply Finset.sum_congr rfl
    intro c _
    apply list_sum_congr
    intro uv _
    apply congrArg₂ (· * ·) rfl
    let next : Fin m := ⟨t.band.val + 1, hj⟩
    let α : Space next.val := Fin.snoc t.prefixValues c.val
    let paid := frameSourceChildFringePrefixes A p R X hsrc t ht hj p t.prefixValues t.budget
      (polyTransitionSources_self A p t.sign t.band t.prefixValues t.budget) c.val c.property
    let child := frameSubFringeEvaluation A X O hXO T source context bands i t hj p α paid
    let raw := (Output i).raw t.sign ⟨next.castSucc, α⟩
    have sameFunction : (framePolyCore A p).raw t.sign ⟨next.castSucc, α⟩ =
        (polyRawFamily A p).raw t.sign ⟨next.castSucc, α⟩ :=
      polyOrdinaryTerminalRaw_nonterminal A p t.sign ⟨next.castSucc, α⟩ (Nat.ne_of_lt next.isLt)
    have sameLift : raw.lift = child.lift := by
      calc
        _ = (Output i).lift t.sign next := (Output i).raw_lift t.sign next α
        _ = (context i).lift t.sign next := rfl
        _ = _ := (frameSubFringeEvaluation_lift A X O hXO T source context bands
          i t hj p α paid).symm
    exact liftedEvaluation_jet_agree_fun sameFunction raw child sameLift rfl z
      (framePolyOverlay_child_domain A p R X O hsrc hXO hRO T context source bands
        i t ht c.val c.property hz cover)
      (frameRawFringeDomain_mem A X O hXO T source i t.sign t.band hz cover) uv.2

/-- The actual terminal transition is the root source remainder with its ordinary coefficient jets. -/
theorem framePolyTerminalTransition_eq_source (i : ι)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hlast : t.band.val + 1 = m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ ((T.test i).geometry.room t.sign t.band).fringe)
    (cover : ∀ e, ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)).CoverAt
      (source e i).domain (source e i).backgroundRawDomain z) :
    transitionRemainderJet (Output i) t
      (sourcePrefixTruncation (framePolyCore A p).tree
        t.sign t.band t.prefixValues t.budget).terms word z =
      frameSourceTerminalRemainderJet A p R X O hsrc hXO T context source bands i
        t ht hlast p t.prefixValues t.budget
        (polyTransitionSources_self A p t.sign t.band t.prefixValues t.budget) word z := by
  unfold transitionRemainderJet frameSourceTerminalRemainderJet frameSubTerminalRemainderJet
  apply congrArg₂ (· - ·)
  · exact framePolyOverlay_raw_jet_of_mem A p R X O hsrc hXO hRO T context source bands i
      t.sign t.band t.prefixValues _ word z
      (frameRawBandDomain_mem A X O hXO T source i t.sign t.band
        (BandRoom.fringe_subset_belowSide _ hz) cover)
      (framePolyOverlay_parent_domain A p R X O hsrc hXO hRO T context source bands i t ht hz cover)
  · apply Finset.sum_congr rfl
    intro c hc
    apply list_sum_congr
    intro uv _
    apply congrArg₂ (· * ·) rfl
    exact framePoly_leaf_jet_eq A p (Output i) t.sign
      (PacketLabel.child t.band t.prefixValues c) hlast uv.2
      (framePolyOverlay_child_domain A p R X O hsrc hXO hRO T context source bands i t ht c hc hz cover)

end Hilbert16.FramePolynomial
