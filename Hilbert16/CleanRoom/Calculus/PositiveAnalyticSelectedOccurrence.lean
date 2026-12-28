import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleReply
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # The selected analytic occurrence of a finite list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ e, ZeroCoefficientData (A.core e)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation A B) (rm : Room A H.domain)
  (free : rm.free = C.freeDomain)

local notation "operand" => (fun o : Option (Fin s) => Option.elim o c₀ input)
local notation "index" => (fun i : Fin (s + 1) => operand (Fin.cases none some i))
local notation "analyticOutput" => analyticAtom H rm free

/-- At the actual working request, the old list supplies the joint operand
estimates for one selected analytic occurrence. The occurrence retains the
chosen canonical and background cuts and the same safe windows.
Source: `03-separation.tex:91–112,142–205`;
`04-calculus.tex:46–77,95–158,223–241,407–429`. -/
theorem analyticOccurrence_reply (P : ListAnswers V Y G) (a : P.Answer)
    (on : P.On a (range index)) {ι : Type}
    (fam : ControlledPacketTests F b (P.working a).controls ι)
    (angular : fam.InAngularRooms) (carried : V.carrier.Carries fam) (rates : CommonFar fam fam.threshold)
    (S : PacketRequest m n k b)
    (paid : ∀ o, (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S).Refines ((P.working a).member (operand o)))
    (frameOn : P.On a {c₀})
    (frameTransition : ∀ t ∈ S.transitions, t ∈ ((P.working a).member c₀).transitions)
    (E : ∀ i, PacketFlagEvaluation (analyticOutput).core ((fam.withItems S).test i))
    (src : ∀ o i, PacketFlagEvaluation (Y (operand o)).core ((fam.withItems S).test i))
    (seedLifts : ∀ o i, (src o i).lift = (E i).lift)
    (reply : AnalyticReplyAt c₀ input (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H)) Y G analyticOutput
      (analyticListGrowth H operand G) (W := (P.working a).select index) fam S E src)
    (cuts : WorkingCuts (analyticOutput).core ((P.working a).controls.withItems S))
    (canonical : ∀ t ht, cuts.truncation t ht = sourcePrefixTruncation (analyticOutput).core.tree t.sign t.band t.prefixValues t.budget)
    (background : ∀ l sign j t ht matchAt, cuts.backgroundTruncation l sign j t ht matchAt =
      moveCut (sameAtlas (Y c₀) analyticOutput) ((P.cuts a c₀ frameOn).backgroundTruncation l sign j t
        (frameTransition t ht) matchAt)) (δ : ℝ) (positive : 0 < δ) :
    ListReply (⟨(P.working a).controls, fun _ : Fin 1 => S⟩ : ListRequest m n k 1 b) fam
      (fun _ => analyticOutput) (fun _ => cuts) (fun _ => E) (fun _ => analyticListGrowth H operand G)
      (fun _ => (P.good a).sets δ) := by
  let place : Option (Fin s) → Fin (s + 1) := fun o => o.elim 0 Fin.succ
  have located (o : Option (Fin s)) : index (place o) = operand o := by
    cases o <;> rfl
  let flag (e : Fin (s + 1)) (i : ι) :
      PacketFlagEvaluation (Y (index e)).core ((fam.withItems ((P.working a).items (index e))).test i) :=
    flagWithItems (S := S) (src (Fin.cases none some e) i)
  have aligned (e : Fin (s + 1)) (i : ι) : (flag e i).lift = (E i).lift := by
    change (src (Fin.cases none some e) i).lift = (E i).lift
    exact seedLifts (Fin.cases none some e) i
  obtain ⟨est, lift, cutoff, cutsOld, backOld, growthOld, far, farRates, farReady, columns⟩ :=
    P.reply a index on ι fam angular carried flag (fun e e' i => (aligned e i).trans (aligned e' i).symm)
      δ positive
  have single (e : Fin (s + 1)) : P.On a {index e} :=
    P.on_subset a _ _ (singleton_subset_iff.mpr (mem_range_self e)) on
  have agree (o : Option (Fin s)) (i : ι) :
      CutoffSeedAgreement (evaluationCastCore (congrArg (fun x => (Y x).core) (located o))
        (est.evaluation (place o) i)) (src o i) := by
    cases o with
    | none => exact cutoff 0 i
    | some e => exact cutoff e.succ i
  have liftAll (e : Fin (s + 1)) (i : ι) : (est.evaluation e i).lift = (E i).lift :=
    (lift e i).trans (aligned e i)
  obtain ⟨cut, M, _, _, names, liftNew, cutoffNew, cutsNew, backNew⟩ := reply (fun e => Y (index e)) est place
    (fun o => congrArg Y (located o)) rates (fun e e' i => (liftAll e i).trans (liftAll e' i).symm)
    (liftAll 0) (fun e => G (index e)) growthOld (fun o => congrArg G (located o))
    (fun o => by
      change (memberRequest A (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H) S).Refines ((P.working a).member (index (place o)))
      rw [located o]
      exact paid o) agree
    (fun o t ht => by rw [cutsOld]; exact P.cuts_canonical a _ (single (place o)) t _)
    (fun e => (P.fits a (index e) (single e)).1.1)
  let top : RateThreshold m := ⟨est.threshold.comparisons ++ cut.comparisons⟩
  have topBase : ∀ i u, top.Ready (fam.test i).path u → est.threshold.Ready (fam.test i).path u :=
    fun _ _ h t ht => h t (List.mem_append_left _ ht)
  have topCut : ∀ i u, top.Ready (fam.test i).path u → cut.Ready (fam.test i).path u :=
    fun _ _ h t ht => h t (List.mem_append_right _ ht)
  have topNames : ∀ d ∈ top.comparisons, ∃ t ∈ fam.threshold.comparisons, d.1 = t.1 := by
    intro d hd
    exact (List.mem_append.mp hd).elim (est.threshold_expressions d) (names d)
  have topRates : CommonFar fam top := by
    intro d hd
    obtain ⟨t, ht, same⟩ := topNames d hd
    exact same ▸ rates t ht
  let raised := M.raise topCut
  let J := listEstimates (B := est) topRates topNames topBase (fun _ : Fin 1 => raised) rates
  refine ⟨J, fun _ => liftNew, fun _ => cutoffNew,
    fun _ t ht => (cutsNew t ht).trans (canonical t ht).symm,
    ?_, fun _ => M.growth, ⟨far.comparisons ++ top.comparisons⟩, farRates.append topRates,
    fun i z target d hd => target.2.2 d (List.mem_append_right _ hd), ?_⟩
  · intro _ l sign j t ht matchAt
    have inFrame := frameTransition t ht
    calc
      _ = moveCut (sameAtlas (Y c₀) analyticOutput)
          ((est.bounds (place none)).background_transition l sign j t inFrame matchAt).truncation :=
        backNew l sign j t ht inFrame matchAt
      _ = moveCut (sameAtlas (Y c₀) analyticOutput)
          ((P.cuts a c₀ frameOn).backgroundTruncation l sign j t inFrame matchAt) :=
        congrArg (moveCut (sameAtlas (Y c₀) analyticOutput)) (backOld (place none) l sign j t inFrame matchAt)
      _ = _ := (background l sign j t ht matchAt).symm
  · intro _ i u after target good
    have before : ForwardTarget fam far i u :=
      ⟨target.1, target.2.1, fun d hd => target.2.2 d (List.mem_append_left _ hd)⟩
    exact raised.column i u fun x => columns x i u after before good

#print axioms analyticOccurrence_reply

end Hilbert16.CleanRoom.PositiveAnalytic
