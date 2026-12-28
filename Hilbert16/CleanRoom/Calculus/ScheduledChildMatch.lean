import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.ScheduledChildReference
import Hilbert16.CleanRoom.Calculus.ScheduledChildTransfer
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
/-! # The same child at the marked trial and at the target

The frame fixes the independent input and the free path marking.
The actual rate and reference logarithm at the target are unchanged,
so that the decay estimate also uses the original join cost.
Source: `03-separation.tex:115–147,1335–1354`, `04-calculus.tex:95–109,494–537,839–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData PositiveAnalytic

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {R W Q P : PacketRequest m n k b}
  {ι κ : Type} {A : ControlledPacketTests F b W ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
  {d : DeletedChild C} {rate lead time : ℝ} {w : List (ComplexDerivativeSlot (n + k))}

theorem childThreshold (O : FlagPacketResponse A seed) (rates : CommonFar A A.threshold) :
    CommonFar A O.bounds.threshold := by
  intro e he
  obtain ⟨t, ht, eq⟩ := O.bounds.threshold_expressions e he
  obtain ⟨s, hs, same⟩ := O.family_threshold_expressions t ht
  rw [eq, same]
  exact rates s hs

set_option maxHeartbeats 2300000 in
theorem DeletedChild.JetAt.ofServing
    (gaps : GapTransitionsAtBands R) (pay : (gapInventory C R).Refines W)
    (rates : CommonFar A A.threshold) (tests : O.family.test = A.test)
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    (marks : ∀ i, (seed i).lift = mark (A.test i).path.freeLog)
    {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ} {ref : ControlledPacketTests F b P κ}
    {X : WindowFrameTrials K near order ref}
    (serve : WindowFrameServing K mark power Q X) (index : κ → ι)
    {flags : ∀ a, PacketFlagEvaluation C (serve.actual.test a)} (U : FlagPacketResponse serve.actual flags)
    (same : U.family.test = serve.actual.test)
    (there : ∀ a, (flags a).lift = mark (A.test (index a)).path.freeLog)
    {S : PacketRequest m n k b} (sgaps : GapTransitionsAtBands S) (spay : (gapInventory C S).Refines Q)
    (jet : d.JetAt U w rate lead)
    {G : RateThreshold m} (common : CommonFar A G)
    (cover : ∀ i, ∀ z ∈ (A.test i).admittedRegion G d.sign d.band .fringe,
      ∃ a : κ, index a = i ∧ X.point a = z ∧ X.sign a = d.sign ∧ X.band a = d.band)
    (input : ∀ a, X.input a = (A.test (index a)).input (X.point a))
    (lower : ∀ a, X.point a ∈ ((A.test (index a)).geometry.room (X.sign a) (X.band a)).fringe →
      ((ref.test a).geometry.room (X.sign a) (X.band a)).good (X.point a).re -
        ((ref.test a).geometry.room (X.sign a) (X.band a)).collarWidth (X.point a).re <
      signedHeight (X.sign a) (X.point a))
    (late : ∀ a, (serve.actual.test a).geometry.commonStart + lead < (X.point a).re)
    (path : ∀ a, (ref.test a).path = (A.test (index a)).path) :
    d.JetAt O w rate time := by
  obtain ⟨M, H, nonneg, ch, bound⟩ := jet
  let L : RateThreshold m := ⟨H.comparisons ++ U.bounds.threshold.comparisons⟩
  have cl : CommonFar serve.actual L := ch.append (childThreshold U serve.threshold_rateGap)
  refine ⟨M, ⟨G.comparisons ++ O.bounds.threshold.comparisons ++ L.comparisons⟩, nonneg,
    (common.append (childThreshold O rates)).append cl, ?_⟩
  intro i z hit target _
  obtain ⟨r₀, rl⟩ := (RateThreshold.ready_append _ L).mp target.2.2
  obtain ⟨rg, ro⟩ := (RateThreshold.ready_append G O.bounds.threshold).mp r₀
  have old := hit
  rw [tests] at old
  obtain ⟨a, rfl, rfl, side, band⟩ := cover i z ⟨old, target.1, rg⟩
  have refReady : L.Ready (ref.test a).path (X.point a).re := by rw [path]; exact rl
  have atPoint := serve.target_of_ready cl a refReady
  have trial : X.point a ∈ ((U.family.test a).geometry.room d.sign d.band).fringe := by
    have prior : X.point a ∈ ((A.test (index a)).geometry.room (X.sign a) (X.band a)).fringe := by
      rwa [side, band]
    have up := serve.clear a (X.band a) (lower a prior)
    have mem := serve.usable a
    have pos := ((serve.actual.test a).geometry.room (X.sign a) (X.band a)).collar_positive _ mem.1.1
    rw [same, ← side, ← band]
    exact ⟨mem.1, by linarith, mem.2⟩
  have after : lead ≤ familyLead serve.actual a (X.point a) := by
    unfold familyLead
    linarith [(serve.actual.test a).geometry_backstep, late a]
  have first := d.domain O gaps pay (index a) (a := X.point a)
    ⟨hit, (O.family.test _).cut_le_re_of_mem_room hit.1, (O.ready_iff _ _ _).mpr ro⟩
  have last := d.domain U sgaps spay a (a := X.point a)
    ⟨trial, (U.family.test _).cut_le_re_of_mem_room trial.1, (U.ready_iff _ _ _).mpr atPoint.right.2.2⟩
  have lifts : (O.evaluation (index a)).lift = (U.evaluation a).lift := by
    funext s j
    rw [O.lifts, U.lifts, marks, there]
  have cost : (serve.actual.test a).path.joinCost d.band (X.point a).re =
      (A.test (index a)).path.joinCost d.band (X.point a).re := by
    unfold FreePath.joinCost FreePath.scale
    rw [serve.logarithm_eq, serve.rate_eq, path]
  have eq := ((U.same_inputs a).input_eq (X.point a)).symm.trans
    ((serve.input_point a).trans ((input a).trans ((O.same_inputs (index a)).input_eq (X.point a))))
  have raw : ((O.evaluation (index a)).raw d.sign (PacketLabel.child d.band 0 d.exponent)).jet w (X.point a) =
      ((U.evaluation a).raw d.sign (PacketLabel.child d.band 0 d.exponent)).jet w (X.point a) := by
    refine PositiveAnalytic.liftedEvaluation_jet_eq _ _ ?_ first last eq.symm w
    rw [Series.raw_nextLift, Series.raw_nextLift]
    simp only [Series.nextLift, dite_eq_left d.next, lifts]
  rw [raw, ← cost]
  exact bound a _ trial atPoint.left after

#print axioms DeletedChild.JetAt.ofServing

end Hilbert16.CleanRoom.Route
