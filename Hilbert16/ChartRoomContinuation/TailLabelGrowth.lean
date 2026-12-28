import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.RootResponseGrowth
import Hilbert16.OneRateLayers.PathSupply.Pending.EvalCongr
/-! # Growth on retained angular tails of a planned response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R L : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {B : ControlledPacketTests F b R Unit} {E : ∀ i, PacketEvaluation C (B.test i)}

/-- Once the retained angular tail lies in the same owner regions of the
planned reply, lift and input agreement transfer its exact growth bound.
The coverage windows of both evaluations and the growth window of the
reply are combined with a clock for the start of the common tail.
Source: `03-separation.tex:91–147`, `04-calculus.tex:46–77,95–109,288–304`. -/
theorem FlagPacketResponse.labelGrowth_on_owner_tail
    (O : FlagPacketResponse A seed) (i : ι) (s : ℝ)
    (same : (B.test ()).SameInputs (A.test i))
    (thresholds : B.threshold = A.threshold)
    (lift : (E ()).lift = (seed i).lift)
    (ownerTail : ∀ sign j region ⦃z : ℂ⦄, s < z.re →
      z ∈ (B.test ()).ownerRegion sign j region →
        z ∈ (O.family.test i).ownerRegion sign j region)
    (scale : ∀ sign j ⦃z : ℂ⦄, z ∈ ((O.family.test i).geometry.room sign j).domain →
      ((O.family.test i).geometry.determination sign j).scale j z =
        ((B.test ()).geometry.determination sign j).scale j z)
    (refines : L.GrowthDemandRefines R) (coverage : PacketFamilyCoverage B E) {K : ℝ}
    (growth : PacketLabelGrowth O.family O.evaluation L K) :
    PacketLabelGrowth B E L K := by
  let T := B.test ()
  let U := O.family.test i
  have inputs : T.SameInputs U := by
    obtain ⟨f, log, bg, cap, anchor, o⟩ := same
    obtain ⟨f', log', bg', cap', anchor', o'⟩ := O.same_inputs i
    exact ⟨f.trans f', log.trans log', bg.trans bg', cap.trans cap', anchor.trans anchor', o.trans o'⟩
  have cost (j : Fin m) : U.path.enteringExceptional j = T.path.enteringExceptional j := by
    unfold FreePath.enteringExceptional FreePath.exceptional
    rw [← inputs.2.2.2.1]
  have liftEq (sign : Bool) (j : Fin m) : (E ()).lift sign j = (O.evaluation i).lift sign j :=
    (congrFun (congrFun lift sign) j).trans (O.lifts i sign j).symm
  obtain ⟨G, gSupported, estimate⟩ := growth
  obtain ⟨D, dSupported, covered⟩ := coverage
  let responseBounds := O.bounds.toUniformPacketBounds
  let Hresp := responseBounds.threshold
  let floor := max s (U.workingAnchor - R.backstep) + 1
  let clock : RateExpression m × ℝ := (.logarithm T.path.smallestNode, Real.exp floor)
  let H : RateThreshold m :=
    ⟨clock :: (G.comparisons ++ (D.comparisons ++ Hresp.comparisons))⟩
  have supported : ∀ e ∈ H.comparisons, ∃ t ∈ B.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_cons.mp he with same | prior
    · subst e
      obtain ⟨f, hf, shape⟩ := B.logarithm_comparisons T.path.smallestNode
      exact ⟨f, hf, shape.symm⟩
    · rcases List.mem_append.mp prior with inGrowth | inCoverage
      · obtain ⟨g, hg, shape⟩ := gSupported e inGrowth
        obtain ⟨f, hf, other⟩ := O.family_threshold_expressions g hg
        exact ⟨f, thresholds.symm ▸ hf, shape.trans other⟩
      · rcases List.mem_append.mp inCoverage with original | response
        · exact dSupported e original
        · obtain ⟨g, hg, shape⟩ := responseBounds.threshold_expressions e response
          obtain ⟨f, hf, other⟩ := O.family_threshold_expressions g hg
          exact ⟨f, thresholds.symm ▸ hf, shape.trans other⟩
  have ownerStarted (sign : Bool) (j : Fin m) (region : PacketRegion)
      {z : ℂ} (inside : z ∈ T.ownerRegion sign j region) : T.path.start < z.re :=
    T.path_backstep.trans_lt (T.cut_lt_re_of_mem_room (T.ownerRegion_subset_domain sign j region inside))
  have tail {z : ℂ} (started : T.path.start < z.re) (h : T.InWindow H z.re) :
      s < z.re ∧ U.InWindow G z.re := by
    have hc := h.2 clock (List.mem_cons_self ..)
    change Real.exp floor ≤ T.path.referenceLog T.path.smallestNode z.re at hc
    rw [T.path.smallest_log _ started] at hc
    have late := Real.exp_le_exp.mp hc
    dsimp [floor] at late
    refine ⟨by linarith [le_max_left s (U.workingAnchor - R.backstep)], ?_⟩
    refine ⟨by linarith [le_max_right s (U.workingAnchor - R.backstep)], ?_⟩
    intro e he
    rw [← rateExpression_eval_eq_of_referenceLog inputs.2.1 inputs.2.2.2.2.1 e.1]
    exact h.2 e (List.mem_cons_of_mem _ (List.mem_append_left _ he))
  have domains {z : ℂ} (started : T.path.start < z.re) (h : T.InWindow H z.re) :
      T.CoverAt (E ()).domain (E ()).backgroundRawDomain z ∧
        U.CoverAt (O.evaluation i).domain (O.evaluation i).backgroundRawDomain z := by
    have remaining : T.InWindow ⟨D.comparisons ++ Hresp.comparisons⟩ z.re :=
      ⟨h.1, fun e he => h.2 e (List.mem_cons_of_mem _ (List.mem_append_right _ he))⟩
    exact ⟨covered () z ⟨h.1, fun e he => remaining.2 e (List.mem_append_left _ he)⟩,
      responseBounds.coverage i z ⟨(tail started h).2.1, fun e he => by
        rw [← rateExpression_eval_eq_of_referenceLog inputs.2.1 inputs.2.2.2.2.1 e.1]
        exact remaining.2 e (List.mem_append_right _ he)⟩⟩
  have main {z : ℂ} {sign : Bool} {α : PacketLabel m} (late : s < z.re)
      (d : T.MainDemandAt L sign α z) : U.MainDemandAt L sign α z := by
    rcases d with ⟨j, p, label, wanted, inside⟩ |
      ⟨u, wanted, background, side, label, own, inside⟩
    · exact Or.inl ⟨j, p, label, wanted, ownerTail sign j .band late inside⟩
    · exact Or.inr ⟨u, wanted, background, side, label, own,
        ownerTail u.sign u.owner u.region late inside⟩
  have includeMain (V : PacketTest F n b R) {z : ℂ} {sign : Bool} {α : PacketLabel m}
      (d : V.MainDemandAt L sign α z) : V.MainDemandAt R sign α z := by
    rcases d with ⟨j, p, label, wanted, inside⟩ | ⟨u, wanted, ownership⟩
    · exact Or.inl ⟨j, p, label, refines.1 wanted, inside⟩
    · exact Or.inr ⟨u, refines.2.1 u wanted, ownership⟩
  have background {z : ℂ} {l : Fin m} {sign : Bool} {α : PacketLabel m} (late : s < z.re)
      (d : T.BackgroundDemandAt L l sign α z) : U.BackgroundDemandAt L l sign α z := by
    obtain ⟨u, wanted, side, bg, label, own, inside⟩ := d
    exact ⟨u, wanted, side, bg, label, own, ownerTail u.sign u.owner u.region late inside⟩
  have raw (sign : Bool) (j : Fin m) (α : Space j.val)
      (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (h : T.InWindow H z.re)
      (d : T.MainDemandAt L sign ⟨j.castSucc, α⟩ z) :
      ((E ()).raw sign ⟨j.castSucc, α⟩).jet word z =
        ((O.evaluation i).raw sign ⟨j.castSucc, α⟩).jet word z := by
    have started : T.path.start < z.re := by
      rcases d with ⟨j', p, _, _, inside⟩ | ⟨u, _, _, _, _, _, inside⟩
      · exact ownerStarted sign j' .band inside
      · exact ownerStarted u.sign u.owner u.region inside
    obtain ⟨old, new⟩ := domains started h
    apply jet_eq_of_same_input_lift _ _ (old.1 _ _ (includeMain T d))
      (new.1 _ _ (includeMain U (main (tail started h).1 d))) (inputs.input_eq z) _ word
    exact ((E ()).raw_lift sign j α).trans
      ((liftEq sign j).trans ((O.evaluation i).raw_lift sign j α).symm)
  have bg (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val)
      (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (h : T.InWindow H z.re)
      (d : T.BackgroundDemandAt L l sign ⟨j.castSucc, α⟩ z) :
      ((E ()).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z =
        ((O.evaluation i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet word z := by
    obtain ⟨u, wanted, side, bg, label, own, inside⟩ := d
    obtain ⟨old, new⟩ := domains (ownerStarted u.sign u.owner u.region inside) h
    have oldDom := old.2 u (refines.2.1 u wanted) l bg own inside
    have newDom := new.2 u (refines.2.1 u wanted) l bg own
      (ownerTail u.sign u.owner u.region (tail (ownerStarted u.sign u.owner u.region inside) h).1 inside)
    rw [side, label] at oldDom newDom
    apply jet_eq_of_same_input_lift _ _ oldDom newDom (inputs.input_eq z) _ word
    exact ((E ()).backgroundRaw_lift l sign j α).trans
      ((liftEq sign j).trans ((O.evaluation i).backgroundRaw_lift l sign j α).symm)
  refine ⟨H, supported, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro q sign j α word hw z hz
    cases q
    obtain ⟨late, win⟩ := tail (ownerStarted sign j .band hz.1.1) hz.1.2
    have inside := ownerTail sign j .band late hz.1.1
    rw [raw sign j α word hz.1.2 hz.2, ← scale sign j inside.1, ← cost j]
    exact estimate.raw_growth i sign j α word hw z ⟨⟨inside, win⟩, main late hz.2⟩
  · intro q sign j α word hw z hz demand
    cases q
    obtain ⟨late, win⟩ := tail (ownerStarted sign j .fringe hz.1) hz.2
    have inside := ownerTail sign j .fringe late hz.1
    rw [raw sign j α word hz.2 demand, ← scale sign j inside.1]
    exact estimate.side_growth i sign j α word hw z ⟨inside, win⟩ (main late demand)
  · intro q sign j α l requested word hw z hz hwin demand
    cases q
    obtain ⟨late, win⟩ := tail (ownerStarted sign j .band hz) hwin
    have inside := ownerTail sign j .band late hz
    rw [bg l sign j α word hwin demand, ← scale sign j inside.1, ← cost j]
    exact estimate.background_raw_growth i sign j α l requested word hw z inside win (background late demand)
  · intro q sign j α l requested word hw z hz hwin demand
    cases q
    obtain ⟨late, win⟩ := tail (ownerStarted sign j .fringe hz) hwin
    have inside := ownerTail sign j .fringe late hz
    rw [bg l sign j α word hwin demand, ← scale sign j inside.1]
    exact estimate.background_raw_side i sign j α l requested word hw z inside win (background late demand)

#print axioms FlagPacketResponse.labelGrowth_on_owner_tail

end Hilbert16.OneRateLayers
