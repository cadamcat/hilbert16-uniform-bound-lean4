import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BranchTubes
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildTargets
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledGapAssembly
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledGapService
import Hilbert16.CleanRoom.Calculus.SourcePayments
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
/-! # Synchronizing the estimates of the deleted jets

Only finitely many original children occur. For each of them
keep the ordinary domain, the rate and the angular ceilings
through all independent words. The jet orders, side weights and
physical delays can then be chosen on each finite set of words.
Source: `03-separation.tex:91–147,191–205,1335–1354`,
`04-calculus.tex:34–77,494–537,839–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData Cleanup Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {R W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
  {d : DeletedChild C} {rate lead : ℝ} {w : List (ComplexDerivativeSlot (n + k))}

theorem DeletedChild.JetAt.mono (h : d.JetAt O w rate lead) (tests : O.family.test = A.test)
    {r t : ℝ} (less : r ≤ rate) (later : lead ≤ t) : d.JetAt O w r t := by
  obtain ⟨M, H, pos, common, bound⟩ := h
  refine ⟨M, H, pos, common, ?_⟩
  intro i z hit ready after
  have room : z ∈ ((A.test i).geometry.room d.sign d.band).fringe := by rwa [← tests]
  have cost : 0 ≤ (A.test i).path.joinCost d.band z.re := by
    unfold FreePath.joinCost FreePath.scale
    exact (div_pos (Real.exp_pos _) ((A.test i).geometry.rates_positive d.sign d.band _ room.1.1)).le
  exact (bound i z hit ready (later.trans after)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg less) cost)) pos)

theorem target_of_deletedJets (ready : ∃ far, CommonFar A far ∧ ResponseAtTargets O far)
    (gaps : GapTransitionsAtBands R) (pay : (gapInventory C R).Refines W)
    (jets : ∀ (d : DeletedChild C) w, w ∈ R.derivatives → d.JetAt O w rate lead) :
    TargetChildJets O R rate lead := by
  classical
  let I := DeletedChild C × ↥R.derivatives
  letI : Fintype I := Fintype.ofFinite I
  choose M H nonneg common bound using fun t : I => jets t.1 t.2.val t.2.property
  obtain ⟨G, cg, read⟩ := Series.exists_common_threshold_of_finite A H common
  obtain ⟨N, cn, on⟩ := ready
  refine ⟨∑ t, M t, ⟨N.comparisons ++ G.comparisons⟩, Finset.sum_nonneg (fun t _ => nonneg t),
    cn.append cg, on.append G, ?_⟩
  intro i s j z next hit target late a child neg
  let d : DeletedChild C := ⟨s, j, next, a, child, neg⟩
  refine ⟨d.domain O gaps pay i ⟨hit, (O.family.test i).cut_le_re_of_mem_room hit.1,
    (on i z target.left).2⟩, ?_⟩
  intro w hw
  let t : I := (d, ⟨w, hw⟩)
  have here : ForwardTarget A (H t) i z := ⟨target.1, target.2.1, read target.right.2.2 t⟩
  exact (bound t i z hit here late).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := M) (fun u _ => nonneg u)
      (Finset.mem_univ _)) (Real.exp_pos _).le)

def DeletedChild.AllWords (d : DeletedChild C) (V : ServedChart K) : Prop :=
  ∃ (U : Set (ComplexSpace n)) (cap : Fin m → ℝ) (rate : ℝ),
    IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < cap j) ∧ 0 < rate ∧
    ∀ w, ∃ (J : ℕ) (side : ℝ → ℝ) (lead : ℝ), 0 ≤ lead ∧ d.UniformJet V U cap rate w J side lead

set_option maxHeartbeats 2400000 in
theorem gapChildren_of_allWords (child : ∀ d : DeletedChild C, d.AllWords V) : GapChildren C V := by
  classical
  choose U cap r op mem cap0 pos read using child
  obtain ⟨rate, rate0, rateLe⟩ := exists_pos_le_on (Set.finite_univ (α := DeletedChild C)) r (fun d _ => pos d)
  choose ceiling low below using fun j : Fin m =>
    exists_pos_le_on (Set.finite_univ (α := DeletedChild C)) (fun d => cap d j) (fun d _ => cap0 d j)
  refine ⟨⋂ d, U d, ceiling, rate, isOpen_iInter_of_finite op, mem_iInter.mpr mem, low, rate0, ?_⟩
  intro N
  let I := DeletedChild C × ↥(wordsUpTo (n := n) (k := k) N)
  letI : Fintype I := Fintype.ofFinite I
  choose J side start start0 estimates using fun t : I => read t.1 t.2.val
  choose floor bound using fun back : ℝ =>
    (Set.finite_range (fun t => side t back)).bddAbove
  obtain ⟨time, shift⟩ := (Set.finite_range start).bddAbove
  refine ⟨Finset.univ.sup J, max 0 time, floor, le_max_left _ _, ?_⟩
  intro paid large back angles positive small room inside R W pay eq fixed _ weight reserve nonneg enough
  intro ι B A seed hard same angular held within marks rates O tests ready
  have powers (i) : (A.test i).geometry.sidePower ≤ V.power := by rw [same]; exact held.side_power i
  have gaps : GapTransitionsAtBands R := fun s j =>
    wordRequest_gaps (m := m) (k := k) (c := b) (N := N) (β := back)
      (held := Finset.univ) positive s j (Finset.mem_univ _)
  have fit : closure W.ordinary.larger ⊆ ⋂ d, U d := by rw [eq]; exact inside
  apply target_of_deletedJets ready gaps pay
  intro d w hw
  let t : I := (d, ⟨w, hw⟩)
  have asked := (refines_iff.mp pay).1
  have high := (Finset.le_sup (f := J) (Finset.mem_univ t)).trans large
  have readJet : d.JetAt O w (r d) (start t) :=
    estimates t gaps pay (fit.trans (iInter_subset U d))
      (fun j => (congrFun fixed j).le.trans ((small j).trans (below j d (mem_univ _))))
      (high.trans asked.jet) (high.trans asked.taylor) ((bound W.backstep (Set.mem_range_self t)).trans weight)
      hw O within powers marks rates tests ⟨reserve, nonneg,
        (shift (Set.mem_range_self t)).trans ((le_max_right _ _).trans enough), B, same, angular, held⟩
  exact readJet.mono tests (rateLe d (mem_univ _)) ((shift (Set.mem_range_self t)).trans (le_max_right _ _))

#print axioms target_of_deletedJets
#print axioms gapChildren_of_allWords

end Hilbert16.CleanRoom.Route
