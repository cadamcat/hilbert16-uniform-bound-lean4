import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.ScheduledChildReference
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedJets
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierChildren
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
/-! # Simultaneous control of the preceding children

First intersect the ordinary domains and angle caps for the
original children. Only then bound the orders and reserve on
the chosen words, and the side weight at the working backstep.
Source: `03-separation.tex:91–147,1335–1354`, `04-calculus.tex:34–77,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages
open JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {d : DeletedChild C}

def DeletedChild.PriorWords (d : DeletedChild C) (V : ServedChart K) (U : Set (ComplexSpace n))
    (cap : Fin m → ℝ) (rate : ℝ) (N J : ℕ) (side : ℝ → ℝ) (lead : ℝ) : Prop :=
  ∀ {R W : PacketRequest m n k b}, GapTransitionsAtBands R → (gapInventory C R).Refines W →
    R.derivatives ⊆ wordsUpTo N → closure W.ordinary.larger ⊆ U → (∀ j, W.maximumJoinEpsilon j ≤ cap j) →
    J ≤ W.jetOrder → J ≤ W.taylorOrder → side W.backstep ≤ W.minimumSideWeight →
    ∀ {ι : Type} {A : ControlledPacketTests F b W ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
      (O : FlagPacketResponse A seed) {hard : FamilyControls m},
      A.WithinWindowControls hard → (∀ i, (seed i).lift = V.mark (A.test i).path.freeLog) →
      CommonFar A A.threshold → O.family.test = A.test → ChildReference V A lead →
      ∀ e : DeletedChild C, e.Prior d → ∀ w ∈ R.derivatives, e.JetAt O w rate lead

set_option maxHeartbeats 1800000 in
theorem DeletedChild.priorWords (prior : ∀ e : DeletedChild C, e.Prior d → e.AllWords V) :
    ∃ (U : Set (ComplexSpace n)) (cap : Fin m → ℝ) (rate : ℝ),
      IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < cap j) ∧ 0 < rate ∧
      ∀ N, ∃ (J : ℕ) (side : ℝ → ℝ) (lead : ℝ), 0 ≤ lead ∧ d.PriorWords V U cap rate N J side lead := by
  classical
  let I := {e : DeletedChild C // e.Prior d}
  choose U cap r op mem cap0 pos read using fun x : I => prior x.val x.property
  obtain ⟨rate, rate0, rateLe⟩ := exists_pos_le_on (Set.finite_univ (α := I)) r (fun x _ => pos x)
  choose ceiling low below using fun j : Fin m =>
    exists_pos_le_on (Set.finite_univ (α := I)) (fun x => cap x j) (fun x _ => cap0 x j)
  refine ⟨⋂ x, U x, ceiling, rate, isOpen_iInter_of_finite op, mem_iInter.mpr mem, low, rate0, ?_⟩
  intro N
  let T := I × ↥(wordsUpTo (n := n) (k := k) N)
  letI : Fintype T := Fintype.ofFinite T
  choose J side start start0 estimates using fun t : T => read t.1 t.2.val
  choose floor bound using fun back : ℝ =>
    (Set.finite_range (fun t => side t back)).bddAbove
  obtain ⟨time, shift⟩ := (Set.finite_range start).bddAbove
  refine ⟨Finset.univ.sup J, floor, max 0 time, le_max_left _ _, ?_⟩
  intro R W gaps pay words inside small jet taylor weight ι A seed O hard within marks rates tests reference e h w hw
  let x : I := ⟨e, h⟩
  let t : T := (x, ⟨w, words hw⟩)
  have high := Finset.le_sup (f := J) (Finset.mem_univ t)
  have later := (shift (Set.mem_range_self t)).trans (le_max_right 0 time)
  have powers (i) : (A.test i).geometry.sidePower ≤ V.power :=
    (reference.literal (le_max_left _ _)).2.1.side_power i
  have readJet : e.JetAt O w (r x) (start t) :=
    estimates t gaps pay (inside.trans (iInter_subset U x))
      (fun j => (small j).trans (below j x (mem_univ _))) (high.trans jet) (high.trans taylor)
      ((bound W.backstep (Set.mem_range_self t)).trans weight)
      hw O within powers marks rates tests (reference.mono later)
  exact readJet.mono tests (rateLe x (mem_univ _)) later

#print axioms DeletedChild.priorWords

end Hilbert16.CleanRoom.Route
