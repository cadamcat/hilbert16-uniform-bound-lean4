import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildResponse
import Hilbert16.CleanRoom.Calculus.ScheduledChildSelection
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledFrameLead
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceTrialOrder
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # Common second trials for the deleted children of a solved list

Fix the ordinary domain and ceilings once. For each requested word
length take the largest frame order, the total reserve and the two
physical leads before the old backstep and side weights are supplied.
Only the gap transitions enter this reading.
Source: `03-separation.tex:91–147`, `04-calculus.tex:34–77,494–537,795–869,971–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k order : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {κ : Type} [Fintype κ] {K : κ → PacketCore Tag F n b} {D : ∀ i, PacketData (K i)}
  {rate : κ → ℝ} {ray : RayDepth V.chart} {upper : Fin m → ℝ}

def CommonChildPlans (V : ServedChart C) (order : ℕ) (ray : RayDepth V.chart)
    {κ : Type} {K : κ → PacketCore Tag F n b} (D : ∀ i, PacketData (K i)) (rate : κ → ℝ)
    (U : Set (ComplexSpace n)) (cap : Fin m → ℝ) : Prop :=
  ∀ d : ℕ, ∃ (jets : κ → ℕ) (lead frameLead : κ → ℝ) (step padding : ℝ) (padding0 : 0 ≤ padding),
    0 ≤ step ∧ (∀ i, lead i ≤ step ∧ frameLead i ≤ step) ∧
    ∀ (W : PacketRequest m n k b) (reserve : ℝ), (∀ j, 4 * W.maximumJoinEpsilon j ≤ cap j) →
      ∃ (plan : κ → ChildCut m k b) (ask : κ → PacketRequest m n k b) (side : κ → ℝ) (sideFloor : ℝ),
        ∀ i, let O := (plan i).working
          (∀ j, O.maximumJoinEpsilon j = 4 * W.maximumJoinEpsilon j) ∧
          W.backstep + reserve + padding ≤ (O.familyAdmission padding padding0).backstep ∧
          (plan i).reserve ≤ padding ∧ U ⊆ O.ordinary.larger ∧ side i ≤ sideFloor ∧
          WindowServesRoomsAt V.chart V.mark order V.power U ray (jets i)
            (O.familyAdmission padding padding0) (side i) (frameLead i) ∧
          (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ (ask i).derivatives) ∧
          ChildJetReply (D i) V.mark (plan i) (ask i) (rate i) (lead i)

set_option maxHeartbeats 3200000 in
theorem commonChildPlans (high : V.order ≤ order) (opened : IsOpen near) (centre : Blueprint.complexify b ∈ near)
    (upper0 : ∀ j, 0 < upper j)
    (frame : ∀ B : ℕ, ∃ jets : ℕ, ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ B → Q.taylorOrder ≤ B →
      (∀ j, Q.maximumJoinEpsilon j ≤ upper j) →
      WindowServesRoomsWith V.chart V.mark V.order V.power near ray jets Q)
    (children : ∀ i, CommonChildSelections (D i) V.mark (rate i)) :
    ∃ (U : Set (ComplexSpace n)) (cap : Fin m → ℝ),
      IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < cap j) ∧ U ⊆ near ∧
      CommonChildPlans V order ray D rate U cap := by
  classical
  choose zone ceilings openZone inZone atOrder using children
  have pos (i : κ) : ∀ j, 0 < ceilings i j := by
    obtain ⟨_, _, _, _, _, _, positive, _⟩ := atOrder i 0
    exact positive
  choose small small0 le using fun j : Fin m =>
    exists_pos_le_on (Set.finite_univ (α := κ)) (fun e => ceilings e j) (fun e _ => pos e j)
  let cap j := min (upper j) (small j)
  have cap0 j : 0 < cap j := lt_min (upper0 j) (small0 j)
  let U := near ∩ ⋂ i, zone i
  have sub : U ⊆ near := inter_subset_left
  refine ⟨U, cap, opened.inter (isOpen_iInter_of_finite openZone), ⟨centre, mem_iInter.mpr inZone⟩,
    cap0, sub, fun d => ?_⟩
  choose model room lead credit lead0 credit0 _cap0 reply using fun i => atOrder i d
  have serves (i : κ) : ∃ (jets : ℕ) (start : ℝ), 0 ≤ start ∧ ∀ W : PacketRequest m n k b,
      W.jetOrder ≤ max (model i).jetOrder (model i).taylorOrder →
      W.taylorOrder ≤ max (model i).jetOrder (model i).taylorOrder →
      (∀ j, W.maximumJoinEpsilon j ≤ upper j) →
        ∃ side, WindowServesRoomsAt V.chart V.mark order V.power U ray jets W side start := by
    obtain ⟨jets, ready⟩ := frame (max (model i).jetOrder (model i).taylorOrder)
    have inside : U ⊆ (model i).ordinary.larger :=
      inter_subset_right.trans ((iInter_subset zone i).trans (room i))
    exact ⟨jets, frameLeadAtOrders (model i) inside sub upper0
      (fun W jet taylor small => (ready W jet taylor small).raiseTrialOrder high)⟩
  choose jets frameLead frameLead0 serve using serves
  let padding := ∑ i, credit i
  have padding0 : 0 ≤ padding := Finset.sum_nonneg fun i _ => credit0 i
  let step := ∑ i, (lead i + frameLead i)
  have times i : 0 ≤ lead i + frameLead i := add_nonneg (lead0 i) (frameLead0 i)
  refine ⟨jets, lead, frameLead, step, padding, padding0, Finset.sum_nonneg (fun i _ => times i), ?_, ?_⟩
  · intro i
    have total : lead i + frameLead i ≤ step := Finset.single_le_sum (fun j _ => times j) (Finset.mem_univ i)
    exact ⟨(le_add_of_nonneg_right (frameLead0 i)).trans total, (le_add_of_nonneg_left (lead0 i)).trans total⟩
  intro W reserve below
  have positive (j) : 0 < 4 * W.maximumJoinEpsilon j := mul_pos four_pos (W.maximumJoinEpsilon_positive _)
  choose plan ask same bounded exactAngle late all read using fun i =>
    reply i (W.backstep + reserve) positive (fun j => (below j).trans ((min_le_right _ _).trans (le j i (mem_univ i))))
  let O (i) := (plan i).working
  let ref (i) := (O i).familyAdmission padding padding0
  choose side paid using fun i => serve i (ref i) (same i).jet (same i).taylor
    (fun j => (exactAngle i j).trans_le ((below j).trans (min_le_left _ _)))
  refine ⟨plan, ask, side, ∑ i, |side i|, fun i => ?_⟩
  have ordinary : U ⊆ (O i).ordinary.larger := by
    unfold O
    rw [(same i).ordinary]
    exact inter_subset_right.trans ((iInter_subset zone i).trans (room i))
  exact ⟨exactAngle i, add_le_add_left (late i).le padding,
    (bounded i).trans (Finset.single_le_sum (fun j _ => credit0 j) (Finset.mem_univ i)), ordinary,
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (side j)) (Finset.mem_univ i)),
    paid i, fun _ hw => all i (Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr hw), read i⟩

#print axioms commonChildPlans

end Hilbert16.CleanRoom.Series
