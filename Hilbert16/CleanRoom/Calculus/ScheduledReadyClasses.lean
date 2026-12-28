import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawFrameReplyInputs
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawReplyDemandParts
import Hilbert16.CleanRoom.Tools.JointLawZeroCoefficients
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.NeedCeiling
import Hilbert16.Retest.FormalArray
/-! # Reserved working classes at marked replies

Close a fixed word request under all its finite uses before taking the
angle ceiling. The model fixes the growth price for the side payment.
The selected working plan retains the prescribed angles, even after
the extra finite demands have been added.
Source: `03-separation.tex:91–112,142–147,191–205,1335–1354`;
`04-calculus.tex:34–77,223–241,407–429,494–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}

/-- Only the working shape and the reserve are uniform in the side
and backstep controls of a class. Estimates use the actual working
family once those controls have been fixed. -/
def ScheduledReadyClasses (D : PacketData C) (S : RoomComplexPathSupply C D) : Prop :=
  ∀ R : PacketRequest m n k b, ∃ (model : PacketRequest m n k b) (reserve : ℝ)
    (cap : Fin m → ℝ), (∀ j, 0 < cap j) ∧
    ∀ U, R.SameBeforeCeiling U → (∀ j, U.maximumJoinEpsilon j ≤ cap j) →
      ∀ side : ℝ, ∃ demand Q : PacketRequest m n k b, S.ready demand Q ∧
        U.RefinesExceptAngles demand ∧ U.Refines (D.plan Q).working ∧
        side ≤ (D.plan Q).working.minimumSideWeight ∧
        model.SameBeforeCeiling (D.plan Q).working ∧ D.familyReserve Q ≤ max reserve 0 ∧
        ∀ j ∈ U.retainedJoins, (D.plan Q).working.maximumJoinEpsilon j = U.maximumJoinEpsilon j

private theorem combineFit {R U W : PacketRequest m n k b}
    (h : R.RefinesExceptAngles U) (g : U.RefinesExceptAngles W) : R.RefinesExceptAngles W :=
  ⟨h.labels.trans g.labels, h.joins.trans g.joins, h.words.trans g.words, fun u hu => g.uses u (h.uses u hu),
    h.side.trans g.side, fun t ht => g.transitions t (h.transitions t ht), h.normalizations.trans g.normalizations,
    h.jet.trans g.jet, h.taylor.trans g.taylor, h.backstep.trans g.backstep, g.smaller.trans h.smaller,
    g.larger.trans h.larger, fun U hU => g.named U (h.named U hU)⟩

set_option maxHeartbeats 3200000 in
/-- Each numerical choice pays the same model's growth, the listed
fringe uses, and the prescribed working reserve. -/
theorem ScheduledReadyClasses.retained (ready : ScheduledReadyClasses D S) (germs : ZeroGermsAgree C) :
    PreparedRetainedReplyInputsInReservedClasses D S := by
  intro request _ gaps asked J E room opened contains
  refine ⟨J, le_rfl, fun words keeps _ _ _ => ?_⟩
  obtain ⟨O, small, large, inside, agree, domains⟩ := exists_replyRoom germs words opened contains
  let base := replyDemand C words O one_pos E
  obtain ⟨model, reserve, cap, pos, select⟩ := ready base
  let bound := max model.jetOrder model.taylorOrder
  let ceiling (j : Fin m) := min (base.maximumJoinEpsilon j) (cap j)
  refine ⟨(model, reserve), bound, model.ordinary.larger_open,
    model.ordinary.closure_inside (subset_closure model.ordinary.contains_germ),
    fun lower => ⟨ceiling, fun j => lt_min (base.maximumJoinEpsilon_positive j) (pos j), ?_⟩⟩
  intro R before below cut angle gap η angle0 _ η0 terms
  let X := replyDemand C R O angle0 E
  let U := X.lowerAngles cap pos
  have same : base.SameBeforeCeiling U :=
    (replyDemand_sameBeforeCeiling C before O one_pos angle0 E).trans (X.sameBeforeCeiling_lowerAngles cap pos)
  let g := D.uniform_forward_anchors.growthBound model
  let side := max lower (2 * (g + 1) / η)
  obtain ⟨demand, Q, prepared, compatible, paid, high, selected, bounded, fixed⟩ :=
    select U same (X.lowerAngles_below cap pos) side
  let W := (D.plan Q).working
  have hX : X.Refines W := (X.pays_lowerAngles cap pos).refines.trans paid
  have full := appendFiniteDemand_pays (replyBase C R O angle0) E
  have paidBase : (replyBase C R O angle0).Refines W := full.1.refines.trans hX
  have main := replyDemand_refinesExceptAngles C R (before.ordinary.symm ▸ small)
    (before.ordinary.symm ▸ large) angle0 E
  have refined : R.Refines W := (main.trans_refines hX).refines fun j =>
    (paidBase.2.2.2.2.2.1 j).trans (replyBase_angle_le C R O angle0 j)
  have exactAngle (j : Fin m) (hj : j ∈ R.retainedJoins) : W.maximumJoinEpsilon j = R.maximumJoinEpsilon j := by
    have le : R.maximumJoinEpsilon j ≤ X.maximumJoinEpsilon j :=
      le_appendFiniteDemand_angle (R := replyBase C R O angle0) (E := E)
        (replyBase_angle_on C R O angle0 hj).ge (fun e he =>
          ((below j hj).trans (min_le_left _ _)).trans
            (((appendFiniteDemand_pays (replyBase C words O one_pos) E).2 e he).refines.2.2.2.2.2.1 j))
    have member : j ∈ U.retainedJoins :=
      mem_appendFiniteDemand_joins (R := replyBase C R O angle0) (E := E) hj
    exact le_antisymm (refined.2.2.2.2.2.1 j)
      ((le_min le ((below j hj).trans (min_le_right _ _))).trans_eq (fixed j member).symm)
  have closed : closure W.ordinary.larger ⊆ closure O.larger := closure_mono paidBase.exceptAngles.larger
  have child (t : TransitionRequest m) (ht : t ∈ R.transitions) (hz : t.prefixValues = 0)
      (a : ℝ) (term : a ∈ (cut t ht hz).terms) : childUse t a ∈ W.domainUses :=
    paidBase.2.2.2.1 _ (List.mem_append_right _ (List.mem_append_left _
      (childUse_mem ht (((cut t ht hz).exact_terms a).mp term).1 (terms t ht hz a term))))
  refine ⟨demand, Q, ⟨selected, bounded⟩, ⟨combineFit (main.trans_refines (X.pays_lowerAngles cap pos).refines)
    compatible, prepared, refined, selected.jetOrder.trans_le (le_max_left _ _),
    selected.taylorOrder.trans_le (le_max_right _ _), ?_, closed.trans inside, (le_max_left _ _).trans high,
    fun j off => (paidBase.2.2.2.2.2.1 j).trans (replyBase_angle_off C R O angle0 off), ?_, ?_, ?_, ?_,
    ?_, ?_, fun sign j => paidBase.1 (Finset.mem_union_right _ (zeroLabel_mem sign j)),
    fun sign j h => paidBase.2.2.2.1 _ (List.mem_append_right _ (List.mem_append_right _ (zeroFringeUse_mem sign j h)))⟩,
    exactAngle⟩
  · intro t ht hz a term _
    refine ⟨child t ht hz a term, fun terminal z here => ?_⟩
    exact domains z (closed here) t (before.transitions ▸ ht) a
      (mem_childrenBelow (((cut t ht hz).exact_terms a).mp term).1 (terms t ht hz a term)) terminal
  · intro j held
    rw [exactAngle j held]
    linarith [R.maximumJoinEpsilon_positive j]
  · intro e member
    have h := (full.2 e member).refines.trans hX
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.exceptAngles.transitions, h.exceptAngles.normalizations,
      h.exceptAngles.named⟩
  · refine ⟨W, subset_rfl, fun _ h => h, subset_rfl, fun _ h => h,
      fun t ht hz a term _ _ => child t ht hz a term,
      fun t ht _ a term _ _ => (D.plan Q).child_use t ht a term, refined.2.2.1, ?_⟩
    have sameGrowth : D.uniform_forward_anchors.growthBound W = g :=
      (D.uniform_forward_anchors.growthBound_sameShape _ _ selected.sameGrowthShape).symm
    rw [sameGrowth, mul_comm η]
    exact (div_le_iff₀ η0).mp ((le_max_right _ _).trans high)
  · intro sign j
    obtain ⟨t, ht, s, band, zero, budget⟩ := gaps.before keeps before sign j
    exact ⟨t, refined.exceptAngles.transitions t ht, s, band, zero, budget, Or.inr ht⟩
  · intro sign z hz
    cases sign
    · exact (agree z (closed hz)).2.1
    · exact (agree z (closed hz)).1
  · intro z hz
    exact (agree z (closed hz)).2.2

#print axioms ScheduledReadyClasses.retained

end Hilbert16.CleanRoom.JointGrowth
