import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Joint frame estimates of a tuple of members of an estimated tuple

Source: 03-separation.tex:149–204; 04-calculus.tex:95–127.
-/

noncomputable section

namespace Hilbert16.Blueprint

/- Proof sketch. Prove it first for `Y := fun e => Z (pick e)`: `B.reindex pick` (FrameInputs.lean:197; same
threshold, columns and numerical cross-loss events) gives every field but the seeds, and the seeds enter only through `same_lifts`:
`(B.evaluation (pick e) i).lift = (seed (pick e) i).lift` (`B.same_lifts`) `= (seed' e i).lift` (`hlift`);
`good_evaluation` is `trivial`, `growthBound e := B.growthBound (pick e)`. Then reduce the general case to it:
`funext hY : Y = fun e => Z (pick e)`, and generalize `seed'` and `hlift` over that equality (`subst`).
Source: 03-separation.tex:149–204; 04-calculus.tex:95–127. -/
/-- **Joint estimates of chosen members.** Joint frame estimates of a tuple give joint frame estimates of every tuple
whose members are members of it (repetitions allowed), from any seeds with the same lifts, with the members' growth
constants, the re-evaluations being the members' own (the same cutoff branches).
Source: 03-separation.tex:149–204; 04-calculus.tex:95–127. -/
theorem FrameEstimates.transport_with_threshold {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {u : ℕ} {Z : Fin u → FrameAtom C}
    {seed : ∀ x i, PacketEvaluation (Z x).core (T.test i)}
    {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (x : Fin u),
      PacketEvaluation (Z x).core T → Prop}
    (B : FrameEstimates T u Z seed Good) {t : ℕ} (Y : Fin t → FrameAtom C) (pick : Fin t → Fin u)
    (hY : ∀ e, Y e = Z (pick e)) (seed' : ∀ e i, PacketEvaluation (Y e).core (T.test i))
    (hlift : ∀ e i sign j, (seed' e i).lift sign j = (seed (pick e) i).lift sign j) :
    ∃ B' : FrameEstimates T t Y seed' (fun _ _ _ _ => True),
      (∀ e, B'.growthBound e = B.growthBound (pick e)) ∧
      B'.commonThreshold = B.commonThreshold ∧
      (∀ e i, HEq (B'.evaluation e i) (B.evaluation (pick e) i)) ∧
        ∀ e i, HEq (fun c => ((B'.evaluation e i).cutoff c).lift)
          (fun c => ((B.evaluation (pick e) i).cutoff c).lift) := by
  have hTuple : Y = fun e => Z (pick e) := funext hY
  subst Y
  let B₀ := B.reindex pick
  refine ⟨{
    evaluation := B₀.evaluation
    same_lifts := ?_
    good_evaluation := by intro e i; trivial
    growthBound := B₀.growthBound
    growth := B₀.growth
    bounds := B₀.bounds
    commonThreshold := B₀.commonThreshold
    common_threshold_expressions := B₀.common_threshold_expressions
    common_comparisons_diverge := B₀.common_comparisons_diverge
    bounds_ready := B₀.bounds_ready
    crossJoinWeight := B₀.crossJoinWeight
    crossJoinWeight_nonnegative := B₀.crossJoinWeight_nonnegative
    cross_loss := B₀.cross_loss
    cross_join_room := B₀.cross_join_room
    common_join_room := B₀.common_join_room
    common_safe_columns := B₀.common_safe_columns
  }, ?_, rfl, fun _ _ => HEq.rfl, ?_⟩
  · intro e i sign j
    calc
      (B₀.evaluation e i).lift sign j = (seed (pick e) i).lift sign j :=
        B₀.same_lifts e i sign j
      _ = (seed' e i).lift sign j := (hlift e i sign j).symm
  · intro e
    rfl
  · intro e i
    exact HEq.rfl

/-- Transport the estimates, growth constants and cutoff branches of the
selected members. Source: 03-separation.tex:149–204; 04-calculus.tex:95–127. -/
theorem FrameEstimates.transport {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {u : ℕ} {Z : Fin u → FrameAtom C}
    {seed : ∀ x i, PacketEvaluation (Z x).core (T.test i)}
    {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (x : Fin u),
      PacketEvaluation (Z x).core T → Prop}
    (B : FrameEstimates T u Z seed Good) {t : ℕ} (Y : Fin t → FrameAtom C) (pick : Fin t → Fin u)
    (hY : ∀ e, Y e = Z (pick e)) (seed' : ∀ e i, PacketEvaluation (Y e).core (T.test i))
    (hlift : ∀ e i sign j, (seed' e i).lift sign j = (seed (pick e) i).lift sign j) :
    ∃ B' : FrameEstimates T t Y seed' (fun _ _ _ _ => True),
      (∀ e, B'.growthBound e = B.growthBound (pick e)) ∧
        ∀ e i, HEq (fun c => ((B'.evaluation e i).cutoff c).lift)
          (fun c => ((B.evaluation (pick e) i).cutoff c).lift) := by
  obtain ⟨selected, growth, _, _, cutoffs⟩ := B.transport_with_threshold Y pick hY seed' hlift
  exact ⟨selected, growth, cutoffs⟩

#print axioms FrameEstimates.transport_with_threshold

end Hilbert16.Blueprint
