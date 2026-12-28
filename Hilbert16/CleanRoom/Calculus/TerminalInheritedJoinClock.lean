import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.PackageProofs.ChildUpgradeTransport.Identities
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SamePathPieceValues
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SamePathReadiness
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalOldJoinDecay
import Hilbert16.Separation.UniformFamilies
/-! # The inherited join differences with an explicit clock allowance

A terminal successor keeps the values on an inherited join. The only new
clock comparison needed for this transport is the distance from the old
working anchor which puts the point in both packet windows.
Source: `03-separation.tex:91–147,270–294,1065–1136,1335–1394`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
  Hilbert16.PackageProofs.FirstLeafTargetFamilies
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Old and new cutoff clocks and an explicit allowance for the successor shift
give one clock bound for the inherited join estimates. -/
theorem leaf_terminal_old_join_decay_clockWithin
    {R R' : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (shift : ℝ) (successor : S.Successor shift S')
    (kept : ExpressionsKept S.family S'.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    {vOld vNew : ℝ} (oldClock : ClockValuesAtMost Q.far.threshold vOld)
    (newClock : ClockValuesAtMost S'.bounds.threshold vNew)
    (raw : ∀ sign j, j ≤ p → (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R'.labels)
    (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S'.evaluation q)
      (coupledFormula sign j p ell) (((S'.family.test q).geometry.room sign j).domain ∩
        (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      ClockValuesAtMost H (max (max vOld (offset + max 1 shift)) vNew) ∧
      ∀ q sign (j : Fin m) (hj : j < p) z,
        z ∈ ((S'.family.test q).geometry.room sign j).collar →
        H.Ready (S'.family.test q).path z.re →
        ‖(piece q sign j hj.le).jet [] z -
          (piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
            (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
          G.commonBound * Real.exp (-G.sourcePrecision * (S'.family.test q).path.joinCost j z.re) := by
  let Hclock : RateThreshold m := ⟨[(RateExpression.sinceAnchor, offset + max 1 shift)]⟩
  have hHclock : familyGate S.family Hclock := by
    intro e he
    have eq : e = (RateExpression.sinceAnchor, offset + max 1 shift) := List.mem_singleton.mp he
    obtain ⟨t, ht, htEq⟩ := clock
    exact ⟨t, ht, by rw [eq]; exact htEq.symm⟩
  have hafter i u (ready : Hclock.Ready (S.family.test i).path u) :
      (S.family.test i).workingAnchor + max 1 shift ≤ u := by
    have clockReady := ready (RateExpression.sinceAnchor, offset + max 1 shift) (by simp [Hclock])
    change offset + max 1 shift ≤ u - (S.family.test i).path.anchor at clockReady
    linarith [anchor i]
  have cutClock : ClockValuesAtMost Hclock (offset + max 1 shift) := by
    intro e he _
    have eq : e = (RateExpression.sinceAnchor, offset + max 1 shift) := List.mem_singleton.mp he
    rw [eq]
  let H : RateThreshold m := ⟨Q.far.threshold.comparisons ++ Hclock.comparisons⟩
  have allowed : ∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    exact (List.mem_append.mp he).elim (Q.far.expressions e) (hHclock e)
  let H' : RateThreshold m := ⟨H.comparisons ++ S'.bounds.threshold.comparisons⟩
  refine ⟨H', ?_, clockValuesAtMost_append (clockValuesAtMost_append oldClock cutClock) newClock, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨t, ht, heq⟩ := allowed e he
      obtain ⟨s, hs, hts⟩ := kept t ht
      exact ⟨s, hs, heq.trans hts⟩
    · exact S'.bounds.threshold_expressions e he
  · intro q sign j hj z hz hr
    have hparent := (leaf_same_path_ready (successor q).1 H z.re).mpr
      (fun e he => hr e (List.mem_append_left _ he))
    have hfar : Q.far.threshold.Ready (S.family.test q).path z.re :=
      fun e he => hparent e (List.mem_append_left _ he)
    have hclock : Hclock.Ready (S.family.test q).path z.re :=
      fun e he => hparent e (List.mem_append_right _ he)
    have hstart : (S.family.test q).geometry.commonStart < z.re := by
      rw [(S.family.test q).geometry_backstep]
      have hback := R.backstep_nonnegative
      have htime := hafter q z.re hclock
      linarith [le_max_left (1 : ℝ) shift]
    have hroom := Q.far.room_ready q z.re hstart hfar sign j
    have hcollar : z ∈ ((S.family.test q).geometry.room sign j).collar :=
      ((successor q).2.2.2 sign j (Q.retained_joins j hj)).2.2 z hz hroom
    have htime := hafter q z.re hclock
    have hw : (S.family.test q).InWindow G.bounds.threshold z.re :=
      ⟨by linarith [R.backstep_nonnegative, le_max_left (1 : ℝ) shift],
        Q.far.packet_ready q z.re hfar⟩
    have hw' : (S'.family.test q).InWindow S'.bounds.threshold z.re :=
      ⟨by linarith [(successor q).2.1, R'.backstep_nonnegative, le_max_right (1 : ℝ) shift],
        fun e he => hr e (List.mem_append_right _ he)⟩
    let jnext : Fin m := ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
    have hjnext : jnext ≤ p := Nat.succ_le_of_lt hj
    have old := Hilbert16.PackageProofs.FirstLeafProbeFamilies.probe_join_membership G.bounds.toUniformPacketBounds ell q sign j jnext rfl
      (Q.raw_labels sign j hj.le) (Q.raw_labels sign jnext hjnext) hcollar hw
    have new := Hilbert16.PackageProofs.FirstLeafProbeFamilies.probe_join_membership S'.bounds.toUniformPacketBounds
      ell q sign j jnext rfl
      (raw sign j hj.le) (raw sign jnext hjnext) hz hw'
    rw [leaf_same_path_piece_value (S.evaluation q) (S'.evaluation q)
      (successor q).1 (successor q).2.2.1 sign j p ell
      ((G.packet q sign).piece j hj.le) (piece q sign j hj.le) z old.1 new.1,
      leaf_same_path_piece_value (S.evaluation q) (S'.evaluation q)
      (successor q).1 (successor q).2.2.1 sign jnext p ell
      ((G.packet q sign).piece jnext hjnext) (piece q sign jnext hjnext) z old.2 new.2]
    have bound := (G.packet q sign).join_error j hj z hcollar hw
    have hcost : 0 ≤ (S.family.test q).path.joinCost j z.re :=
      div_nonneg (Real.exp_pos _).le
        ((S.family.test q).geometry.rates_positive sign j z.re hroom).le
    apply bound.trans
    have hcostEq := Hilbert16.PackageProofs.ChildUpgradeTransport.samePacketPath_joinCost_eq
      (S.family.test q) (S'.family.test q) (successor q).1 j z.re
    rw [← hcostEq]
    apply mul_le_mul (G.join_constant q sign) _ (Real.exp_pos _).le G.commonBound_positive.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (G.join_precision q sign)) hcost)

#print axioms leaf_terminal_old_join_decay_clockWithin

end Hilbert16.CleanRoom
