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
import Hilbert16.CleanRoom.Calculus.TerminalInheritedJoinClock
import Hilbert16.PackageProofs.ChildUpgradeTransport.Identities
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SamePathPieceValues
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SamePathReadiness
/-! # Inherited joins on the successor's working window

The successor rooms lie inside the original rooms. Every point on a
successor collar thus lies past both working cuts.
Source: `03-separation.tex:91–112,142–147,1211–1287`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.FirstLeafTargetFamilies

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

theorem leaf_terminal_old_join_decay_atWorkingCut
    {R R' : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (shift : ℝ) (successor : S.Successor shift S')
    (kept : ExpressionsKept S.family S'.family)
    (rooms : ∀ q sign j, ((S'.family.test q).geometry.room sign j).domain ⊆
      ((S.family.test q).geometry.room sign j).domain)
    {vOld vNew : ℝ} (oldClock : ClockValuesAtMost Q.far.threshold vOld)
    (newClock : ClockValuesAtMost S'.bounds.threshold vNew)
    (raw : ∀ sign j, j ≤ p → (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R'.labels)
    (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S'.evaluation q)
      (coupledFormula sign j p ell) (((S'.family.test q).geometry.room sign j).domain ∩
        (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      ClockValuesAtMost H (max vOld vNew) ∧
      ∀ q sign (j : Fin m) (hj : j < p) z,
        z ∈ ((S'.family.test q).geometry.room sign j).collar →
        H.Ready (S'.family.test q).path z.re →
        ‖(piece q sign j hj.le).jet [] z -
          (piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
            (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
          G.commonBound * Real.exp (-G.sourcePrecision * (S'.family.test q).path.joinCost j z.re) := by
  let H : RateThreshold m := ⟨Q.far.threshold.comparisons ++ S'.bounds.threshold.comparisons⟩
  refine ⟨H, ?_, clockValuesAtMost_append oldClock newClock, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨t, ht, heq⟩ := Q.far.expressions e he
      obtain ⟨s, hs, hts⟩ := kept t ht
      exact ⟨s, hs, heq.trans hts⟩
    · exact S'.bounds.threshold_expressions e he
  · intro q sign j hj z hz hr
    have hnew : (S'.family.test q).workingAnchor - R'.backstep < z.re := by
      have h := hz.1.1
      rwa [(S'.family.test q).geometry.common_start, (S'.family.test q).geometry_backstep] at h
    have hstart : (S.family.test q).geometry.commonStart < z.re := by
      rw [← (S.family.test q).geometry.common_start sign j]
      exact (rooms q sign j hz.1).1
    have hfar : Q.far.threshold.Ready (S.family.test q).path z.re :=
      (leaf_same_path_ready (successor q).1 Q.far.threshold z.re).mpr
        (fun e he => hr e (List.mem_append_left _ he))
    have hroom := Q.far.room_ready q z.re hstart hfar sign j
    have hcollar : z ∈ ((S.family.test q).geometry.room sign j).collar :=
      ((successor q).2.2.2 sign j (Q.retained_joins j hj)).2.2 z hz hroom
    have hw : (S.family.test q).InWindow G.bounds.threshold z.re :=
      ⟨by rw [← (S.family.test q).geometry_backstep]; exact hstart.le, Q.far.packet_ready q z.re hfar⟩
    have hw' : (S'.family.test q).InWindow S'.bounds.threshold z.re :=
      ⟨hnew.le, fun e he => hr e (List.mem_append_right _ he)⟩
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

#print axioms leaf_terminal_old_join_decay_atWorkingCut

end Hilbert16.CleanRoom
