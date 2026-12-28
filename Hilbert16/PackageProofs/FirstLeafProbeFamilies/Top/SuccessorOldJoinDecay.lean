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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.JoinNormalizationBounds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.JoinSourceDecay
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.LaterScaleJoinBounds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.OldJoinEnteringLoss
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SamePathReadiness
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SuccessorOldJoinGrowth
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TwoTermJoinDecay
/-!
# Exponential errors at every old successor join

The exact two-background identity combines the old join error with the
change in the new normalization. One common small real-phase budget and
one finite threshold preserve positive exponential decay on whole collars.
Source: 03-separation.tex:270–294,1065–1116,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
open scoped BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Every actual successor inherits a common positive exponential error
bound on all its ready old collars, for arbitrary updated coordinates. -/
theorem probe_successor_old_join_decay
    {R R' : PacketRequest m n k b} {p : Fin m} {ell : Space m} {a : ℝ}
    (hp : p.val + 1 < m)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (shift : ℝ) (successor : S.Successor shift S')
    (kept : ExpressionsKept S.family S'.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (raw : ∀ sign j, j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩) ∈ R'.labels)
    (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S'.evaluation q)
      (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
        (((S'.family.test q).geometry.room sign j).domain ∩
          (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)) :
    ∃ (H : RateThreshold m) (K c : ℝ),
      (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      0 < K ∧ 0 < c ∧
      ∀ q sign (j j' : Fin m) (hj : j < p) (hj' : j' ≤ p), j'.val = j.val + 1 →
        ∀ z, z ∈ ((S'.family.test q).geometry.room sign j).collar →
          H.Ready (S'.family.test q).path z.re →
          ‖(piece q sign j hj.le).jet [] z - (piece q sign j' hj').jet [] z‖ ≤
            K * Real.exp (-c * (S'.family.test q).path.joinCost j z.re) := by
  let Cpiece := G.bounds.constant + ∑ l, |ell l|
  have hCpiece : 0 ≤ Cpiece :=
    add_nonneg G.bounds.constant_positive.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let Mpiece := 2 * Cpiece + G.bounds.constant
  have hMpiece : 0 ≤ Mpiece :=
    add_nonneg (mul_nonneg (by norm_num) hCpiece) G.bounds.constant_positive.le
  obtain ⟨η, c, hη, hc, hdecay⟩ := probe_two_term_join_decay G.commonBound
    S'.bounds.constant Mpiece |a| G.sourcePrecision (S'.bounds.joinPrecision / 2)
    G.commonBound_positive.le S'.bounds.constant_positive.le hMpiece (abs_nonneg _)
    G.sourcePrecision_positive (half_pos S'.bounds.joinPrecision_positive)
  obtain ⟨H₀, hH₀, hjoin⟩ := probe_successor_old_join_growth hp S S' G Q shift
    successor kept clock offset anchor raw piece
  obtain ⟨Hexc, hHexc, hexception⟩ := probe_entering_exceptional_small_on_collar
    S.family offset anchor clock η hη
  obtain ⟨Hpar, hHpar, hscalePar⟩ := probe_adjacent_later_scale_bound G.bounds.toUniformPacketBounds η hη
  obtain ⟨Hcur, hHcur, hscaleCur⟩ := probe_adjacent_later_scale_bound S'.bounds.toUniformPacketBounds η hη
  let H : RateThreshold m :=
    ⟨H₀.comparisons ++ (Hexc.comparisons ++ (Hpar.comparisons ++ Hcur.comparisons))⟩
  refine ⟨H, G.commonBound + |a| * S'.bounds.constant, c, ?_, ?_, hc, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨t, ht, heq⟩ := hHexc e he
        obtain ⟨s, hs, hts⟩ := kept t ht
        exact ⟨s, hs, heq.trans hts⟩
      · rcases List.mem_append.mp he with he | he
        · obtain ⟨t, ht, heq⟩ := hHpar e he
          obtain ⟨s, hs, hts⟩ := kept t ht
          exact ⟨s, hs, heq.trans hts⟩
        · exact hHcur e he
  · exact add_pos_of_pos_of_nonneg G.commonBound_positive
      (mul_nonneg (abs_nonneg _) S'.bounds.constant_positive.le)
  · intro q sign j j' hj hj' hstep z hz hr
    have hr₀ : H₀.Ready (S'.family.test q).path z.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hrExcCur : Hexc.Ready (S'.family.test q).path z.re :=
      fun e he => hr e (List.mem_append_right _ (List.mem_append_left _ he))
    have hrParCur : Hpar.Ready (S'.family.test q).path z.re :=
      fun e he => hr e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ he)))
    have hrCur : Hcur.Ready (S'.family.test q).path z.re :=
      fun e he => hr e (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he)))
    have hrExc := (probe_same_path_ready (successor q).1 Hexc z.re).mpr hrExcCur
    have hrPar := (probe_same_path_ready (successor q).1 Hpar z.re).mpr hrParCur
    obtain ⟨hparent, hidentity, hlog, herror⟩ := hjoin q sign j j' hj hj' hstep z hz hr₀
    have hjnext : j.val + 1 < m := lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt
    obtain ⟨herrPar, hscalesPar⟩ := hscalePar q sign j hjnext z hparent hrPar
    obtain ⟨herrCur, hscalesCur⟩ := hscaleCur q sign j hjnext z hz hrCur
    have hD := hexception q sign j hjnext z hparent hrExc
    have hidx : (⟨j.val + 1, hjnext⟩ : Fin m) = j' := Fin.ext hstep.symm
    cases hidx
    have hnextp : (⟨j.val + 1, hjnext⟩ : Fin m) ≤ p := Nat.succ_le_of_lt hj
    have hcost : (S.family.test q).path.joinCost j z.re =
        (S'.family.test q).path.joinCost j z.re := by
      have h := probe_same_path_rate_expression (successor q).1
        (.mul (.scale j) (.inv (.speed j))) z.re
      simpa only [RateExpression.eval, FreePath.joinCost, div_eq_mul_inv] using h
    let J := (S'.family.test q).path.joinCost j z.re
    have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
      ((S'.family.test q).geometry.rates_positive sign j z.re hz.1.1).le
    have hupper := (hscalesPar ⟨j.val + 1, hjnext⟩ le_rfl).2.1
    have hlogSmall : logPlusNorm (((G.packet q sign).piece ⟨j.val + 1, hjnext⟩ hnextp).jet [] z) ≤
        Mpiece * η * J := by
      calc
        _ ≤ Cpiece * (2 * η * (S.family.test q).path.joinCost j z.re) +
              G.bounds.constant * (η * (S.family.test q).path.joinCost j z.re) :=
          hlog.trans (add_le_add (mul_le_mul_of_nonneg_left hupper hCpiece)
            (mul_le_mul_of_nonneg_left hD G.bounds.constant_positive.le))
        _ = _ := by rw [hcost]; dsimp [Mpiece]; ring
    have hnorm := (probe_norm_le_exp_logPlusNorm
      (((G.packet q sign).piece ⟨j.val + 1, hjnext⟩ hnextp).jet [] z)).trans
        (Real.exp_le_exp.mpr hlogSmall)
    have hbase := ((S'.family.test q).geometry.later_join_cost sign j p z hj hz).trans
      (mul_le_mul_of_nonneg_right herrCur hJ)
    obtain ⟨hnonneg, hnextUpper, hscaleDiff⟩ := hscalesCur p hnextp
    obtain ⟨hmult, hmultdiff⟩ := probe_join_normalization_bounds a
      (((S'.family.test q).geometry.determination sign j).scale p z)
      (((S'.family.test q).geometry.determination sign ⟨j.val + 1, hjnext⟩).scale p z)
      η J S'.bounds.constant (S'.bounds.joinPrecision / 2) hη.le hJ
      hbase hnonneg hnextUpper hscaleDiff
    rw [hcost] at herror
    apply le_trans _ (hdecay J hJ)
    rw [hidentity]
    calc
      _ ≤ ‖((G.packet q sign).piece j hj.le).jet [] z -
            ((G.packet q sign).piece ⟨j.val + 1, hjnext⟩ hnextp).jet [] z‖ *
          ‖Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z)‖ +
        ‖((G.packet q sign).piece ⟨j.val + 1, hjnext⟩ hnextp).jet [] z‖ *
          ‖Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z) -
            Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign ⟨j.val + 1, hjnext⟩).scale p z)‖ := by
        simpa only [norm_mul] using norm_add_le
          ((((G.packet q sign).piece j hj.le).jet [] z -
            ((G.packet q sign).piece ⟨j.val + 1, hjnext⟩ hnextp).jet [] z) *
            Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z))
          (((G.packet q sign).piece ⟨j.val + 1, hjnext⟩ hnextp).jet [] z *
            (Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z) -
              Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign ⟨j.val + 1, hjnext⟩).scale p z)))
      _ ≤ _ := add_le_add
        (mul_le_mul herror hmult (norm_nonneg _)
          (mul_nonneg G.commonBound_positive.le (Real.exp_pos _).le))
        (mul_le_mul hnorm hmultdiff (norm_nonneg _) (Real.exp_pos _).le)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
