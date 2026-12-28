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
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutClockThresholds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SamePathReadiness
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.UpdatedPieceValues
/-!
# Exact old-join identities on one ready successor collar

The parent's clock and far threshold place every point after all original
starts. Retained joins identify its collar in the parent geometry; the
actual adjacent pieces then separate into the old error and the explicit
difference of the two new background multipliers.
Source: 03-separation.tex:270–294,1065–1116,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Every old join of the actual successor has its literal two-background
identity on the whole ready collar, at one allowed numerical threshold. -/
theorem leaf_successor_old_join_identity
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
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign (j j' : Fin m) (hj : j < p) (hj' : j' ≤ p), j'.val = j.val + 1 →
        ∀ z, z ∈ ((S'.family.test q).geometry.room sign j).collar →
          H.Ready (S'.family.test q).path z.re →
          (S.family.test q).InWindow G.bounds.threshold z.re ∧
          z ∈ ((S.family.test q).geometry.room sign j).collar ∧
          (piece q sign j hj.le).jet [] z - (piece q sign j' hj').jet [] z =
            (((G.packet q sign).piece j hj.le).jet [] z -
              ((G.packet q sign).piece j' hj').jet [] z) *
              Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z) +
            ((G.packet q sign).piece j' hj').jet [] z *
              (Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z) -
                Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j').scale p z)) := by
  obtain ⟨Hclock, hHclock, hafter⟩ := leaf_cut_clock_threshold S.family offset (max 1 shift) anchor clock
  let H : RateThreshold m := ⟨Q.far.threshold.comparisons ++ Hclock.comparisons⟩
  have allowed : ∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    exact (List.mem_append.mp he).elim (Q.far.expressions e) (hHclock e)
  let H' : RateThreshold m := ⟨H.comparisons ++ S'.bounds.threshold.comparisons⟩
  refine ⟨H', ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨t, ht, heq⟩ := allowed e he
      obtain ⟨s, hs, hts⟩ := kept t ht
      exact ⟨s, hs, heq.trans hts⟩
    · exact S'.bounds.threshold_expressions e he
  · intro q sign j j' hj hj' hstep z hz hr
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
    have old := Hilbert16.PackageProofs.FirstLeafProbeFamilies.probe_join_membership G.bounds.toUniformPacketBounds ell q sign j j' hstep
      (Q.raw_labels sign j hj.le) (Q.raw_labels sign j' hj') hcollar hw
    have new := Hilbert16.PackageProofs.FirstLeafProbeFamilies.probe_join_membership S'.bounds.toUniformPacketBounds
      (Function.update ell p a) q sign j j' hstep
      (raw sign j hj.le) (raw sign j' hj') hz hw'
    exact ⟨hw, hcollar, leaf_updated_old_join_identity (S.evaluation q) (S'.evaluation q)
      hp hj.le hj' (successor q).1 (successor q).2.2.1
      ((G.packet q sign).piece j hj.le) ((G.packet q sign).piece j' hj')
      (piece q sign j hj.le) (piece q sign j' hj') z old.1 new.1 old.2 new.2⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
