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
import Hilbert16.PackageProofs.ChildUpgradeTransport.Identities
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.OldJoinQuantitativeBounds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.SamePathReadiness
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.WorkingBounds
import Hilbert16.PackageProofs.TerminalIsolation.PieceTransport
/-!
# Common inherited joins at the same terminal level

The original coupled error transfers to every retained successor collar.
One finite threshold passes all parent working anchors and preserves the
original common prefactor and precision.
Source: 03-separation.tex:91–112,270–294,1118–1150,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The same finite coupling on a certified successor inherits all the
parent's joins with one threshold, before any member or collar point varies. -/
theorem probe_terminal_join_transport
    {R R' : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (shift : ℝ) (nonnegative : 0 ≤ shift) (successor : S.Successor shift S')
    (kept : ExpressionsKept S.family S'.family)
    (clock : ∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q,
      (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + offset)
    (raw : ∀ sign j, j ≤ p → (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R'.labels)
    (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S'.evaluation q)
      (coupledFormula sign j p ell) (((S'.family.test q).geometry.room sign j).domain ∩
        (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign j (hj : j < p) z,
        z ∈ ((S'.family.test q).geometry.room sign j).collar →
        H.Ready (S'.family.test q).path z.re →
        ‖(piece q sign j hj.le).jet [] z -
          (piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
            (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
          G.commonBound * Real.exp (-G.sourcePrecision * (S'.family.test q).path.joinCost j z.re) := by
  have gate : ∀ e ∈ Q.far.threshold.comparisons,
      ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1 := by
    intro e he
    obtain ⟨t, ht, het⟩ := Q.far.expressions e he
    obtain ⟨s, hs, hts⟩ := kept t ht
    exact ⟨s, hs, het.trans hts⟩
  obtain ⟨B, _, ready⟩ :=
    probe_bounds_above_working_anchor S'.bounds Q.far.threshold gate offset anchor clock
  refine ⟨B.threshold, B.threshold_expressions, ?_⟩
  intro q sign j hj z hz hr
  have hfar := (probe_same_path_ready (successor q).1 Q.far.threshold z.re).mpr
    (ready q z.re hr).2.1
  have parentAnchor : (S.family.test q).workingAnchor ≤ z.re := by
    have h := (ready q z.re hr).2.2
    rw [(successor q).2.1] at h
    linarith
  have parentRoom : ((S.family.test q).geometry.room sign j).start < z.re := by
    rw [(S.family.test q).geometry.common_start, (S.family.test q).geometry_backstep]
    linarith [R.backstep_positive]
  have parentCollar : z ∈ ((S.family.test q).geometry.room sign j).collar :=
    ((successor q).2.2.2 sign j (Q.retained_joins j hj)).2.2 z hz parentRoom
  let jnext : Fin m := ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
  have hjnext : jnext ≤ p := Nat.succ_le_of_lt hj
  have hw : (S.family.test q).InWindow G.bounds.threshold z.re :=
    ⟨(sub_le_self _ R.backstep_nonnegative).trans parentAnchor, Q.far.packet_ready q z.re hfar⟩
  have hw' : (S'.family.test q).InWindow B.threshold z.re :=
    ⟨(sub_le_self _ R'.backstep_nonnegative).trans (ready q z.re hr).2.2, hr⟩
  have hparent := probe_join_membership G.bounds.toUniformPacketBounds ell q sign j jnext rfl
    (Q.raw_labels sign j hj.le) (Q.raw_labels sign jnext hjnext) parentCollar hw
  have hnew := probe_join_membership B.toUniformPacketBounds ell q sign j jnext rfl
    (raw sign j hj.le) (raw sign jnext hjnext) hz hw'
  have left := Hilbert16.PackageProofs.TerminalIsolation.samePath_piece_jet_eq
    (successor q).1 (successor q).2.2.1 sign j p ell
    ((G.packet q sign).piece j hj.le) (piece q sign j hj.le) hparent.1 hnew.1
  have right := Hilbert16.PackageProofs.TerminalIsolation.samePath_piece_jet_eq
    (successor q).1 (successor q).2.2.1 sign jnext p ell
    ((G.packet q sign).piece jnext hjnext) (piece q sign jnext hjnext) hparent.2 hnew.2
  have cost := Hilbert16.PackageProofs.ChildUpgradeTransport.samePacketPath_joinCost_eq
    (S.family.test q) (S'.family.test q) (successor q).1 j z.re
  have bound := probe_coupled_join_error_uniform G q sign j jnext hj hjnext rfl
    parentCollar hw
  rw [left, right, cost] at bound
  exact bound

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
