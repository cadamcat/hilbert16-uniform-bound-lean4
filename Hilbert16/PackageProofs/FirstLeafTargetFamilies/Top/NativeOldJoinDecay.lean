import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildPieceValues
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeChildFamily
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeOldJoinFamilies
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SuccessorOldJoinDecay
/-!
# Actual native child families with uniform old-join decay

The original certified successor clause constructs the family once. Its
refinement, retained joins and physical lifts then supply the actual old
pieces and common positive constants on all ready old collars, with all successor data retained.
Source: 03-separation.tex:91–112,270–294,1065–1116,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Every permitted common anchor shift supplies its actual old-join
identities without adding a formula family or earlier collection premise. -/
theorem leaf_native_old_join_decay_families (C : PacketCore Tag F n b) (D : PacketData C)
    (ell : Space m) {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    (p : Fin m) (hp : p.val + 1 < m) (a : ℝ)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (items : SelectedLeafItems C ell R)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (M : ℝ) (offset : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (R' : PacketRequest m n k b) (minShift : ℝ),
      0 ≤ minShift ∧ R'.backstep ≤ R.backstep + minShift ∧
      (leafChildRequest C ell R p a ε hε).Refines R' ∧
      LaterRequestExtension R R' ∧ OrdinaryRoomFits C R R' ∧
      R'.retainedJoins = insert p R.retainedJoins ∧ 2 ≤ R'.collarWindowConstant ∧
      SelectedLeafItems C ell R' ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧
        ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
        S'.GrowthAt (leafChildRequest C ell R p a ε hε)
          D.uniform_forward_anchors.growthBound ∧
        (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (M + shift)) ∧
        PacketLabelGrowth S'.family S'.evaluation (leafChildRequest C ell R p a ε hε)
          (D.uniform_forward_anchors.growthBound (leafChildRequest C ell R p a 1 zero_lt_one)) ∧
        (∀ q, PacketLabelGrowth (D.availability.state (S'.history q)).family
          (D.availability.state (S'.history q)).evaluation (leafChildRequest C ell R p a ε hε)
          (D.uniform_forward_anchors.growthBound (leafChildRequest C ell R p a 1 zero_lt_one))) ∧
    ∃ (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S'.evaluation q)
      (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
        (((S'.family.test q).geometry.room sign j).domain ∩
          (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)),
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      (∀ q sign (j j' : Fin m) (hj : j < p) (hj' : j' ≤ p), j'.val = j.val + 1 →
        ∀ z, z ∈ ((S'.family.test q).geometry.room sign j).collar →
          H.Ready (S'.family.test q).path z.re →
          z ∈ ((S.family.test q).geometry.room sign j).collar ∧
          (piece q sign j hj.le).jet [] z - (piece q sign j' hj').jet [] z =
            (((G.packet q sign).piece j hj.le).jet [] z -
              ((G.packet q sign).piece j' hj').jet [] z) *
              Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z) +
            ((G.packet q sign).piece j' hj').jet [] z *
              (Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z) -
                Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j').scale p z))) ∧
    ∃ (K c : ℝ) (Hdecay : RateThreshold m), 0 < K ∧ 0 < c ∧
      (∀ e ∈ Hdecay.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign (j : Fin m) (hj : j < p) z,
        z ∈ ((S'.family.test q).geometry.room sign j).collar →
        Hdecay.Ready (S'.family.test q).path z.re →
        ‖(piece q sign j hj.le).jet [] z -
          (piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
            (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z‖ ≤
          K * Real.exp (-c * (S'.family.test q).path.joinCost j z.re) := by
  obtain ⟨R', minShift, hmin, hback, href, hext, hfits, hjoins, hwindow, hitems, families⟩ :=
    leaf_native_old_join_families C D ell S certified p hp a ha G Q joins items clock M offset ε hε
  refine ⟨R', minShift, hmin, hback, href, hext, hfits, hjoins, hwindow, hitems, ?_⟩
  intro shift hshift
  obtain ⟨S', hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
      hlabel, hhistory, piece, H, hH, hidentity⟩ := families shift hshift
  obtain ⟨K, c, Hdecay, hK, hc, hHdecay, hdecay⟩ :=
    leaf_successor_old_join_decay hp S S' G Q shift hrel hexpr clock M offset (by
      intro sign j hj
      rw [leaf_prefix_update_before ell p a j hj]
      exact href.1 (Finset.mem_union_left _ (Q.raw_labels sign j hj))) piece
  exact ⟨S', hexact, hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset,
    hlabel, hhistory, piece, H, hH, hidentity, K, c, Hdecay, hK, hc, hHdecay, hdecay⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
