import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PieceEvaluation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SuccessorOldJoinIdentity
/-!
# Constructing the actual successor pieces for every old join

The old requested labels survive the coordinate update. The same given
successor therefore supplies actual formula evaluations throughout its old
band rooms and their exact identities on one common ready collar.
Source: 03-separation.tex:270–294,1065–1116,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The finite child refinement constructs every actual old-band piece;
there is no supplied formula family or common-domain premise. -/
theorem leaf_prepared_successor_old_join_identity
    {R R' : PacketRequest m n k b} {p : Fin m} {ell : Space m} {a : ℝ}
    (hp : p.val + 1 < m)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    (G : CoupledFamily S.family S.evaluation p ell) (Q : CoupledQuantitativeControl G)
    (ε : ℝ) (hε : 0 < ε)
    (href : (leafChildRequest C ell R p a ε hε).Refines R')
    (shift : ℝ) (successor : S.Successor shift S')
    (kept : ExpressionsKept S.family S'.family)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset) :
    ∃ (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S'.evaluation q)
      (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update ell p a))
        (((S'.family.test q).geometry.room sign j).domain ∩
          (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)),
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign (j j' : Fin m) (hj : j < p) (hj' : j' ≤ p), j'.val = j.val + 1 →
        ∀ z, z ∈ ((S'.family.test q).geometry.room sign j).collar →
          H.Ready (S'.family.test q).path z.re →
          z ∈ ((S.family.test q).geometry.room sign j).collar ∧
          (piece q sign j hj.le).jet [] z - (piece q sign j' hj').jet [] z =
            (((G.packet q sign).piece j hj.le).jet [] z -
              ((G.packet q sign).piece j' hj').jet [] z) *
              Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z) +
            ((G.packet q sign).piece j' hj').jet [] z *
              (Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j).scale p z) -
                Complex.exp ((a : ℂ) * ((S'.family.test q).geometry.determination sign j').scale p z)) := by
  have raw sign j (hj : j ≤ p) :
      (sign, ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩) ∈ R'.labels := by
    rw [leaf_prefix_update_before ell p a j hj]
    exact href.1 (Finset.mem_union_left _ (Q.raw_labels sign j hj))
  let piece := fun q sign j (hj : j ≤ p) => leafCoupledPieceEvaluation
    (S'.evaluation q) sign j ⟨p.val + 1, hp⟩ (Function.update ell p a) (raw sign j hj)
  obtain ⟨H, hH, h⟩ :=
    leaf_successor_old_join_identity hp S S' G Q shift successor kept clock offset anchor raw piece
  exact ⟨piece, H, hH, fun q sign j j' hj hj' hstep z hz hr =>
    (h q sign j j' hj hj' hstep z hz hr).2⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
