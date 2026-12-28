import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildPieceRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildPieceValues
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstChild
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeFirstChild
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PieceEvaluation
import Hilbert16.Retest.PrefixSupport
/-!
# Actual new pieces at the first finite child

The original parent labels and finite child demand construct all the new
coupled band pieces on the same certified successor family. Their new
join has one positive precision and one threshold for every member and
both sides, with no earlier-subtree upgrade input.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original native first-child supplier produces the actual pieces
and their common new-join error on its own exact successor family. -/
theorem first_leaf_native_first_child_pieces (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Hilbert16.Retest.FlagExponent m)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    (p : Fin m) (hp : p.val + 1 < m)
    (raw : ∀ sign j, j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients (exponentCoordinates m ν) j⟩) ∈ R.labels)
    (joins : ∀ j ∈ R.retainedJoins, j < p) (hzero : [] ∈ R.derivatives)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (M : ℝ) (offset : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (ε : ℝ) (hε : 0 < ε) :
    let a := leafFirstChild C ν p
    ∃ (R' : PacketRequest m n k b) (shift : ℝ)
      (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
      (piece : ∀ q sign (j : Fin m), j ≤ (⟨p.val + 1, hp⟩ : Fin m) →
        FormulaEvaluation (S'.evaluation q)
          (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update (exponentCoordinates m ν) p a))
          (((S'.family.test q).geometry.room sign j).domain ∩
          (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) p a) j⟩))
      (K c : ℝ) (H : RateThreshold m),
      0 ≤ shift ∧ (leafChildRequest C (exponentCoordinates m ν) R p a ε hε).Refines R' ∧
      LaterRequestExtension R R' ∧ R'.retainedJoins = insert p R.retainedJoins ∧
      S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧
      ExpressionsKept S.family S'.family ∧
      (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R' S' ∧
      S'.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R p a ε hε)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + (M + shift)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R' ∧
      0 < K ∧ 0 < c ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign p).collar →
        (S'.family.test q).workingAnchor ≤ z.re → H.Ready (S'.family.test q).path z.re →
        ‖(piece q sign p (by change p.val ≤ p.val + 1; omega)).jet [] z -
          (piece q sign ⟨p.val + 1, hp⟩ le_rfl).jet [] z‖ ≤
          K * Real.exp (-c * (S'.family.test q).path.joinCost p z.re) := by
  dsimp only
  let a := leafFirstChild C ν p
  obtain ⟨R', shift, S', K, c, H, hshift, href, hext, hjoins, hexact, hfloor,
      hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems, hK, hc, hH, hisolation⟩ :=
    first_leaf_native_first_child_isolation C D ν S certified p hp joins hzero items M offset ε hε
  have hraw := leaf_child_request_raw_labels C ν R p hp a ε hε href raw
  let piece := fun q sign j (hj : j ≤ (⟨p.val + 1, hp⟩ : Fin m)) =>
    leafCoupledPieceEvaluation (S'.evaluation q) sign j ⟨p.val + 1, hp⟩
      (Function.update (exponentCoordinates m ν) p a) (hraw sign j hj)
  let H' : RateThreshold m := ⟨H.comparisons ++ S'.bounds.threshold.comparisons⟩
  refine ⟨R', shift, S', piece, K, c, H', hshift, href, hext, hjoins, hexact, hfloor,
    hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems, hK, hc,
    fun e he => (List.mem_append.mp he).elim (hH e) (S'.bounds.threshold_expressions e), ?_⟩
  intro q sign z hz hanchor hready
  have hmem := Hilbert16.PackageProofs.FirstLeafProbeFamilies.probe_join_membership S'.bounds.toUniformPacketBounds
    (Function.update (exponentCoordinates m ν) p a) q sign p ⟨p.val + 1, hp⟩ rfl
    (hraw sign p (by change p.val ≤ p.val + 1; omega)) (hraw sign _ le_rfl) hz
    ⟨(sub_le_self _ R'.backstep_nonnegative).trans hanchor,
      fun e he => hready e (List.mem_append_right _ he)⟩
  rw [leaf_child_piece_join_identity (S'.evaluation q) sign p hp (exponentCoordinates m ν) a
    (piece q sign p (by change p.val ≤ p.val + 1; omega))
    (piece q sign ⟨p.val + 1, hp⟩ le_rfl) z hz hmem]
  exact hisolation q sign z hz hanchor (fun e he => hready e (List.mem_append_left _ he))

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
