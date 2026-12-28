import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequestControls
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstChild
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeRegularPieces
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootRequest
/-!
# The next regular pieces with their exact finite request controls

At positive depth the old normalization lists and the new multiplier
remain in one common certified successor request. The same successor
supplies every actual regular piece and its common new-join estimate.
Source: 03-separation.tex:91–112,270–294,1065–1116,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The original positive-depth control supplies all next-request clauses
on the same certified successor and its actual regular pieces. -/
theorem first_leaf_native_next_request (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Hilbert16.Retest.FlagExponent m)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    (p : Fin m) (hp : p.val + 1 < m)
    (positive : 0 < p.val)
    (G : CoupledFamily S.family S.evaluation p (exponentCoordinates m ν))
    (Q : CoupledQuantitativeControl G)
    (joins : ∀ j ∈ R.retainedJoins, j < p)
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
            (S'.evaluation q).domain sign ⟨j.castSucc,
              prefixCoefficients (Function.update (exponentCoordinates m ν) p a) j⟩))
      (B' : DifferentiatedPacketBounds S'.family S'.evaluation) (K c : ℝ),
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
      B'.constant = S'.bounds.constant ∧
      (∀ q u, B'.threshold.Ready (S'.family.test q).path u →
        S'.bounds.threshold.Ready (S'.family.test q).path u ∧
          (S'.family.test q).workingAnchor ≤ u) ∧
      (∀ q sign j (hj : j ≤ (⟨p.val + 1, hp⟩ : Fin m)),
        ContDiffOn ℝ 1 ((piece q sign j hj).jet [])
          (((S'.family.test q).geometry.room sign j).domain ∩
            (S'.evaluation q).domain sign ⟨j.castSucc,
              prefixCoefficients (Function.update (exponentCoordinates m ν) p a) j⟩)) ∧
      (∀ q sign (hroot : C.firstBand ≤ (⟨p.val + 1, hp⟩ : Fin m)),
        AnalyticOnNhd ℂ ((piece q sign C.firstBand hroot).jet [])
          (((S'.family.test q).geometry.room sign C.firstBand).domain ∩
            (S'.evaluation q).domain sign ⟨C.firstBand.castSucc,
              prefixCoefficients (Function.update (exponentCoordinates m ν) p a) C.firstBand⟩)) ∧
      (∀ e ∈ B'.threshold.comparisons, ∃ t ∈ S'.family.threshold.comparisons, e.1 = t.1) ∧
      (∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign p).collar →
        B'.threshold.Ready (S'.family.test q).path z.re →
        ‖(piece q sign p (by change p.val ≤ p.val + 1; omega)).jet [] z -
          (piece q sign ⟨p.val + 1, hp⟩ le_rfl).jet [] z‖ ≤
          K * Real.exp (-c * (S'.family.test q).path.joinCost p z.re) ) ∧
      (∀ sign j, j ≤ (⟨p.val + 1, hp⟩ : Fin m) →
        (sign, ⟨j.castSucc, prefixCoefficients
          (Function.update (exponentCoordinates m ν) p a) j⟩) ∈ R'.labels) ∧
      (∀ j, j < (⟨p.val + 1, hp⟩ : Fin m) → j ∈ R'.retainedJoins) ∧
      (∀ j : Fin m, j ≤ (⟨p.val + 1, hp⟩ : Fin m) → ∃ rs : List (NormalizationRequest m),
        (∀ r ∈ rs, r ∈ R'.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum =
          if j ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m)
            then Function.update (exponentCoordinates m ν) p a l else 0) ∧
      [] ∈ R'.derivatives ∧
      (∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R'.derivatives) ∧
      Hilbert16.RootTargets.leadingSideWeight F ≤ R'.minimumSideWeight ∧
      2 ≤ R'.taylorOrder ∧ 2 ≤ R'.collarWindowConstant := by
  dsimp only
  obtain ⟨R', shift, S', piece, B', K, c, hshift, href, hext, hjoins, hexact, hfloor,
      hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems, hK, hc,
      hconstant, hready, hregular, hanalytic, hB, hjoin⟩ :=
    first_leaf_native_regular_first_pieces C D ν S certified p hp Q.raw_labels joins Q.zeroth
      items M offset ε hε
  have hrequest := leaf_child_request_controls ν p hp positive G Q _ ε hε href hext
  exact ⟨R', shift, S', piece, B', K, c, hshift, href, hext, hjoins, hexact, hfloor,
    hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems, hK, hc,
    hconstant, hready, hregular, hanalytic, hB, hjoin, hrequest⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
