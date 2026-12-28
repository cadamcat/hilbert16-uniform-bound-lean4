import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CentralAnalytic
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstChild
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeFirstPieces
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PieceRegularity
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.WorkingBounds
import Hilbert16.Retest.PrefixSupport
/-!
# Regular native first-child pieces on one usable threshold

The same certified successor supplies its actual continuously
differentiable pieces and holomorphic central piece. Strengthening its
original bounds to a single threshold passes every working anchor, so
the common new-join estimate needs only readiness for those bounds.
Source: 03-separation.tex:91–112,270–294,1065–1116,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual first-child pieces have every regularity input and a
common join bound above one strengthened original packet threshold. -/
theorem first_leaf_native_regular_first_pieces (C : PacketCore Tag F n b) (D : PacketData C)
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
      ∀ q sign z, z ∈ ((S'.family.test q).geometry.room sign p).collar →
        B'.threshold.Ready (S'.family.test q).path z.re →
        ‖(piece q sign p (by change p.val ≤ p.val + 1; omega)).jet [] z -
          (piece q sign ⟨p.val + 1, hp⟩ le_rfl).jet [] z‖ ≤
          K * Real.exp (-c * (S'.family.test q).path.joinCost p z.re) := by
  dsimp only
  obtain ⟨R', shift, S', piece, K, c, H, hshift, href, hext, hjoins, hexact, hfloor,
      hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems, hK, hc, hH, hjoin⟩ :=
    first_leaf_native_first_child_pieces C D ν S certified p hp raw joins hzero items M offset ε hε
  obtain ⟨B', hconstant, hready⟩ := leaf_bounds_above_working_anchor S'.bounds
    H hH (M + shift) hoffset hclock
  refine ⟨R', shift, S', piece, B', K, c, hshift, href, hext, hjoins, hexact, hfloor,
    hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems, hK, hc, hconstant,
    ?_, ?_, ?_, B'.threshold_expressions, ?_⟩
  · intro q u hu
    exact ⟨(hready q u hu).1, (hready q u hu).2.2⟩
  · intro q sign j hj
    exact leaf_coupled_piece_contDiffOn (S'.evaluation q) sign j ⟨p.val + 1, hp⟩
      _ (piece q sign j hj)
  · intro q sign hroot
    exact leaf_coupled_central_analytic (S'.evaluation q) sign ⟨p.val + 1, hp⟩
      _ (piece q sign C.firstBand hroot)
  · intro q sign z hz hu
    exact hjoin q sign z hz (hready q z.re hu).2.2 (hready q z.re hu).2.1

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
