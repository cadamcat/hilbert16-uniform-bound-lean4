import Hilbert16.Blueprint.Controls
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
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CentralAnalytic
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildIdentity
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildPieceRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildPieceValues
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutClockThresholds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FinitePaidIsolation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PieceEvaluation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.PieceRegularity
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.WorkingBounds
import Hilbert16.Retest.PrefixSupport
/-!
# The requested child pieces with a paid finite contribution

The actual finite child request supplies its transition, labels and
independent jets. A retained anchor clock makes the residual join
estimate valid at every ready collar point on this same family.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R R' : PacketRequest m n k b}

/-- The prescribed finite paid subset is removed from the actual join
while all other terms of the original transition remain in its residual. -/
theorem leaf_requested_paid_isolation
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) (hp : p.val + 1 < m)
    (a ε : ℝ) (hε : 0 < ε)
    (href : (leafChildRequest C (exponentCoordinates m ν) R p a ε hε).Refines R')
    (raw : ∀ sign j, j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients (exponentCoordinates m ν) j⟩) ∈ R.labels)
    (hzero : [] ∈ R.derivatives)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (hanchor : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + offset)
    (paid : Finset ℝ) (K₁ c₁ : ℝ) (hK₁ : 0 < K₁) (hc₁ : 0 < c₁)
    (H₁ : RateThreshold m)
    (hH₁ : ∀ e ∈ H₁.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1)
    (bound : ∀ q sign z, z ∈ ((S.family.test q).geometry.room sign p).collar →
      H₁.Ready (S.family.test q).path z.re → ∀ t,
      t ∈ C.tree.children sign p (prefixCoefficients (exponentCoordinates m ν) p) → t ∈ paid →
      ‖Complex.exp (((a - t : ℝ) : ℂ) * ((S.family.test q).geometry.determination sign p).scale p z) *
        ((S.evaluation q).raw sign (PacketLabel.child p
          (prefixCoefficients (exponentCoordinates m ν) p) t)).jet [] z‖ ≤
        K₁ * Real.exp (-c₁ * (S.family.test q).path.joinCost p z.re)) :
    ∃ (ht : ∀ sign, leafChildTransition (exponentCoordinates m ν) sign p a ∈ R'.transitions)
      (piece : ∀ q sign (j : Fin m), j ≤ (⟨p.val + 1, hp⟩ : Fin m) →
        FormulaEvaluation (S.evaluation q)
          (coupledFormula sign j ⟨p.val + 1, hp⟩ (Function.update (exponentCoordinates m ν) p a))
          (((S.family.test q).geometry.room sign j).domain ∩
          (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) p a) j⟩))
      (K c : ℝ) (H : RateThreshold m),
      0 < K ∧ 0 < c ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ S.family.threshold.comparisons, e.1 = t.1) ∧
      (∀ q sign j (hj : j ≤ (⟨p.val + 1, hp⟩ : Fin m)),
        ContDiffOn ℝ 1 ((piece q sign j hj).jet [])
          (((S.family.test q).geometry.room sign j).domain ∩
          (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) p a) j⟩)) ∧
      (∀ q sign, AnalyticOnNhd ℂ
        ((piece q sign C.firstBand (by have := C.firstBand_zero; change C.firstBand.val ≤ p.val + 1; omega)).jet [])
        (((S.family.test q).geometry.room sign C.firstBand).domain ∩
          (S.evaluation q).domain sign ⟨C.firstBand.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) p a) C.firstBand⟩)) ∧
      ∀ q sign z, z ∈ ((S.family.test q).geometry.room sign p).collar →
        H.Ready (S.family.test q).path z.re →
        ‖(piece q sign p (by change p.val ≤ p.val + 1; omega)).jet [] z -
          (piece q sign ⟨p.val + 1, hp⟩ le_rfl).jet [] z -
          leafChildTransitionSum (S.evaluation q) ν sign p a
            (((S.bounds.transition (leafChildTransition (exponentCoordinates m ν) sign p a)
              (ht sign)).truncation.terms.filter (· < a)) \ paid) z‖ ≤
          K * Real.exp (-c * (S.family.test q).path.joinCost p z.re) := by
  classical
  have ht : ∀ sign, leafChildTransition (exponentCoordinates m ν) sign p a ∈ R'.transitions :=
    fun sign => href.2.2.2.2.2.2.1 _ (leafChildRequest_contains C (exponentCoordinates m ν) R p a ε hε sign).2.2
  have hlow : ∀ q, S.controls.epsilon p ≤ (S.family.test q).geometry.epsilon p := by
    intro q; rw [S.controls.epsilon_fixed]
  obtain ⟨K, c, hK, hc, Hpaid, hHpaid, hisolation⟩ :=
    leaf_child_collar_paid_isolation_finite S.bounds.toUniformPacketBounds ν p hp a ht
      (fun sign => href.1 (leafChildRequest_contains C (exponentCoordinates m ν) R p a ε hε sign).1)
      (fun sign t ht' => href.1 (leafChildRequest_window_labels C (exponentCoordinates m ν) R p a ε hε sign ht'))
      (href.2.2.1 hzero) (S.controls.epsilon p) (S.controls.epsilon_positive p) hlow
      paid (fun _ => K₁) (fun _ => c₁) (fun _ => H₁)
      (fun _ _ => hK₁) (fun _ _ => hc₁) (fun _ _ => hH₁) (by
        intro t hpaid q sign z hz hr ht'
        have hchild := ((S.bounds.transition (leafChildTransition (exponentCoordinates m ν) sign p a)
          (ht sign)).truncation.exact_terms t).mp (Finset.mem_filter.mp ht').1
        exact bound q sign z hz hr.2 t hchild.1 hpaid)
  obtain ⟨B, _, hready⟩ := leaf_bounds_above_working_anchor S.bounds Hpaid hHpaid offset hanchor clock
  let H := B.threshold
  have hle : p ≤ (⟨p.val + 1, hp⟩ : Fin m) := by change p.val ≤ p.val + 1; omega
  have hroot : C.firstBand ≤ (⟨p.val + 1, hp⟩ : Fin m) := by
    have := C.firstBand_zero; change C.firstBand.val ≤ p.val + 1; omega
  have hlabels := leaf_child_request_raw_labels C ν R p hp a ε hε href raw
  let piece := fun q sign j (hj : j ≤ (⟨p.val + 1, hp⟩ : Fin m)) =>
    leafCoupledPieceEvaluation (S.evaluation q) sign j ⟨p.val + 1, hp⟩
      (Function.update (exponentCoordinates m ν) p a) (hlabels sign j hj)
  refine ⟨ht, piece, K, c, H, hK, hc, ?_, ?_, ?_, ?_⟩
  · exact B.threshold_expressions
  · intro q sign j hj
    exact leaf_coupled_piece_contDiffOn (S.evaluation q) sign j _ _ (piece q sign j hj)
  · intro q sign
    exact leaf_coupled_central_analytic (S.evaluation q) sign _ _ (piece q sign C.firstBand hroot)
  · intro q sign z hz hr
    have h := hready q z.re hr
    have hm := Hilbert16.PackageProofs.FirstLeafProbeFamilies.probe_join_membership
      B.toUniformPacketBounds (Function.update (exponentCoordinates m ν) p a) q sign p
      ⟨p.val + 1, hp⟩ rfl (hlabels sign p hle) (hlabels sign _ le_rfl) hz
      ⟨(sub_le_self _ R'.backstep_nonnegative).trans h.2.2, hr⟩
    rw [leaf_child_piece_join_identity (S.evaluation q) sign p hp (exponentCoordinates m ν) a
      (piece q sign p hle) (piece q sign ⟨p.val + 1, hp⟩ le_rfl) z hz hm]
    exact hisolation q sign z hz h.2.2 h.2.1

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
