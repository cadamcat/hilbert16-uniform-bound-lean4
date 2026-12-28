import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstChild
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeFirstFromIsolation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeNextRequest
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootRequest
/-!
# The next finite request after the first selected child

The least first child either precedes the selected exponent, leaving its
zero-subtree upgrade to be passed, or equals the selected exponent. In
the latter case the same certified family and its complete control
supply the next regular pieces with exact request normalizations.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual first-child producer supplies a complete first control,
then advances its finite request whenever its child is already selected. -/
theorem first_leaf_native_second_request (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Hilbert16.Retest.FlagExponent m)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    (hp : C.firstBand.val + 1 < m)
    (raw : ∀ sign j, j ≤ C.firstBand →
      (sign, ⟨j.castSucc, prefixCoefficients (exponentCoordinates m ν) j⟩) ∈ R.labels)
    (joins : ∀ j ∈ R.retainedJoins, j < C.firstBand) (hzero : [] ∈ R.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives)
    (hwindow : 2 ≤ R.collarWindowConstant)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (M : ℝ) (offset : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (ε : ℝ) (hε : 0 < ε) :
    let a₀ := leafFirstChild C ν C.firstBand
    let p₁ : Fin m := ⟨C.firstBand.val + 1, hp⟩
    ∃ (R₁ : PacketRequest m n k b) (shift₁ : ℝ)
      (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
      (G₁ : CoupledFamily S₁.family S₁.evaluation p₁
        (Function.update (exponentCoordinates m ν) C.firstBand a₀))
      (Q₁ : CoupledQuantitativeControl G₁) (P₁ : SelectedCoupledFamily D.pathSupply G₁),
      0 ≤ shift₁ ∧ LaterRequestExtension R R₁ ∧ S.Successor shift₁ S₁ ∧ S₁.Exact ∧ S₁.StartFloor ∧
      D.uniform_forward_anchors.certified R₁ S₁ ∧ ExpressionsKept S.family S₁.family ∧
      (∀ q, (S₁.family.test q).workingAnchor ≤ (S₁.family.test q).path.anchor + (M + shift₁)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R₁ ∧
      Q₁.far.threshold = G₁.bounds.threshold ∧
      (∀ q, (P₁.selected q).history = S₁.history q) ∧
      (a₀ < exponentCoordinates m ν C.firstBand ∨
        (a₀ = exponentCoordinates m ν C.firstBand ∧
          ∀ (hp₂ : p₁.val + 1 < m) (δ : ℝ) (hδ : 0 < δ),
    let a₂ := leafFirstChild C ν p₁
    ∃ (R₂ : PacketRequest m n k b) (shift₂ : ℝ)
      (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
      (piece₂ : ∀ q sign (j : Fin m), j ≤ (⟨p₁.val + 1, hp₂⟩ : Fin m) →
        FormulaEvaluation (S₂.evaluation q)
          (coupledFormula sign j ⟨p₁.val + 1, hp₂⟩ (Function.update (exponentCoordinates m ν) p₁ a₂))
          (((S₂.family.test q).geometry.room sign j).domain ∩
          (S₂.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) p₁ a₂) j⟩))
      (B₂ : DifferentiatedPacketBounds S₂.family S₂.evaluation) (K₂ c₂ : ℝ),
      0 ≤ shift₂ ∧ (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ a₂ δ hδ).Refines R₂ ∧
      LaterRequestExtension R₁ R₂ ∧ R₂.retainedJoins = insert p₁ R₁.retainedJoins ∧
      S₂.Exact ∧ S₂.StartFloor ∧ S₁.Successor shift₂ S₂ ∧
      ExpressionsKept S₁.family S₂.family ∧
      (∃ t ∈ S₂.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S₂.family ∧ D.uniform_forward_anchors.certified R₂ S₂ ∧
      S₂.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ a₂ δ hδ)
        D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S₂.family.test q).workingAnchor ≤ (S₂.family.test q).path.anchor + ((M + shift₁) + shift₂)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R₂ ∧
      0 < K₂ ∧ 0 < c₂ ∧
      B₂.constant = S₂.bounds.constant ∧
      (∀ q u, B₂.threshold.Ready (S₂.family.test q).path u →
        S₂.bounds.threshold.Ready (S₂.family.test q).path u ∧
          (S₂.family.test q).workingAnchor ≤ u) ∧
      (∀ q sign j (hj : j ≤ (⟨p₁.val + 1, hp₂⟩ : Fin m)),
        ContDiffOn ℝ 1 ((piece₂ q sign j hj).jet [])
          (((S₂.family.test q).geometry.room sign j).domain ∩
          (S₂.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) p₁ a₂) j⟩)) ∧
      (∀ q sign (hroot : C.firstBand ≤ (⟨p₁.val + 1, hp₂⟩ : Fin m)),
        AnalyticOnNhd ℂ ((piece₂ q sign C.firstBand hroot).jet [])
          (((S₂.family.test q).geometry.room sign C.firstBand).domain ∩
          (S₂.evaluation q).domain sign ⟨C.firstBand.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) p₁ a₂) C.firstBand⟩)) ∧
      (∀ e ∈ B₂.threshold.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
      (∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign p₁).collar →
        B₂.threshold.Ready (S₂.family.test q).path z.re →
        ‖(piece₂ q sign p₁ (by change p₁.val ≤ p₁.val + 1; omega)).jet [] z -
          (piece₂ q sign ⟨p₁.val + 1, hp₂⟩ le_rfl).jet [] z‖ ≤
          K₂ * Real.exp (-c₂ * (S₂.family.test q).path.joinCost p₁ z.re) ) ∧
      (∀ sign j, j ≤ (⟨p₁.val + 1, hp₂⟩ : Fin m) →
        (sign, ⟨j.castSucc, prefixCoefficients
          (Function.update (exponentCoordinates m ν) p₁ a₂) j⟩) ∈ R₂.labels) ∧
      (∀ j, j < (⟨p₁.val + 1, hp₂⟩ : Fin m) → j ∈ R₂.retainedJoins) ∧
      (∀ j : Fin m, j ≤ (⟨p₁.val + 1, hp₂⟩ : Fin m) → ∃ rs : List (NormalizationRequest m),
        (∀ r ∈ rs, r ∈ R₂.normalizations ∧ r.band = j) ∧
        ∀ l, (rs.map (fun r => r.exponent l)).sum =
          if j ≤ l ∧ l < (⟨p₁.val + 1, hp₂⟩ : Fin m)
            then Function.update (exponentCoordinates m ν) p₁ a₂ l else 0) ∧
      [] ∈ R₂.derivatives ∧
      (∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R₂.derivatives) ∧
      Hilbert16.RootTargets.leadingSideWeight F ≤ R₂.minimumSideWeight ∧
      2 ≤ R₂.taylorOrder ∧ 2 ≤ R₂.collarWindowConstant )) := by
  classical
  dsimp only
  obtain ⟨R₁, shift₁, S₁, G₁, Q₁, P₁, hshift, href, hext, hjoins, hexact,
      hfloor, hrel, hexpr, hclock, hphase, hcert, hgrowth, hoffset, hitems,
      hconstant, hfar, hP, hloss, hsource⟩ :=
    first_leaf_native_first_control_from_isolation C D ν S certified hp raw joins hzero hfirst hwindow
      items M offset ε hε
  refine ⟨R₁, shift₁, S₁, G₁, Q₁, P₁, hshift, hext, hrel, hexact, hfloor, hcert,
    hexpr, hoffset, hitems, hfar, fun q => (hP q).1, ?_⟩
  · by_cases hstrict : leafFirstChild C ν C.firstBand < exponentCoordinates m ν C.firstBand
    · exact Or.inl hstrict
    · have hselected : leafFirstChild C ν C.firstBand = exponentCoordinates m ν C.firstBand :=
        le_antisymm (leafFirstChild_le_selected C ν C.firstBand) (le_of_not_gt hstrict)
      refine Or.inr ⟨hselected, ?_⟩
      intro hp₂ δ hδ
      have hell : Function.update (exponentCoordinates m ν) C.firstBand
          (leafFirstChild C ν C.firstBand) = exponentCoordinates m ν := by
        rw [hselected]
        simp
      obtain ⟨G, ⟨Q⟩⟩ : ∃ G : CoupledFamily S₁.family S₁.evaluation
          ⟨C.firstBand.val + 1, hp⟩ (exponentCoordinates m ν), Nonempty (CoupledQuantitativeControl G) := by
        rw [← hell]
        exact ⟨G₁, ⟨Q₁⟩⟩
      have hnextjoins : ∀ j ∈ R₁.retainedJoins, j < (⟨C.firstBand.val + 1, hp⟩ : Fin m) := by
        intro j hj
        rw [hjoins] at hj
        have hr : C.firstBand < (⟨C.firstBand.val + 1, hp⟩ : Fin m) := by
          change C.firstBand.val < C.firstBand.val + 1
          omega
        rcases Finset.mem_insert.mp hj with hj | hj
        · exact hj ▸ hr
        · exact (joins j hj).trans hr
      exact first_leaf_native_next_request C D ν S₁ hcert ⟨C.firstBand.val + 1, hp⟩ hp₂
        (Nat.succ_pos _) G Q hnextjoins hitems (M + shift₁) hoffset δ hδ

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
