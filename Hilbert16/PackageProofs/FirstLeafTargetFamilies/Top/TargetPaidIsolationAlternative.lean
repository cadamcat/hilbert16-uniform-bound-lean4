import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildIdentity
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FirstChild
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RecedingThresholds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RequestedPaidIsolation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TargetCollarPlacementAlternative
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RootTargets.RootRequest
/-!
# The first paid earlier term in the actual target join

All previous witnesses and estimates are retained on the same later
family. Its literal join defect keeps precisely the unpaid earlier sum.
Source: 03-separation.tex:1065–1116,1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The least earlier term is removed on the same target family; every
other earlier term and the full preceding alternative remain explicit. -/
theorem first_leaf_target_paid_isolation_alternative (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Hilbert16.Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    {R : PacketRequest m n k b}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (certified : D.uniform_forward_anchors.certified R S)
    (hp : C.firstBand.val + 1 < m)
    (G₀ : CoupledFamily S.family S.evaluation C.firstBand (exponentCoordinates m ν))
    (Q₀ : CoupledQuantitativeControl G₀) (P₀ : SelectedCoupledFamily D.pathSupply G₀)
    (exact₀ : S.Exact) (history₀ : ∀ i, (P₀.selected i).history = S.history i)
    (control₀ : ∀ i, (P₀.selected i).control.far.threshold = Q₀.far.threshold)
    (raw : ∀ sign j, j ≤ C.firstBand → (sign, ⟨j.castSucc, prefixCoefficients (exponentCoordinates m ν) j⟩) ∈ R.labels)
    (joins : ∀ j ∈ R.retainedJoins, j < C.firstBand) (hzero : [] ∈ R.derivatives)
    (hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives)
    (hwindow : 2 ≤ R.collarWindowConstant)
    (items : SelectedLeafItems C (exponentCoordinates m ν) R)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (M : ℝ) (offset : ∀ q, (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M)
    (ε : ℝ) (hε : 0 < ε) :
    let a₀ := leafFirstChild C ν C.firstBand
    let p₁ : Fin m := ⟨C.firstBand.val + 1, hp⟩
    ∃ (R₁ : PacketRequest m n k b) (shift₁ : ℝ) (S₁ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₁)
      (G₁ : CoupledFamily S₁.family S₁.evaluation p₁ (Function.update (exponentCoordinates m ν) C.firstBand a₀))
      (Q₁ : CoupledQuantitativeControl G₁) (P₁ : SelectedCoupledFamily D.pathSupply G₁),
      0 ≤ shift₁ ∧ LaterRequestExtension R R₁ ∧ S.Successor shift₁ S₁ ∧ S₁.Exact ∧ S₁.StartFloor ∧
      D.uniform_forward_anchors.certified R₁ S₁ ∧ ExpressionsKept S.family S₁.family ∧
      (∀ q, (S₁.family.test q).workingAnchor ≤ (S₁.family.test q).path.anchor + (M + shift₁)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R₁ ∧
      Q₁.far.threshold = G₁.bounds.threshold ∧ (∀ q, (P₁.selected q).history = S₁.history q) ∧
      ((a₀ < exponentCoordinates m ν C.firstBand ∧ ∃ source : CoupledSourceEnvelope G₁, ∃ B : CoupledProxyFamily G₁,
        ∃ raw : CoupledGrowth G₁, ∃ growth : CoupledProxyGrowth G₁ B, ∃ ratios : CoupledSourceRatios G₁ B,
          CoupledSubtreeZero C p₁ (Function.update (exponentCoordinates m ν) C.firstBand a₀) ∧
          PreliminaryCoupledDecay G₁ B ∧ Nonempty (BoundedSlopeSuppression G₁ B) ∧
          Nonempty (LargeSlopeCentralSuppression G₁ B) ∧ ∃ U : PrecedingTransitionUpgrade G₁ B,
          (∃ (H : CoupledFarThreshold G₀) (Z : ∀ q, EarlierChildUpgrade (P₀.selected q) a₀),
            (∀ q, (Z q).constant = U.constant ∧ (Z q).precision = U.precision ∧
              (Z q).contourHistory = S₁.history q ∧ (Z q).far.threshold = H.threshold) ∧
            (∀ q, (Z q).contourLevel = ⟨C.firstBand.val + 1, hp⟩ ∧
              (∀ j, j ≤ C.firstBand → (Z q).selected.geometry.epsilon j = S₁.controls.epsilon j) ∧
              ∀ sign j u, j ≤ C.firstBand → ((Z q).selected.geometry.room sign j).start < u →
                ((S₁.family.test q).geometry.room sign j).start < u →
                ((Z q).selected.geometry.room sign j).good u = ((S₁.family.test q).geometry.room sign j).good u ∧
                ((Z q).selected.geometry.room sign j).collarWidth u = ((S₁.family.test q).geometry.room sign j).collarWidth u ∧
                ((Z q).selected.geometry.room sign j).side u = ((S₁.family.test q).geometry.room sign j).side u) ∧
            (∃ Lw : ℝ, ∀ᶠ q in Filter.atTop, ∀ u : ℝ, (S.family.test q).workingAnchor + Lw ≤ u →
              H.threshold.Ready (P₀.selected q).test.path u) ∧ (∃ Lw : ℝ, ∀ᶠ q in Filter.atTop, ∀ sign (z : ℂ),
              (S.family.test q).workingAnchor + Lw ≤ z.re → z ∈ ((Z q).selected.geometry.room sign C.firstBand).fringe →
              ((Z q).selected.geometry.room sign C.firstBand).good z.re +
                ((Z q).selected.geometry.room sign C.firstBand).collarWidth z.re < signedHeight sign z →
              z ∈ (Z q).domain sign ∧ ‖((Z q).raw sign).jet [] z‖ ≤ U.constant * Real.exp
                  (-U.precision * (P₀.selected q).test.path.joinCost C.firstBand z.re)) ∧ ∃ (ε₂ : ℝ) (hε₂ : 0 < ε₂),
              4 * |exponentCoordinates m ν C.firstBand - a₀| * ε₂ ≤ U.precision / 2 ∧
              ε₂ ≤ S₁.controls.epsilon C.firstBand / 2 ∧ ∃ (R₂ : PacketRequest m n k b) (shift₂ : ℝ)
                (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
                (H₂ : RateThreshold m), 0 ≤ shift₂ ∧ (leafChildRequest C (exponentCoordinates m ν) R C.firstBand
                  (exponentCoordinates m ν C.firstBand) ε₂ hε₂).Refines R₂ ∧
                LaterRequestExtension R R₂ ∧ S.Successor shift₂ S₂ ∧ ExpressionsKept S.family S₂.family ∧ S₂.Exact ∧
                D.uniform_forward_anchors.certified R₂ S₂ ∧
                SelectedLeafItems C (exponentCoordinates m ν) R₂ ∧
                (∀ q, (S₂.family.test q).geometry.epsilon C.firstBand ≤ ε₂) ∧ (∀ q, 2 * (S₂.family.test q).geometry.epsilon C.firstBand ≤
                  (Z q).selected.geometry.epsilon C.firstBand) ∧
                (∀ e ∈ H₂.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
                (∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign C.firstBand).collar →
                  H₂.Ready (S₂.family.test q).path z.re → (exponentCoordinates m ν C.firstBand - a₀) *
                    (((S₂.family.test q).geometry.determination sign C.firstBand).scale C.firstBand z).re ≤
                    (U.precision / 2) * (S₂.family.test q).path.joinCost C.firstBand z.re) ∧ ∃ H₃ : RateThreshold m,
                  (∀ e ∈ H₃.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
                  (∃ Lw : ℝ, ∀ᶠ q in Filter.atTop, ∀ u : ℝ, (S.family.test q).workingAnchor + Lw ≤ u → H₃.Ready (S₂.family.test q).path u) ∧
                  (∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign C.firstBand).collar →
                    z ∈ ((Z q).selected.geometry.room sign C.firstBand).fringe →
                    ((Z q).selected.geometry.room sign C.firstBand).good z.re +
                      ((Z q).selected.geometry.room sign C.firstBand).collarWidth z.re < signedHeight sign z →
                    H₃.Ready (S₂.family.test q).path z.re →
                    a₀ ∈ C.tree.children sign C.firstBand (prefixCoefficients (exponentCoordinates m ν) C.firstBand) →
                    ((S₂.evaluation q).raw sign (PacketLabel.child C.firstBand (prefixCoefficients (exponentCoordinates m ν) C.firstBand) a₀)).jet [] z =
                      ((Z q).raw sign).jet [] z ∧ ‖Complex.exp ((((exponentCoordinates m ν C.firstBand) - a₀ : ℝ) : ℂ) *
                        ((S₂.family.test q).geometry.determination sign C.firstBand).scale C.firstBand z) *
                      ((S₂.evaluation q).raw sign (PacketLabel.child C.firstBand (prefixCoefficients (exponentCoordinates m ν) C.firstBand) a₀)).jet [] z‖ ≤
                      U.constant * Real.exp (-(U.precision / 2) * (S₂.family.test q).path.joinCost C.firstBand z.re)) ∧
                  ∃ Csens : ℝ, 0 < Csens ∧ ∃ Hsens : RateThreshold m,
                    (∀ e ∈ Hsens.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
                    (∃ Lw : ℝ, ∀ᶠ q in Filter.atTop, ∀ u : ℝ, (S.family.test q).workingAnchor + Lw ≤ u →
                      Hsens.Ready (S₂.family.test q).path u) ∧ (∀ q sign (j l : Fin m) z, j ≤ l →
                      z ∈ ((S₂.family.test q).geometry.room sign j).domain →
                      z ∈ ((Z q).selected.geometry.room sign j).domain → |z.im| ≤ 1 → Hsens.Ready (S₂.family.test q).path z.re →
                      ‖((Z q).selected.geometry.determination sign j).logarithm l z -
                          ((S₂.family.test q).geometry.determination sign j).logarithm l z‖ ≤
                        Csens * (S₂.family.test q).path.rate l z.re * |z.im| ^ 3) ∧ (∀ δ : ℝ, 0 < δ → ∃ Hside : RateThreshold m,
                      (∀ e ∈ Hside.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
                      (∃ Lw : ℝ, ∀ᶠ q in Filter.atTop, ∀ u : ℝ, (S.family.test q).workingAnchor + Lw ≤ u →
                        Hside.Ready (S₂.family.test q).path u) ∧ ∀ q sign (j : Fin m) u, j ≤ C.firstBand →
                        ((Z q).selected.geometry.room sign j).start < u →
                        ((S₁.family.test q).geometry.room sign j).start < u → Hside.Ready (S₂.family.test q).path u →
                        (S₂.family.test q).path.rate j u * Real.cos (lateralSign sign *
                          (((Z q).selected.geometry.determination sign j).logarithm j
                            (atHeight sign u (((Z q).selected.geometry.room sign j).side u))).im) ≤ δ) ∧ ∃ Hgoods : RateThreshold m,
                      (∀ e ∈ Hgoods.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
                      (∃ Lw : ℝ, ∀ᶠ q in Filter.atTop, ∀ u : ℝ, (S.family.test q).workingAnchor + Lw ≤ u →
                        Hgoods.Ready (S₂.family.test q).path u) ∧ (∀ q sign (j : Fin m) u, j ≤ C.firstBand →
                        Hgoods.Ready (S₂.family.test q).path u → ((S₂.family.test q).geometry.room sign j).start < u ∧
                        ((Z q).selected.geometry.room sign j).start < u ∧ ((S₁.family.test q).geometry.room sign j).start < u ∧
                        ((S₂.family.test q).geometry.room sign j).good u < ((Z q).selected.geometry.room sign j).side u ∧
                        ((Z q).selected.geometry.room sign j).good u <
                          ((S₂.family.test q).geometry.room sign j).side u) ∧ ∃ Hplace : RateThreshold m,
                      (∀ e ∈ Hplace.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
                      (∃ Lw : ℝ, ∀ᶠ q in Filter.atTop, ∀ u : ℝ, (S.family.test q).workingAnchor + Lw ≤ u → Hplace.Ready (S₂.family.test q).path u) ∧
                      (∀ q sign u, Hplace.Ready (S₂.family.test q).path u → ((Z q).selected.geometry.room sign C.firstBand).start < u ∧
                        ((Z q).selected.geometry.room sign C.firstBand).good u +
                            ((Z q).selected.geometry.room sign C.firstBand).collarWidth u ≤
                          ((S₂.family.test q).geometry.room sign C.firstBand).good u -
                            ((S₂.family.test q).geometry.room sign C.firstBand).collarWidth u ∧
                        ((S₂.family.test q).geometry.room sign C.firstBand).good u +
                            ((S₂.family.test q).geometry.room sign C.firstBand).collarWidth u <
                          ((Z q).selected.geometry.room sign C.firstBand).side u) ∧
                      (∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign C.firstBand).collar →
                        Hplace.Ready (S₂.family.test q).path z.re → z ∈ ((Z q).selected.geometry.room sign C.firstBand).fringe ∧
                        ((Z q).selected.geometry.room sign C.firstBand).good z.re +
                          ((Z q).selected.geometry.room sign C.firstBand).collarWidth z.re < signedHeight sign z) ∧
                      (∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign C.firstBand).collar →
                        Hplace.Ready (S₂.family.test q).path z.re →
                        a₀ ∈ C.tree.children sign C.firstBand (prefixCoefficients (exponentCoordinates m ν) C.firstBand) →
                        ((S₂.evaluation q).raw sign (PacketLabel.child C.firstBand
                          (prefixCoefficients (exponentCoordinates m ν) C.firstBand) a₀)).jet [] z = ((Z q).raw sign).jet [] z ∧
                        ‖Complex.exp ((((exponentCoordinates m ν C.firstBand) - a₀ : ℝ) : ℂ) *
                            ((S₂.family.test q).geometry.determination sign C.firstBand).scale C.firstBand z) *
                          ((S₂.evaluation q).raw sign (PacketLabel.child C.firstBand
                            (prefixCoefficients (exponentCoordinates m ν) C.firstBand) a₀)).jet [] z‖ ≤
                          U.constant * Real.exp (-(U.precision / 2) * (S₂.family.test q).path.joinCost C.firstBand z.re)) ∧
    ∃ (ht : ∀ sign, leafChildTransition (exponentCoordinates m ν) sign C.firstBand (exponentCoordinates m ν C.firstBand) ∈ R₂.transitions)
      (piece : ∀ q sign (j : Fin m), j ≤ (⟨C.firstBand.val + 1, hp⟩ : Fin m) → FormulaEvaluation (S₂.evaluation q)
          (coupledFormula sign j ⟨C.firstBand.val + 1, hp⟩ (Function.update (exponentCoordinates m ν) C.firstBand (exponentCoordinates m ν C.firstBand)))
          (((S₂.family.test q).geometry.room sign j).domain ∩
          (S₂.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) C.firstBand (exponentCoordinates m ν C.firstBand)) j⟩)) (Kpaid cpaid : ℝ) (Hpaid : RateThreshold m), 0 < Kpaid ∧ 0 < cpaid ∧
      (∀ e ∈ Hpaid.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
      (∃ Lw : ℝ, ∀ᶠ q in Filter.atTop, ∀ u : ℝ, (S.family.test q).workingAnchor + Lw ≤ u → Hpaid.Ready (S₂.family.test q).path u) ∧
      (∀ q sign j (hj : j ≤ (⟨C.firstBand.val + 1, hp⟩ : Fin m)), ContDiffOn ℝ 1 ((piece q sign j hj).jet [])
          (((S₂.family.test q).geometry.room sign j).domain ∩
          (S₂.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) C.firstBand (exponentCoordinates m ν C.firstBand)) j⟩)) ∧ (∀ q sign, AnalyticOnNhd ℂ
        ((piece q sign C.firstBand (by have := C.firstBand_zero; change C.firstBand.val ≤ C.firstBand.val + 1; omega)).jet [])
        (((S₂.family.test q).geometry.room sign C.firstBand).domain ∩
          (S₂.evaluation q).domain sign ⟨C.firstBand.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) C.firstBand (exponentCoordinates m ν C.firstBand)) C.firstBand⟩)) ∧
      ∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign C.firstBand).collar → Hpaid.Ready (S₂.family.test q).path z.re →
        ‖(piece q sign C.firstBand (by change C.firstBand.val ≤ C.firstBand.val + 1; omega)).jet [] z -
          (piece q sign ⟨C.firstBand.val + 1, hp⟩ le_rfl).jet [] z -
          leafChildTransitionSum (S₂.evaluation q) ν sign C.firstBand (exponentCoordinates m ν C.firstBand)
            (((S₂.bounds.transition (leafChildTransition (exponentCoordinates m ν) sign C.firstBand (exponentCoordinates m ν C.firstBand))
              (ht sign)).truncation.terms.filter (· < (exponentCoordinates m ν C.firstBand))) \ ({a₀} : Finset ℝ)) z‖ ≤
          Kpaid * Real.exp (-cpaid * (S₂.family.test q).path.joinCost C.firstBand z.re)) ∧
          ∃ (Mcut : ℝ) (left : ℕ → ℝ) (C₀ L : ℝ), 0 ≤ Mcut ∧ 0 ≤ C₀ ∧ 0 ≤ L ∧
            (∀ i, (S₁.family.test i).workingAnchor - R₁.backstep ≤ left i ∧ left i ≤ (S₁.family.test i).workingAnchor + Mcut ∧
              (S₁.family.test i).workingAnchor - R₁.backstep + growth.backstep ≤ left i ∧
              (B.narrowing i).geometry.commonStart < left i ∧ BddAbove (leftProxyHeights B i (left i)) ∧
              (leftProxyHeights B i (left i)).Nonempty ∧ 0 ≤ sSup (leftProxyHeights B i (left i))) ∧
            (∀ i H, 0 < H → ∀ z ∈ B.domain i, left i < z.re → ‖B.value i z‖ ≤ Real.exp (C₀ + growth.constant * (B.scale i p₁ z).re +
                max (H * sSup (leftProxyHeights B i (left i)))
                  (sSup (weightedSourceHeights B i (left i) H G₁.sourcePrecision)) - H * B.x i z)) ∧
            (∀ i u, (S₁.family.test i).workingAnchor + L ≤ u → left i < u ∧
              4 * (S₁.family.test i).path.referenceLog p₁ (left i) ≤ (S₁.family.test i).path.referenceLog p₁ u) ∧
            ∀ ρ : ℝ, 0 < ρ → ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ S₁.family.threshold.comparisons, e.1 = t.1) ∧
              ∀ i z, z ∈ centralCoupledTargets B i → H.Ready (S₁.family.test i).path z.re →
                left i < z.re ∧ sSup (leftProxyHeights B i (left i)) ≤ ρ * B.x i z) ∨
        (a₀ = exponentCoordinates m ν C.firstBand ∧ ∀ (hp₂ : p₁.val + 1 < m) (δ : ℝ) (hδ : 0 < δ),
    let a₂ := leafFirstChild C ν p₁
    ∃ (R₂ : PacketRequest m n k b) (shift₂ : ℝ) (S₂ : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R₂)
      (piece₂ : ∀ q sign (j : Fin m), j ≤ (⟨p₁.val + 1, hp₂⟩ : Fin m) → FormulaEvaluation (S₂.evaluation q)
          (coupledFormula sign j ⟨p₁.val + 1, hp₂⟩ (Function.update (exponentCoordinates m ν) p₁ a₂))
          (((S₂.family.test q).geometry.room sign j).domain ∩
          (S₂.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) p₁ a₂) j⟩)) (B₂ : DifferentiatedPacketBounds S₂.family S₂.evaluation) (K₂ c₂ : ℝ),
      0 ≤ shift₂ ∧ (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ a₂ δ hδ).Refines R₂ ∧
      LaterRequestExtension R₁ R₂ ∧ R₂.retainedJoins = insert p₁ R₁.retainedJoins ∧
      S₂.Exact ∧ S₂.StartFloor ∧ S₁.Successor shift₂ S₂ ∧ ExpressionsKept S₁.family S₂.family ∧
      (∃ t ∈ S₂.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
      UniformHorizontalPhase S₂.family ∧ D.uniform_forward_anchors.certified R₂ S₂ ∧
      S₂.GrowthAt (leafChildRequest C (exponentCoordinates m ν) R₁ p₁ a₂ δ hδ) D.uniform_forward_anchors.growthBound ∧
      (∀ q, (S₂.family.test q).workingAnchor ≤ (S₂.family.test q).path.anchor + ((M + shift₁) + shift₂)) ∧
      SelectedLeafItems C (exponentCoordinates m ν) R₂ ∧ 0 < K₂ ∧ 0 < c₂ ∧
      B₂.constant = S₂.bounds.constant ∧ (∀ q u, B₂.threshold.Ready (S₂.family.test q).path u →
        S₂.bounds.threshold.Ready (S₂.family.test q).path u ∧ (S₂.family.test q).workingAnchor ≤ u) ∧
      (∀ q sign j (hj : j ≤ (⟨p₁.val + 1, hp₂⟩ : Fin m)), ContDiffOn ℝ 1 ((piece₂ q sign j hj).jet [])
          (((S₂.family.test q).geometry.room sign j).domain ∩
          (S₂.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) p₁ a₂) j⟩)) ∧ (∀ q sign (hroot : C.firstBand ≤ (⟨p₁.val + 1, hp₂⟩ : Fin m)),
        AnalyticOnNhd ℂ ((piece₂ q sign C.firstBand hroot).jet []) (((S₂.family.test q).geometry.room sign C.firstBand).domain ∩
          (S₂.evaluation q).domain sign ⟨C.firstBand.castSucc, prefixCoefficients (Function.update (exponentCoordinates m ν) p₁ a₂) C.firstBand⟩)) ∧
      (∀ e ∈ B₂.threshold.comparisons, ∃ t ∈ S₂.family.threshold.comparisons, e.1 = t.1) ∧
      (∀ q sign z, z ∈ ((S₂.family.test q).geometry.room sign p₁).collar → B₂.threshold.Ready (S₂.family.test q).path z.re →
        ‖(piece₂ q sign p₁ (by change p₁.val ≤ p₁.val + 1; omega)).jet [] z - (piece₂ q sign ⟨p₁.val + 1, hp₂⟩ le_rfl).jet [] z‖ ≤
          K₂ * Real.exp (-c₂ * (S₂.family.test q).path.joinCost p₁ z.re) ) ∧
      (∀ sign j, j ≤ (⟨p₁.val + 1, hp₂⟩ : Fin m) → (sign, ⟨j.castSucc, prefixCoefficients
          (Function.update (exponentCoordinates m ν) p₁ a₂) j⟩) ∈ R₂.labels) ∧
      (∀ j, j < (⟨p₁.val + 1, hp₂⟩ : Fin m) → j ∈ R₂.retainedJoins) ∧
      (∀ j : Fin m, j ≤ (⟨p₁.val + 1, hp₂⟩ : Fin m) → ∃ rs : List (NormalizationRequest m),
        (∀ r ∈ rs, r ∈ R₂.normalizations ∧ r.band = j) ∧ ∀ l, (rs.map (fun r => r.exponent l)).sum =
          if j ≤ l ∧ l < (⟨p₁.val + 1, hp₂⟩ : Fin m) then Function.update (exponentCoordinates m ν) p₁ a₂ l else 0) ∧
      [] ∈ R₂.derivatives ∧ (∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R₂.derivatives) ∧
      Hilbert16.RootTargets.leadingSideWeight F ≤ R₂.minimumSideWeight ∧ 2 ≤ R₂.taylorOrder ∧ 2 ≤ R₂.collarWindowConstant )) := by
  classical
  dsimp only
  obtain ⟨R₁, shift₁, S₁, G₁, Q₁, P₁, hshift, hext, hrel, hexact, hfloor, hcert,
      hexpr, hoffset, hitems, hfar, hhistory, hcase⟩ :=
    first_leaf_target_collar_placement_alternative C D ν first S certified hp G₀ Q₀ P₀
      exact₀ history₀ control₀ raw joins hzero hfirst hwindow items clock M offset ε hε
  refine ⟨R₁, shift₁, S₁, G₁, Q₁, P₁, hshift, hext, hrel, hexact, hfloor, hcert,
    hexpr, hoffset, hitems, hfar, hhistory, ?_⟩
  rcases hcase with ⟨hearlier, source, B, rawGrowth, growth, ratios, zero, preliminary,
      bounded, central, U, ⟨H, Z, hZ, metadata, hready, hraw, δ, hδ, hbudget, hδold,
        R₂, shift₂, S₂, H₂, hshift₂, href₂, hext₂, hrel₂, hexpr₂, hexact₂, hcert₂,
        hitems₂, heps₂, epsilon_gap, hH₂, paid₂, H₃, hH₃, ready₃, overlap,
        Csens, hC, Hsens, hHsens, ready_sens, hsens, hsides, Hgoods, hHgoods, ready_goods, hgoods,
        Hplace, hHplace, ready_place, clear, place, raw_place⟩,
      Mcut, left, C₀, L, hMcut, hC₀, hL, hleft, hbound, hgap, hcentral⟩ | ⟨hselected, hnext⟩
  · have clock₂ : ∃ t ∈ S₂.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor := by
      obtain ⟨t, ht, hte⟩ := clock
      obtain ⟨s, hs, hst⟩ := hexpr₂ t ht
      exact ⟨s, hs, hst.symm.trans hte⟩
    have offset₂ : ∀ q, (S₂.family.test q).workingAnchor ≤ (S₂.family.test q).path.anchor + (M + shift₂) := by
      intro q
      have hpath := (hrel₂ q).1.2.2.2.2.1
      rw [(hrel₂ q).2.1]
      linarith [offset q]
    obtain ⟨ht, piece, Kpaid, cpaid, Hpaid, hKpaid, hcpaid, hHpaid, regular, analytic, isolation⟩ :=
      leaf_requested_paid_isolation S₂ ν C.firstBand hp (exponentCoordinates m ν C.firstBand) δ hδ href₂
        raw hzero clock₂ (M + shift₂) offset₂ {leafFirstChild C ν C.firstBand}
        U.constant (U.precision / 2) U.constant_positive (half_pos U.precision_positive)
        Hplace hHplace (by
          intro q sign z hz hr t support hpaid
          have heq := Finset.mem_singleton.mp hpaid
          subst t
          exact (raw_place q sign z hz hr support).2)
    exact Or.inl ⟨hearlier, source, B, rawGrowth, growth, ratios, zero, preliminary,
      bounded, central, U, ⟨H, Z, hZ, metadata, hready, hraw, δ, hδ, hbudget, hδold,
        R₂, shift₂, S₂, H₂, hshift₂, href₂, hext₂, hrel₂, hexpr₂, hexact₂, hcert₂,
        hitems₂, heps₂, epsilon_gap, hH₂, paid₂, H₃, hH₃, ready₃, overlap,
        Csens, hC, Hsens, hHsens, ready_sens, hsens, hsides, Hgoods, hHgoods, ready_goods, hgoods,
        Hplace, hHplace, ready_place, clear, place, raw_place,
        ht, piece, Kpaid, cpaid, Hpaid, hKpaid, hcpaid, hHpaid,
        (leaf_successor_threshold_past S S₂ hrel₂ Hpaid hHpaid),
        regular, analytic, isolation⟩, Mcut, left, C₀, L, hMcut, hC₀, hL, hleft, hbound, hgap, hcentral⟩
  · exact Or.inr ⟨hselected, hnext⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
