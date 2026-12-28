import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.WideRectangleUpgrade.AdmissibleTubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.BoundedTransfer
import Hilbert16.PackageProofs.WideRectangleUpgrade.FiniteRectangles
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleComponent
import Hilbert16.PackageProofs.WideRectangleUpgrade.RectangleFrontier
import Hilbert16.PackageProofs.WideRectangleUpgrade.StripWeight
/-!
Positive real slack, rather than an exact coordinate identity, suffices
for the rectangle propagation weight. On actual finite selected components,
the bounded transfer then needs only source payment and weighted bounds on
the real end columns and coordinate edges. Source: §3, lines 1009–1058.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.PackageProofs.SourceRatios
  (combineCoupledFarThreshold combineCoupledFarThreshold_ready)
open Hilbert16.PackageProofs.HolomorphicProxies
  (enlargeCoupledFarThreshold raiseComparisonThreshold_ready_base raiseComparisonThreshold_level)
open Hilbert16.PackageProofs.BoundedSlopeSuppression (rate_pos_of_proxy_mem)
open Hilbert16.PackageProofs.WeightedMaximum (proxy_source_cost_positive)

/-- Any positive real distance from the left edge gives a fixed positive
fraction of the rectangle amplitude away from the horizontal edges. -/
theorem stripWeight_re_lower_of_left_slack {κ left amplitude θ δ : ℝ} {z : ℂ}
    (hκ : 0 < κ) (hA : 0 ≤ amplitude) (hθ : θ < Real.pi / 2) (hδ : 0 < δ)
    (hx : left + δ ≤ z.re) (hy : |κ * z.im| ≤ θ) :
    amplitude * Real.sinh (κ * δ) * Real.cos θ ≤ (stripWeight κ left amplitude z).re ∧
      0 < Real.sinh (κ * δ) * Real.cos θ := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans hy
  have hcos : Real.cos θ ≤ Real.cos (κ * z.im) := by
    rw [← Real.cos_abs (κ * z.im)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hy
  have hcospos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  have hsinh : Real.sinh (κ * δ) ≤ Real.sinh (κ * (z.re - left)) :=
    Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (by linarith only [hx]) hκ.le)
  constructor
  · rw [stripWeight_re]
    calc
      _ ≤ amplitude * Real.sinh (κ * (z.re - left)) * Real.cos θ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsinh hA) hcospos.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hcos
        (mul_nonneg hA (Real.sinh_nonneg_iff.mpr
          (mul_nonneg hκ.le (by linarith only [hx, hδ]))))
  · exact mul_pos (Real.sinh_pos_iff.mpr (mul_pos hκ hδ)) hcospos

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The bounded proxy transfer holds at every target with positive real
slack and a fixed angular distance from the horizontal edges. -/
theorem exists_bounded_proxy_rectangle_slack_transfer (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i : ι) (U : Set ℂ) (φ : ℂ → ℂ)
      (κ left amplitude θ δ sourceBound boundary : ℝ),
      IsOpen U → Bornology.IsBounded U → U ⊆ B.domain i →
      closure U ⊆ {z | (A.test i).workingAnchor - R.backstep ≤ z.re ∧
        B.far.threshold.Ready (A.test i).path z.re} →
      DiffContOnCl ℂ φ U → 0 < κ → 0 ≤ amplitude → θ < Real.pi / 2 → 0 < δ →
      0 ≤ sourceBound → 0 ≤ boundary →
      (∀ sign z, z ∈ U → z ∈ coupledDomain (B.narrowing i).geometry sign p →
        ∀ q : Fin (G.packet i sign).sourceCount,
          ‖Complex.exp (stripWeight κ left amplitude (φ z)) *
            ((G.packet i sign).source q).value z‖ ≤ sourceBound) →
      (∀ z ∈ frontier U, ‖B.value i z‖ *
        Real.exp (stripWeight κ left amplitude (φ z)).re ≤ boundary) →
      ∀ z ∈ closure U, left + δ ≤ (φ z).re → |κ * (φ z).im| ≤ θ →
        ‖B.value i z‖ ≤ (boundary + K * sourceBound) *
          Real.exp (-(amplitude * Real.sinh (κ * δ) * Real.cos θ)) := by
  obtain ⟨K, hK, htransfer⟩ := exists_bounded_proxy_weighted_transfer Q B
  refine ⟨K, hK, ?_⟩
  intro i U φ κ left amplitude θ δ sourceBound boundary hU hbounded hadmit hwin hφ
    hκ hA hθ hδ hsourceBound hboundary hsource hfrontier z hz hx hy
  have hstrip : Differentiable ℂ (stripWeight κ left amplitude) :=
    fun w => (analyticAt_stripWeight κ left amplitude w).differentiableAt
  have hw : DiffContOnCl ℂ (fun w => stripWeight κ left amplitude (φ w)) U :=
    ⟨fun w hw => DifferentiableAt.comp_differentiableWithinAt
      (f := φ) (g := stripWeight κ left amplitude) w (hstrip (φ w)) (hφ.1 w hw),
      hstrip.continuous.comp_continuousOn hφ.2⟩
  have hweight := (stripWeight_re_lower_of_left_slack hκ hA hθ hδ hx hy).1
  exact (htransfer i U (fun w => stripWeight κ left amplitude (φ w)) sourceBound boundary
    hU hbounded hadmit hwin hw hsourceBound hsource hfrontier z hz).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hweight))
        (add_nonneg hboundary (mul_nonneg hK.le hsourceBound)))

/-- Actual finite components have all the domain geometry needed by
positive-slack transfer. Only source payment and weighted bounds on the
five classified frontier alternatives remain as analytic inputs. The columns
lie in the forward window of the member, where the proxy value is read.
Source: 03-separation.tex:91–112,321–433. -/
theorem exists_dependent_finite_rectangle_slack_transfer (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ K : ℝ, 0 < K ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (left right X₀ B₁ : ℝ) (a : ℂ), left < right →
        PrecedingTubeAdmissible A p i hp →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        (∀ u ∈ Icc left right, (A.test i).workingAnchor - R.backstep ≤ u ∧
          B.far.threshold.Ready (A.test i).path u) →
        let U := connectedComponentIn
          (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a
        ∀ κ amplitude θ δ sourceBound boundary : ℝ,
          0 < κ → 0 ≤ amplitude → θ < Real.pi / 2 → 0 < δ →
          0 ≤ sourceBound → 0 ≤ boundary →
          (∀ sign z, z ∈ U → z ∈ coupledDomain (B.narrowing i).geometry sign p →
            ∀ q : Fin (G.packet i sign).sourceCount,
              ‖Complex.exp (stripWeight κ (X₀ - 1) amplitude
                  (B.logarithm i (previousLevel p hp) z)) *
                ((G.packet i sign).source q).value z‖ ≤ sourceBound) →
          (∀ z ∈ closure U,
            (z.re = left ∨ z.re = right ∨
              (B.logarithm i (previousLevel p hp) z).re = X₀ - 1 ∨
              (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀ ∨
              |(B.logarithm i (previousLevel p hp) z).im| = W) →
            ‖B.value i z‖ * Real.exp (stripWeight κ (X₀ - 1) amplitude
              (B.logarithm i (previousLevel p hp) z)).re ≤ boundary) →
          ∀ z ∈ closure U, X₀ - 1 + δ ≤ (B.logarithm i (previousLevel p hp) z).re →
            |κ * (B.logarithm i (previousLevel p hp) z).im| ≤ θ →
            ‖B.value i z‖ ≤ (boundary + K * sourceBound) *
              Real.exp (-(amplitude * Real.sinh (κ * δ) * Real.cos θ)) := by
  obtain ⟨K, hK, htransfer⟩ := exists_bounded_proxy_rectangle_slack_transfer Q B
  obtain ⟨far, M, hM, hM64, hbase, hgeometry⟩ :=
    exists_dependent_finite_rectangle_geometry B Q base hW hε hεW
  refine ⟨K, hK, far, M, hM, hM64, hbase, ?_⟩
  intro i hp left right X₀ B₁ a hlr hdep hguards hcolumns
  dsimp only
  intro κ amplitude θ δ sourceBound boundary hκ hA hθ hδ hsourceBound hboundary
    hsource hfrontier z hz hx hy
  have hgeometryData := hgeometry i hp left right X₀ B₁ hlr hdep hguards
  obtain ⟨hopen, hcompact, hedges⟩ := hgeometryData.2.2.2.2 a
  let U := connectedComponentIn (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a
  have hadmit : U ⊆ B.domain i := fun w hw => (connectedComponentIn_subset _ a hw).1
  have hbounded : Bornology.IsBounded U := hcompact.isBounded.subset subset_closure
  have hwin : closure U ⊆ {z | (A.test i).workingAnchor - R.backstep ≤ z.re ∧
      B.far.threshold.Ready (A.test i).path z.re} := by
    have hsub : closure U ⊆ {z : ℂ | z.re ∈ Icc left right} :=
      closure_minimal (fun v hv => Ioo_subset_Icc_self ((connectedComponentIn_subset _ a hv).2.1))
        (isClosed_Icc.preimage Complex.continuous_re)
    exact fun w hw => hcolumns w.re (hsub hw)
  exact htransfer i U (B.logarithm i (previousLevel p hp)) κ (X₀ - 1) amplitude θ δ
    sourceBound boundary hopen hbounded hadmit hwin
    (diffContOnCl_proxy_preceding_logarithm B i hp hadmit)
    hκ hA hθ hδ hsourceBound hboundary hsource
    (fun w hw => hfrontier w (frontier_subset_closure hw) (hedges w hw)) z hz hx hy

end Hilbert16.PackageProofs.WideRectangleUpgrade
