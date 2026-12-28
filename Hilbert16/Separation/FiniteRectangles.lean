import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.DomainArea
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.RectangleComponent
import Hilbert16.Separation.RectangleFrontier
/-!
Finite real columns bound the actual rectangle pullback and give compact
closures of its selected components. With the closed-column guards, their
frontiers consist of the two real end columns and the coordinate edges.
Source: §3, lines 959–981 and 1009–1058.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The common vertical width and a real upper column give an explicit
norm bound on the whole actual domain, before source readiness. -/
theorem proxy_norm_le_of_re_le (B : CoupledProxyFamily G)
    {i : ι} {z : ℂ} {right : ℝ} (hz : z ∈ B.domain i) (hre : z.re ≤ right) :
    ‖z‖ ≤ |right| + A.commonBound := by
  obtain ⟨hpositive, hwidth⟩ := proxy_domain_exponential_width B hz
  have hexp : Real.exp (-z.re) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpositive.le)
  have him : |z.im| ≤ A.commonBound :=
    hwidth.trans ((mul_le_mul_of_nonneg_left hexp A.commonBound_positive.le).trans_eq (mul_one _))
  have hreal : |z.re| ≤ |right| := by
    rw [abs_of_pos hpositive]
    exact hre.trans (le_abs_self right)
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hreal him)

/-- Every finite-column rectangle pullback is bounded, independently of
preceding type, numerical readiness and its coordinate edge parameters. -/
theorem isBounded_precedingTubeRectangle (B : CoupledProxyFamily G)
    (i : ι) (hp : 0 < p.val) (left right X₀ B₁ W : ℝ) :
    Bornology.IsBounded (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨|right| + A.commonBound, ?_⟩
  intro z hz
  exact proxy_norm_le_of_re_le B hz.1 hz.2.1.2.le

/-- Every selected component of a finite-column rectangle has compact
closure. No injectivity of the preceding coordinate is required. -/
theorem isCompact_closure_precedingTubeRectangle_component (B : CoupledProxyFamily G)
    (i : ι) (hp : 0 < p.val) (left right X₀ B₁ W : ℝ) (a : ℂ) :
    IsCompact (closure
      (connectedComponentIn (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a)) :=
  ((isBounded_precedingTubeRectangle B i hp left right X₀ B₁ W).subset
    (connectedComponentIn_subset _ a)).isCompact_closure

/-- One common threshold and slope cutoff give the full finite-column
domain geometry for admissible preceding coordinates. Closed-column guards
remain explicit; every selected component has only five possible frontier
equations, with both angular tube walls excluded. -/
theorem exists_dependent_finite_rectangle_geometry (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (left right X₀ B₁ : ℝ), left < right →
        PrecedingTubeAdmissible A p i hp →
        (∀ u ∈ Icc left right, (B.narrowing i).geometry.commonStart < u ∧
          far.threshold.Ready (A.test i).path u ∧
          (A.test i).geometry.commonStart + Real.exp (-u) / 32 < u ∧
          M ≤ precedingSlope (A.test i).path p hp u) →
        IsOpen (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) ∧
        Bornology.IsBounded (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) ∧
        (closure (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) ⊆
          centralCoupledTargets B i) ∧
        (∀ z ∈ closure (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W),
          |z.im| < 2 * W / (A.test i).path.rate (previousLevel p hp) z.re) ∧
        ∀ a : ℂ,
          IsOpen (connectedComponentIn
            (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a) ∧
          IsCompact (closure (connectedComponentIn
            (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a)) ∧
          ∀ z, z ∈ frontier (connectedComponentIn
            (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) a) →
            z.re = left ∨ z.re = right ∨
              (B.logarithm i (previousLevel p hp) z).re = X₀ - 1 ∨
              (B.logarithm i (previousLevel p hp) z).re = B₁ * X₀ ∨
              |(B.logarithm i (previousLevel p hp) z).im| = W := by
  obtain ⟨far, M, hM, hM64, hbase, hgeometry⟩ :=
    exists_dependent_preceding_rectangle_closure_frontier B Q base hW hε hεW
  refine ⟨far, M, hM, hM64, hbase, ?_⟩
  intro i hp left right X₀ B₁ hlr hdep hguards
  have h := hgeometry i hp (Ioo left right) X₀ B₁ isOpen_Ioo hdep
    (fun u hu => hguards u (by rwa [closure_Ioo hlr.ne] at hu))
  have hopen : IsOpen (precedingTubeRectangle B i hp (Ioo left right) X₀ B₁ W) :=
    isOpen_precedingTubeRectangle B i hp isOpen_Ioo X₀ B₁ W
  refine ⟨hopen, isBounded_precedingTubeRectangle B i hp left right X₀ B₁ W,
    h.1, h.2.1, ?_⟩
  intro a
  refine ⟨hopen.connectedComponentIn,
    isCompact_closure_precedingTubeRectangle_component B i hp left right X₀ B₁ W a, ?_⟩
  intro z hz
  rcases h.2.2 a z hz with hcolumn | hedge
  · simp only [frontier_Ioo hlr, mem_insert_iff, mem_singleton_iff] at hcolumn
    rcases hcolumn with hleft | hright
    · exact Or.inl hleft
    · exact Or.inr (Or.inl hright)
  · exact Or.inr (Or.inr hedge)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.proxy_norm_le_of_re_le
#print axioms Hilbert16.Separation.isBounded_precedingTubeRectangle
#print axioms Hilbert16.Separation.isCompact_closure_precedingTubeRectangle_component
#print axioms Hilbert16.Separation.exists_dependent_finite_rectangle_geometry
