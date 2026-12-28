import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
/-!
# Leading derivatives and exponential comparison

Source: 02-flags.tex:735–760; 03-separation.tex:1080–1092,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A statement for all large times holds along the ready filter past each member's path start. -/
theorem ulog_readyFilter_of_atTop {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {Q : ℝ → Prop} (hQ : ∀ᶠ u in atTop, Q u) :
    ∀ᶠ x in readyFilter A, (A.test x.1).path.start < x.2 → Q x.2 := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hm : 0 < m := by
      have h := (A.test i₀).path.smallest_last
      omega
    let last : Fin m := ⟨m - 1, by omega⟩
    have hlast : ∀ P : FreePath F, P.smallestNode = last := by
      intro P
      apply Fin.ext
      show P.smallestNode.val = m - 1
      have h := P.smallest_last
      omega
    obtain ⟨e, he_mem, he_eq⟩ := A.logarithm_comparisons last
    obtain ⟨T, hT⟩ := eventually_atTop.1 hQ
    have hgate : familyGate A (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) := by
      intro e' he'
      rw [List.mem_singleton] at he'
      exact ⟨e, he_mem, by rw [he', he_eq]⟩
    refine readyFilter_mem_of A (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) hgate
      (clockFree_singleton trivial) ?_
    intro i u _ _ hx
    simp only [Set.mem_setOf_eq]
    intro hstart
    simp only [RateThreshold.Ready, List.mem_singleton, forall_eq] at hx
    have hc : Real.exp T ≤ (A.test i).path.referenceLog last u := hx
    have hlog : (A.test i).path.referenceLog last u = Real.exp u := by
      rw [← hlast (A.test i).path]
      exact (A.test i).path.smallest_log u hstart
    rw [hlog] at hc
    exact hT u (Real.exp_le_exp.mp hc)
  · refine Eventually.of_forall (fun x => ?_)
    exact absurd ⟨x.1⟩ hι

/-- The exponential is Lipschitz on a real segment whose real parts stay at most `R`. -/
theorem ulog_norm_exp_sub_exp_le {x y : ℂ} {R : ℝ} (hx : x.re ≤ R) (hy : y.re ≤ R) :
    ‖Complex.exp x - Complex.exp y‖ ≤ Real.exp R * ‖x - y‖ := by
  have hbound : ∀ z ∈ segment ℝ x y, ‖Complex.exp z‖ ≤ Real.exp R := by
    intro z hz
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
    rw [hre]
    calc a * x.re + b * y.re
        ≤ a * R + b * R := by
          exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * R := by ring
      _ = R := by rw [hab, one_mul]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt) hbound (convex_segment x y)
    (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)

theorem ulog_rate_eq_of_dependent {P : FreePath F} {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) {u : ℝ} (hu : P.start < u) :
    P.rate i u = ∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) +
      deriv (fun v => P.referenceBackground v i) u := by
  have hdl : ∀ l, Differentiable ℝ (P.referenceLog l) := fun l =>
    (P.referenceLog_smooth l).differentiable (by simp)
  have hb : Differentiable ℝ (fun v => P.referenceBackground v i) :=
    ((contDiff_pi.mp P.referenceBackground_smooth) i).differentiable (by simp)
  have heq : P.referenceLog i =ᶠ[𝓝 u]
      (fun v => ∑ l, F.coefficient i l * Real.exp (P.referenceLog l v) +
        P.referenceBackground v i) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact P.dependent_agreement i v hv hi
  have hder : HasDerivAt
      (fun v => ∑ l, F.coefficient i l * Real.exp (P.referenceLog l v) +
        P.referenceBackground v i)
      (∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) +
        deriv (fun v => P.referenceBackground v i) u) u := by
    refine (HasDerivAt.fun_sum fun l _ => ?_).add (hb u).hasDerivAt
    exact ((hdl l u).hasDerivAt.exp).const_mul _
  unfold FreePath.rate
  rw [heq.deriv_eq, hder.deriv]
  rfl

theorem ulog_leading_derivative {P : FreePath F} (G : AngularGeometry P) {M : ℝ}
    (hM : ∀ i u, G.commonStart < u → |deriv (fun v => P.referenceBackground v i) u| ≤ M)
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) {u : ℝ}
    (hus : G.commonStart < u) (hPs : P.start < u) :
    let j₀ := Classical.choose (F.leading i hi)
    let c := F.coefficient i j₀
    let S := ∑ l, |F.coefficient i l|
    let ε := c / (2 * (S + 1))
    4 * M / c ≤ P.rate j₀ u →
    (∀ l, j₀ < l → Real.exp (P.referenceLog l u) ≤ ε * Real.exp (P.referenceLog j₀ u)) →
    ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u) ≤
      (4 * S / c) * P.rate i u := by
  intro j₀ c S ε hAu hgu
  have hm : 0 < m := by have hlt := i.isLt; omega
  let j0 : Fin m := ⟨0, hm⟩
  have hc : 0 < c := (Classical.choose_spec (F.leading i hi)).2.1
  have hzero : ∀ l, l < j₀ → F.coefficient i l = 0 :=
    (Classical.choose_spec (F.leading i hi)).2.2
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hcS : c ≤ S := by
    have := Finset.single_le_sum (f := fun l => |F.coefficient i l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j₀)
    exact ((abs_of_pos hc).symm).le.trans this
  have hε : 0 < ε := by positivity
  have hεS : S * ε ≤ c / 2 := by
    have hfrac : S / (S + 1) ≤ 1 := by
      rw [div_le_one (by linarith : (0 : ℝ) < S + 1)]
      linarith
    calc S * ε
        = S * (c / (2 * (S + 1))) := by rfl
      _ = c / 2 * (S / (S + 1)) := by field_simp
      _ ≤ c / 2 * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = c / 2 := by ring
  have hε1 : ε ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hpos : ∀ l, 1 < P.referenceLog l u ∧ 0 < P.rate l u := fun l =>
    ⟨G.reference_positive true j0 l u (by rwa [G.common_start]),
      G.rates_positive true l u (by rwa [G.common_start])⟩
  set A := Real.exp (P.referenceLog j₀ u) * P.rate j₀ u
  have hA0 : 0 < A := mul_pos (Real.exp_pos _) (hpos j₀).2
  have hAge : 4 * M / c ≤ A := by
    have : P.rate j₀ u ≤ A :=
      le_mul_of_one_le_left (hpos j₀).2.le (Real.one_le_exp (by linarith [(hpos j₀).1]))
    linarith [hAu]
  have hterm : ∀ l, l ≠ j₀ → F.coefficient i l ≠ 0 →
      Real.exp (P.referenceLog l u) * P.rate l u ≤ ε * A := by
    intro l hl hcl
    have hjl : j₀ < l := by
      rcases lt_or_gt_of_ne hl with h | h
      · exact absurd (hzero l h) hcl
      · exact h
    have hr := G.real_rate_order true j0 j₀ l u (by rwa [G.common_start]) hjl
    calc Real.exp (P.referenceLog l u) * P.rate l u
        ≤ (ε * Real.exp (P.referenceLog j₀ u)) * P.rate j₀ u :=
          mul_le_mul (hgu l hjl) hr.le (hpos l).2.le (by positivity)
      _ = ε * A := by ring
  have hupper : ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u) ≤
      S * A := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    by_cases hcl : F.coefficient i l = 0
    · simp [hcl]
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      by_cases hl : l = j₀
      · rw [hl]
      · exact (hterm l hl hcl).trans (by nlinarith)
  have hlower : c * A / 4 ≤ P.rate i u := by
    rw [ulog_rate_eq_of_dependent hi hPs]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun l => F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u))
      (Finset.mem_univ j₀)
    have hrest : -(S * (ε * A)) ≤ ∑ l ∈ Finset.univ.erase j₀,
        F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) := by
      have h1 : -(S * (ε * A)) ≤
          ∑ l ∈ Finset.univ.erase j₀, -(|F.coefficient i l| * (ε * A)) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
        apply neg_le_neg
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      refine h1.trans (Finset.sum_le_sum fun l hl => ?_)
      have hl' := Finset.ne_of_mem_erase hl
      by_cases hcl : F.coefficient i l = 0
      · simp [hcl]
      · have h2 := hterm l hl' hcl
        have h4 := neg_abs_le (F.coefficient i l)
        have hprod : |F.coefficient i l| *
            (Real.exp (P.referenceLog l u) * P.rate l u) ≤
            |F.coefficient i l| * (ε * A) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        calc -(|F.coefficient i l| * (ε * A))
            ≤ -(|F.coefficient i l| *
                (Real.exp (P.referenceLog l u) * P.rate l u)) := neg_le_neg hprod
          _ = -|F.coefficient i l| *
              (Real.exp (P.referenceLog l u) * P.rate l u) := by ring
          _ ≤ F.coefficient i l *
              (Real.exp (P.referenceLog l u) * P.rate l u) :=
            mul_le_mul_of_nonneg_right h4
              (mul_nonneg (Real.exp_pos _).le (hpos l).2.le)
    have hb := (abs_le.mp (hM i u hus)).1
    have f1 : S * (ε * A) ≤ c * A / 2 := by
      have := mul_le_mul_of_nonneg_right hεS hA0.le
      nlinarith
    have f2 : M ≤ c * A / 4 := by
      rw [div_le_iff₀ hc] at hAge; linarith
    have hsum_eq : ∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) =
        c * A + ∑ l ∈ Finset.univ.erase j₀,
          F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) := by
      rw [← hsplit]
    rw [hsum_eq]
    linarith
  calc ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u)
      ≤ S * A := hupper
    _ ≤ 4 * S / c * P.rate i u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison
