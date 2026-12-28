import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.PrefixValueSmoothEarly
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableLeadIndex
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S}

/-- The iterates of a triangular scale recursion stabilise after `m` steps. -/
private theorem stableEarly_iterate_stable (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let T := flagScaleStep F B X
      have hleft : (T^[d + 1 + 1] 0) i = T (T^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = T (T^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      change flagScaleStep F B X (T^[d + 1] 0) i =
        flagScaleStep F B X (T^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · have hzero := F.triangular i j hji
          simp [hzero]
        · have hij : i < j := lt_of_not_ge hji
          have hdj : m - d ≤ j.val := by
            have hval : i.val < j.val := by
              simpa only [Fin.lt_def] using hij
            omega
          rw [ih j hdj]

/-- The scale vector of a dependent node is the exponential of its triangular row. -/
private theorem stableEarly_scaleVector_dependent (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 j = (flagScaleStep F B X)^[m] 0 j := by
    intro j
    exact stableEarly_iterate_stable F B X m j (by omega)
  have hfixed : flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dite_eq_right hi] using hcoord.symm

/-- The leading flag scale of a stable primitive map does not vanish. -/
private theorem stableEarly_leadScale_ne_zero (A : PrimitiveFlagMap (.stable S C) D)
    (x : ComplexSpace (n + k)) :
    flagScales (stableChartExtension A) x (stableLeadNode A) ≠ 0 := by
  classical
  have hpos : 0 < (stablePrimary A).coefficient (stableLeadNode A) := stableLeadCoeff_pos A
  have hnot : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs _ hpos.ne'
  unfold flagScales
  rw [stableEarly_scaleVector_dependent F _ _ hnot]
  exact Complex.exp_ne_zero _

/-- The first index of the inverse leading clock is below `m`: the leading node is dependent,
so its triangular row has a nonzero entry at some index `j < m`. -/
private theorem stableEarly_inverseIndex_lt (A : PrimitiveFlagMap (.stable S C) D) :
    stableInverseIndex A < m := by
  classical
  have hpos : 0 < (stablePrimary A).coefficient (stableLeadNode A) := stableLeadCoeff_pos A
  have hnot : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs _ hpos.ne'
  obtain ⟨j, -, hj, -⟩ := F.leading (stableLeadNode A) hnot
  have hex : ∃ l : ℕ, ∃ hl : l < m, F.coefficient (stableLeadNode A) ⟨l, hl⟩ ≠ 0 :=
    ⟨j.val, j.isLt, hj.ne'⟩
  have hfind : flagFirstIndex (F.coefficient (stableLeadNode A)) = Nat.find hex := by
    simp only [flagFirstIndex, dif_pos hex]
  unfold stableInverseIndex
  rw [hfind]
  exact lt_of_le_of_lt (Nat.find_min' hex ⟨j.isLt, hj.ne'⟩) j.isLt

/-- The map `x ↦ (x, x̄)` on complex vectors is real analytic. -/
private theorem stableEarly_analyticAt_pair {N : ℕ} (x₀ : ComplexSpace N) :
    AnalyticAt ℝ (fun x : ComplexSpace N => (x, star x)) x₀ := by
  have hstar : AnalyticAt ℝ (fun x : ComplexSpace N => star x) x₀ :=
    ((starL' ℝ : ComplexSpace N ≃L[ℝ] ComplexSpace N).toContinuousLinearMap).analyticAt x₀
  exact AnalyticAt.prod analyticAt_id hstar

/-- Bounds of finitely many complex numbers by one constant and their real parts by another. -/
private theorem stableEarly_bounds (Z : Fin m → ℂ) (Y : Fin (m + 3) → ℂ) :
    ∃ W s : ℝ, 1 ≤ W ∧ 0 ≤ s ∧ (∀ l : Fin m, ‖Z l‖ ≤ W) ∧
      (∀ l : Fin m, |(Z l).re| ≤ s) ∧ (∀ t : Fin (m + 3), ‖Y t‖ ≤ W) := by
  have hZ0 : 0 ≤ ∑ l : Fin m, ‖Z l‖ := Finset.sum_nonneg fun l _ => norm_nonneg _
  have hY0 : 0 ≤ ∑ t : Fin (m + 3), ‖Y t‖ := Finset.sum_nonneg fun t _ => norm_nonneg _
  have hR0 : 0 ≤ ∑ l : Fin m, |(Z l).re| := Finset.sum_nonneg fun l _ => abs_nonneg _
  refine ⟨1 + ∑ l : Fin m, ‖Z l‖ + ∑ t : Fin (m + 3), ‖Y t‖, ∑ l : Fin m, |(Z l).re|,
    by linarith, hR0, fun l => ?_, fun l => ?_, fun t => ?_⟩
  · have h := Finset.single_le_sum (f := fun l' : Fin m => ‖Z l'‖)
      (fun l' _ => norm_nonneg _) (Finset.mem_univ l)
    linarith
  · exact Finset.single_le_sum (f := fun l' : Fin m => |(Z l').re|)
      (fun l' _ => abs_nonneg _) (Finset.mem_univ l)
  · have h := Finset.single_le_sum (f := fun t' : Fin (m + 3) => ‖Y t'‖)
      (fun t' _ => norm_nonneg _) (Finset.mem_univ t)
    linarith

/-- A function that agrees near a point with `x ↦ P (x, x̄)`, where `P` is holomorphic on a
bidisk about `(x₀, x̄₀)`, is real smooth at `x₀`. -/
private theorem stableEarly_contDiffAt_of_bidisk {N : ℕ} (V : ComplexSpace N → ℂ)
    (P : ComplexSpace N × ComplexSpace N → ℂ) (x₀ : ComplexSpace N) (r : ℝ) (hr : 0 < r)
    (hA : AnalyticOnNhd ℂ P (Metric.ball (x₀, star x₀) r))
    (hE : ∀ x ∈ Metric.ball x₀ r, V x = P (x, star x)) :
    ContDiffAt ℝ ⊤ V x₀ := by
  have hA0 := hA (x₀, star x₀) (Metric.mem_ball_self hr)
  have hcomp : AnalyticAt ℝ (fun x : ComplexSpace N => P (x, star x)) x₀ :=
    AnalyticAt.comp (f := fun x : ComplexSpace N => (x, star x)) (g := P) (x := x₀)
      hA0.restrictScalars (stableEarly_analyticAt_pair x₀)
  have hev : V =ᶠ[𝓝 x₀] (fun x : ComplexSpace N => P (x, star x)) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) (fun x hx => hE x hx)
  exact (hcomp.contDiffAt).congr_of_eventuallyEq hev

/-- On the weighted bands `i < j ≤ σ(i)` the prefix functions of the atlas's chart data are real analytic on their
domain: near the diagonal they are restrictions of holomorphic functions on bidisks. Source: `07-regular.tex:459–526`. -/
theorem contDiffOn_stablePrefixValue_early (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hl : (stableLeadNode A).val < j) (hσ : j ≤ stableInverseIndex A) :
    ContDiffOn ℝ ⊤ (stablePrefixValue X C word (stableChartData A) j hj α)
      (stablePrefixDomain X C word (stableChartData A) j) := by
  classical
  have hjm : j < m := lt_of_le_of_lt hσ (stableEarly_inverseIndex_lt A)
  intro x₀ hx₀
  have hη : 0 < ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖ :=
    norm_pos_iff.mpr (stableEarly_leadScale_ne_zero A x₀)
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, -, -, hbid⟩ :=
    stablePrefixWeighted_bidisk X C word A ⟨j, hjm⟩ α hl hσ hη
  obtain ⟨W, s, hW1, hs0, hWZ, hsZ, hWY⟩ :=
    stableEarly_bounds (flagScales (stableChartExtension A) x₀)
      ((stablePresentation X C word (stableChartData A) 0 0).pointAt j x₀).1
  obtain ⟨hAn, hEq, -⟩ := hbid W s hW1 hs0 x₀ hx₀ (fun l _ => hWZ l) (fun l _ => hsZ l) le_rfl
    (fun t _ => hWY t)
  have hC : 0 < C₀ * W := mul_pos (by linarith) (by linarith)
  have hrpos : 0 < ε₀ / ((C₀ * W) ^ (m + 1) *
      (1 + ‖flagScales (stableChartExtension A) x₀ (stableLeadNode A)‖)) :=
    div_pos hε₀ (mul_pos (pow_pos hC _) (by positivity))
  exact (stableEarly_contDiffAt_of_bidisk _ _ x₀ _ hrpos hAn (fun x hx => hEq x hx)).contDiffWithinAt

end Hilbert16.OneRateLayers
