import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S}

/-- A scale at a node that is not a free node is the exponential of a finite sum, hence nonzero. -/
private theorem flagScales_ne_zero_of_dependent (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) : flagScales E x i ≠ 0 := by
  obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by have := i.isLt; omega⟩
  subst hr
  simp [flagScales, flagScaleVector, flagScaleStep, hi, Function.iterate_succ_apply']

/-- The leading node of a layer clock is a dependent node of the flag signature. -/
private theorem layerLeadNode_not_free (A : PrimitiveFlagMap (.layer S C) D) :
    layerLeadNode A ∉ Set.range F.freeNode :=
  (layerPrimary A).primary_logs (layerLeadNode A) (layerLeadCoeff_pos A).ne'

private theorem flagFirstIndex_eq_find_of {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν = Nat.find h := by
  classical
  rw [flagFirstIndex, dif_pos h]

/-- The first index of the inverse leading clock lies below `m`. -/
private theorem layerInverseIndex_lt_m (A : PrimitiveFlagMap (.layer S C) D) :
    layerInverseIndex A < m := by
  obtain ⟨j, -, hpos, -⟩ := F.leading (layerLeadNode A) (layerLeadNode_not_free A)
  have hex : ∃ l : ℕ, ∃ hl : l < m, F.coefficient (layerLeadNode A) ⟨l, hl⟩ ≠ 0 :=
    ⟨j.val, j.isLt, hpos.ne'⟩
  have hle : flagFirstIndex (F.coefficient (layerLeadNode A)) ≤ j.val := by
    rw [flagFirstIndex_eq_find_of hex]
    exact Nat.find_min' hex ⟨j.isLt, hpos.ne'⟩
  exact lt_of_le_of_lt hle j.isLt

/-- Complex conjugation on `Fin p → ℂ`, as a real-linear continuous map. -/
private noncomputable def conjCoordCLM (p : ℕ) : (Fin p → ℂ) →L[ℝ] (Fin p → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => star x
      map_add' := fun x y => star_add x y
      map_smul' := fun r x => by simp [star_smul] }

private theorem conjCoordCLM_apply (p : ℕ) (x : Fin p → ℂ) : conjCoordCLM p x = star x := rfl

/-- The map `x ↦ (x, conj x)` is real analytic. -/
private theorem analyticAt_pair_star (p : ℕ) (x₀ : Fin p → ℂ) :
    AnalyticAt ℝ (fun x : Fin p → ℂ => (x, star x)) x₀ :=
  ((ContinuousLinearMap.id ℝ (Fin p → ℂ)).prod (conjCoordCLM p)).analyticAt x₀

/-- A function that agrees on a ball about `x₀` with the restriction to `x ↦ (x, conj x)` of a function
holomorphic on the bidisk about `(x₀, conj x₀)` is smooth at `x₀` as a function of real variables. -/
private theorem contDiffAt_of_polarized {p : ℕ} {P : (Fin p → ℂ) × (Fin p → ℂ) → ℂ}
    {g : (Fin p → ℂ) → ℂ} {x₀ : Fin p → ℂ} {r : ℝ} (hr : 0 < r)
    (hP : AnalyticOnNhd ℂ P (Metric.ball (x₀, star x₀) r))
    (hg : ∀ x ∈ Metric.ball x₀ r, g x = P (x, star x)) : ContDiffAt ℝ ⊤ g x₀ := by
  have hPan : AnalyticAt ℂ P (x₀, star x₀) := hP _ (Metric.mem_ball_self hr)
  have hreal : AnalyticAt ℝ (fun x : Fin p → ℂ => P (x, star x)) x₀ :=
    AnalyticAt.comp (g := P) (f := fun x : Fin p → ℂ => (x, star x)) (x := x₀)
      hPan.restrictScalars (analyticAt_pair_star p x₀)
  refine hreal.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
  exact hg x hx

/-- A common bound, at least one, for two finite families of nonnegative reals. -/
private theorem exists_common_bound {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ℝ) (g : κ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∃ W : ℝ, 1 ≤ W ∧ (∀ i, f i ≤ W) ∧ (∀ i, g i ≤ W) := by
  have hs : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => hf i
  have ht : 0 ≤ ∑ i, g i := Finset.sum_nonneg fun i _ => hg i
  refine ⟨1 + ∑ i, f i + ∑ i, g i, by linarith, fun i => ?_, fun i => ?_⟩
  · have h : f i ≤ ∑ i', f i' := Finset.single_le_sum (fun i' _ => hf i') (Finset.mem_univ i)
    linarith
  · have h : g i ≤ ∑ i', g i' := Finset.single_le_sum (fun i' _ => hg i') (Finset.mem_univ i)
    linarith

/-- A bound, at least zero, for a finite family of nonnegative reals. -/
private theorem exists_sum_bound {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ i, f i ≤ S :=
  ⟨∑ i, f i, Finset.sum_nonneg fun i _ => hf i,
    fun i => Finset.single_le_sum (fun i' _ => hf i') (Finset.mem_univ i)⟩

/-- On the weighted bands `i < j ≤ σ(i)` the prefix functions of the atlas's chart data are real analytic on their
domain: near the diagonal they are restrictions of holomorphic functions on bidisks. Source: `07-regular.tex:459–526`. -/
theorem contDiffOn_layerPrefixValue_early (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hl : (layerLeadNode A).val < j) (hσ : j ≤ layerInverseIndex A) :
    ContDiffOn ℝ ⊤ (layerPrefixValue X C word (layerChartData A) j hj α)
      (layerPrefixDomain X C word (layerChartData A) j) := by
  have hjm : j < m := lt_of_le_of_lt hσ (layerInverseIndex_lt_m A)
  intro x₀ hx₀
  apply ContDiffAt.contDiffWithinAt
  have hη : 0 < ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ :=
    norm_pos_iff.mpr (flagScales_ne_zero_of_dependent (layerChartExtension A) x₀
      (layerLeadNode_not_free A))
  obtain ⟨C₀, ε₀, M, c, hC₀, hε₀, -, -, hbd⟩ :=
    layerPrefixWeighted_bidisk X C word A ⟨j, hjm⟩ α hl hσ hη
  obtain ⟨W, hW1, hWl, hWt⟩ := exists_common_bound
    (fun l : Fin m => ‖flagScales (layerChartExtension A) x₀ l‖)
    (fun t => ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt j x₀).1 t‖)
    (fun l => norm_nonneg _) (fun t => norm_nonneg _)
  obtain ⟨s, hs0, hsl⟩ := exists_sum_bound
    (fun l : Fin m => |(flagScales (layerChartExtension A) x₀ l).re|) (fun l => abs_nonneg _)
  obtain ⟨hpol, hval, -⟩ := hbd W s hW1 hs0 x₀ hx₀ (fun l _ => hWl l) (fun l _ => hsl l) le_rfl
    (fun t _ => hWt t)
  have hC : 0 < C₀ * W := mul_pos (by linarith) (by linarith)
  have hr : 0 < ε₀ / ((C₀ * W) ^ (m + 1) *
      (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)) :=
    div_pos hε₀ (mul_pos (pow_pos hC _) (by positivity))
  exact contDiffAt_of_polarized (g := layerPrefixValue X C word (layerChartData A) j hj α)
    (P := layerPolarizedPrefix X C word A j hj α) hr hpol hval

end Hilbert16.OneRateLayers
