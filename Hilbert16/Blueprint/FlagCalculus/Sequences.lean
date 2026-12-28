import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedBackgroundStability.Basic
import Hilbert16.PackageProofs.BoundedBackgroundStability.Hierarchy
import Hilbert16.PackageProofs.BoundedBackgroundStability.ScalarLimits
import Hilbert16.PackageProofs.FiniteSaturation.ExactTransport
import Hilbert16.PackageProofs.FiniteSaturation.FreeNodeCounts
import Hilbert16.PackageProofs.FiniteSaturation.HeightBlocks
import Hilbert16.PackageProofs.FiniteSaturation.HeightBounds
import Hilbert16.PackageProofs.FiniteSaturation.HeightSelection
import Hilbert16.PackageProofs.FiniteSaturation.LogComparisons
import Hilbert16.PackageProofs.FiniteSaturation.LogarithmicCuts
import Hilbert16.PackageProofs.FiniteSaturation.ProcessedBlocks
import Hilbert16.PackageProofs.FiniteSaturation.ResidualSteps
import Hilbert16.PackageProofs.InsertLogarithm.ConvertedSignature
import Hilbert16.PackageProofs.InsertLogarithm.CoordinatePullback
import Hilbert16.PackageProofs.InsertLogarithm.InsertedSignature
import Hilbert16.PackageProofs.InsertLogarithm.LogRelations
import Hilbert16.PackageProofs.InsertLogarithm.ScalarElimination
import Hilbert16.PackageProofs.InsertLogarithm.ScaleInsertion
import Hilbert16.PackageProofs.LinearReduction.Reduction
import Hilbert16.PackageProofs.OrdinaryPromotion.CoordinateRemoval
import Hilbert16.PackageProofs.OrdinaryPromotion.ExponentTransport
import Hilbert16.PackageProofs.OrdinaryPromotion.OrdinaryProjection
import Hilbert16.PackageProofs.OrdinaryPromotion.ProtectedCuts
import Hilbert16.PackageProofs.OrdinaryPromotion.RetainedCoordinates
import Hilbert16.PackageProofs.OrdinaryPromotion.Scalars
/-!
# Finite saturation and ordinary-coordinate promotion

The selected sequences retain their actual scale values. Refinements name
an order embedding of all old nodes and an exact subsequence map; promotion
also retains every old free coordinate as a free coordinate.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Independent ordinary coordinates and the actual analytic expressions for
current backgrounds on an open chart retaining all scale variables. Keeping
scale variables in the chart allows an ordinary coordinate to be replaced
by its exponential recovery formula without adding an ordinary coordinate.
Source: 02-flags.tex:25–49,94–105,159–188. -/
structure OrdinaryFlag {m k : ℕ} (F : FlagSignature m k) (n : ℕ) where
  sequence : FlagSequence F
  ordinary : ℕ → Space n
  ordinaryLimit : Space n
  ordinary_converges : Tendsto ordinary atTop (𝓝 ordinaryLimit)
  chart : Set (Space (n + m))
  chart_open : IsOpen chart
  selected_inside : ∀ q, Fin.append (ordinary q) (sequence.scale q) ∈ chart
  backgroundValue : Fin m → Space (n + m) → ℝ
  background_analytic : ∀ i, AnalyticOnNhd ℝ (backgroundValue i) chart
  background_identity : ∀ q i, i ∉ Set.range F.freeNode →
    sequence.background q i = backgroundValue i (Fin.append (ordinary q) (sequence.scale q))

/-- A fixed invertible real linear reduction of the original inputs into
large scales and bounded ordinary residuals, on a selected subsequence.
Source: 02-flags.tex:109–118. -/
structure LinearFlagReduction {r : ℕ} (input : ℕ → Space r) where
  scaleCount : ℕ
  ordinaryCount : ℕ
  coordinateChange : Space r ≃L[ℝ] Space (scaleCount + ordinaryCount)
  signature : FlagSignature scaleCount scaleCount
  all_free : ∀ i, i ∈ Set.range signature.freeNode
  flag : OrdinaryFlag signature ordinaryCount
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  exact_coordinates : ∀ q,
    coordinateChange (input (subsequence q)) =
      Fin.append (flag.sequence.scale q) (flag.ordinary q)

/-- A finite flag extension retains every old scale and every old dependent
relation. New scales may be inserted between old nodes.
Source: 02-flags.tex:120–158. -/
structure FlagExtension {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) where
  scaleCount : ℕ
  freeCount : ℕ
  ordinaryCount : ℕ
  signature : FlagSignature scaleCount freeCount
  flag : OrdinaryFlag signature ordinaryCount
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  oldNode : Fin m ↪o Fin scaleCount
  old_scale : ∀ q i, flag.sequence.scale q (oldNode i) =
    A.sequence.scale (subsequence q) i
  old_dependent : ∀ i, i ∉ Set.range F.freeNode →
    oldNode i ∉ Set.range signature.freeNode
  old_background : ∀ q i, i ∉ Set.range F.freeNode →
    flag.sequence.background q (oldNode i) = A.sequence.background (subsequence q) i
  old_coefficient : ∀ i, i ∉ Set.range F.freeNode → ∀ j,
    signature.coefficient (oldNode i) (oldNode j) = F.coefficient i j
  no_new_old_terms : ∀ i, i ∉ Set.range F.freeNode → ∀ j,
    j ∉ Set.range oldNode → signature.coefficient (oldNode i) j = 0

/-- A saturated finite extension whose height blocks remain separated under
every further increasing subsequence. Source: 02-flags.tex:17–23,51–71. -/
structure FlagRefinement {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) extends FlagExtension A where
  saturated : Saturated flag.sequence

/-- Saturation preserves the ordinary coordinates as well as the old scale
values; any new bounded residuals are additional coordinates. -/
structure FlagSaturation {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) extends FlagRefinement A where
  retainedOrdinary : Fin n ↪ Fin ordinaryCount
  retained_values : ∀ q i,
    flag.ordinary q (retainedOrdinary i) = A.ordinary (subsequence q) i

/-- One logarithm insertion creates at most one additional large residual
or one additional bounded ordinary residual, with all old scales fixed.
Source: 02-flags.tex:94–99,120–130. -/
structure LogarithmInsertion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k) extends FlagExtension A where
  scale_count : scaleCount ≤ m + 1
  ordinary_count : ordinaryCount ≤ n + 1
  free_preservation : ∀ i, i ∈ Set.range F.freeNode →
    (oldNode i ∈ Set.range signature.freeNode ↔ i ≠ F.freeNode selected)
  retainedOrdinary : Fin n ↪ Fin ordinaryCount
  retained_values : ∀ q i,
    flag.ordinary q (retainedOrdinary i) = A.ordinary (subsequence q) i
  residual_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, ∀ j,
    j ∉ Set.range oldNode → flag.sequence.scale q j ≤
      C * Real.log (A.sequence.scale (subsequence q) (F.freeNode selected))

/-- The promoted ordinary coordinate is recovered exactly by its exponential
monomial and bounded affine residual. Every other old ordinary coordinate is
retained; the total number of ordinary coordinates does not increase.
Source: 02-flags.tex:159–188. -/
structure OrdinaryPromotion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (coordinate : Fin n) (sign : Bool)
    extends FlagRefinement A where
  old_free : ∀ i, i ∈ Set.range F.freeNode →
    oldNode i ∈ Set.range signature.freeNode
  ordinary_count : ordinaryCount ≤ n
  retainedOrdinary : {i : Fin n // i ≠ coordinate} ↪ Fin ordinaryCount
  retained_values : ∀ q i, flag.ordinary q (retainedOrdinary i) =
    A.ordinary (subsequence q) i.val
  exponent : Space scaleCount
  first : Fin scaleCount
  first_positive : 0 < exponent first
  before_first : ∀ i, i < first → exponent i = 0
  residualLinear : Space ordinaryCount →L[ℝ] ℝ
  residualConstant : ℝ
  recovery : ∀ q,
    A.ordinary (subsequence q) coordinate = lateralSign sign * Real.exp
      (-(∑ i, exponent i * flag.sequence.scale q i) -
        (residualLinear (flag.ordinary q) + residualConstant))

/-- Current dependent scales are reevaluated from the same triangular
relations after arbitrary bounded changes of backgrounds.
Source: 02-flags.tex:192–217. -/
structure RealBackgroundVariation {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) where
  scale : ℕ → Space m → Space m
  positive : ∀ q b i, 0 < scale q b i
  free_fixed : ∀ q b l, scale q b (F.freeNode l) = A.scale q (F.freeNode l)
  dependent : ∀ q b i, i ∉ Set.range F.freeNode →
    Real.log (scale q b i) = ∑ j, F.coefficient i j * scale q b j + b i

/-- Escape is uniform over the whole fixed closed background box. -/
def backgroundVariationFilter (m : ℕ) (M : ℝ) : Filter (ℕ × Space m) :=
  atTop ×ˢ Filter.principal {b | ∀ i, |b i| ≤ M}

/-- Uniform hierarchy and affine leading-term comparison for the actual
reevaluated values, including arbitrary uniformly bounded remainders.
Source: 02-flags.tex:197–259. -/
structure StableBackgroundScales {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (V : RealBackgroundVariation A) where
  divergent : ∀ M : ℝ, 0 ≤ M → ∀ i,
    Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 i)
      (backgroundVariationFilter m M) atTop
  separated : ∀ M : ℝ, 0 ≤ M → ∀ i j, i < j →
    Tendsto (fun t : ℕ × Space m => V.scale t.1 t.2 j / V.scale t.1 t.2 i)
      (backgroundVariationFilter m M) (𝓝 0)
  affine : ∀ M : ℝ, 0 ≤ M → ∀ (c : Fin m → ℝ) (j : Fin m)
    (remainder : ℕ × Space m → ℝ), c j ≠ 0 → (∀ i, i < j → c i = 0) →
    (∃ C : ℝ, ∀ᶠ t in backgroundVariationFilter m M, |remainder t| ≤ C) →
    Tendsto (fun t : ℕ × Space m =>
      ((∑ i, c i * V.scale t.1 t.2 i) + remainder t) / (c j * V.scale t.1 t.2 j))
      (backgroundVariationFilter m M) (𝓝 1)

namespace Packages

/-- Finite linear elimination selects ordered positive unbounded residuals
and bounded ordinary coordinates with an exact invertible change of inputs.
Source: 02-flags.tex:92–118. -/
theorem flag_linear_reduction {r : ℕ} (input : ℕ → Space r) :
    Nonempty (LinearFlagReduction input) := by
  obtain ⟨D⟩ := Hilbert16.PackageProofs.LinearReduction.linear_reduction input
  let F : FlagSignature D.scaleCount D.scaleCount := {
    freeNode := (OrderIso.refl _).toOrderEmbedding
    coefficient := fun _ _ => 0
    triangular := by intros; rfl
    leading := by intro i hi; exact (hi ⟨i, rfl⟩).elim }
  exact ⟨{
    scaleCount := D.scaleCount
    ordinaryCount := D.ordinaryCount
    coordinateChange := D.coordinateChange
    signature := F
    all_free := fun i => ⟨i, rfl⟩
    flag := {
      sequence := {
        scale := D.scale
        positive := D.positive
        diverges := D.diverges
        hierarchy := D.hierarchy
        background := fun _ => 0
        backgroundLimit := 0
        background_converges := tendsto_const_nhds
        exact_dependency := by intro q i hi; exact (hi ⟨i, rfl⟩).elim }
      ordinary := D.ordinary
      ordinaryLimit := D.ordinaryLimit
      ordinary_converges := D.ordinary_converges
      chart := univ
      chart_open := isOpen_univ
      selected_inside := by intros; trivial
      backgroundValue := fun _ _ => 0
      background_analytic := by intro i; exact analyticOnNhd_const
      background_identity := by intro q i hi; exact (hi ⟨i, rfl⟩).elim }
    subsequence := D.subsequence
    strictMono := D.strictMono
    exact_coordinates := D.exact_coordinates }⟩

/-- A single logarithm insertion converts the selected free scale into a
dependent node, with at most one residual of size O(log S).
Source: 02-flags.tex:94–99,120–130. -/
theorem flag_insert_logarithm {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (selected : Fin k) :
    Nonempty (LogarithmInsertion A selected) := by
  classical
  let restrictFlag {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
      (φ : ℕ → ℕ) (hφ : StrictMono φ) : OrdinaryFlag F n := {
    sequence := {
      scale := A.sequence.scale ∘ φ
      positive := fun q i => A.sequence.positive (φ q) i
      diverges := fun i => (A.sequence.diverges i).comp hφ.tendsto_atTop
      hierarchy := fun i j hij => (A.sequence.hierarchy i j hij).comp hφ.tendsto_atTop
      background := A.sequence.background ∘ φ
      backgroundLimit := A.sequence.backgroundLimit
      background_converges := A.sequence.background_converges.comp hφ.tendsto_atTop
      exact_dependency := fun q i hi => A.sequence.exact_dependency (φ q) i hi }
    ordinary := A.ordinary ∘ φ
    ordinaryLimit := A.ordinaryLimit
    ordinary_converges := A.ordinary_converges.comp hφ.tendsto_atTop
    chart := A.chart
    chart_open := A.chart_open
    selected_inside := fun q => A.selected_inside (φ q)
    backgroundValue := A.backgroundValue
    background_analytic := A.background_analytic
    background_identity := fun q i hi => A.background_identity (φ q) i hi }
  let addOrdinary {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
      (b : ℕ → ℝ) (L : ℝ) (hb : Tendsto b atTop (𝓝 L)) : OrdinaryFlag F (n + 1) := by
    let P := Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback (fun i : Fin n => i.castSucc) (id : Fin m → Fin m)
    refine {
      sequence := A.sequence
      ordinary := fun q => Fin.snoc (A.ordinary q) (b q)
      ordinaryLimit := Fin.snoc A.ordinaryLimit L
      ordinary_converges := ?_
      chart := P ⁻¹' A.chart
      chart_open := A.chart_open.preimage P.continuous
      selected_inside := ?_
      backgroundValue := fun i => A.backgroundValue i ∘ P
      background_analytic := ?_
      background_identity := ?_ }
    · apply tendsto_pi_nhds.mpr
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using hb
      · simpa only [Fin.snoc_castSucc] using (tendsto_pi_nhds.mp A.ordinary_converges) j
    · intro q
      change P (Fin.append (Fin.snoc (A.ordinary q) (b q)) (A.sequence.scale q)) ∈ A.chart
      simpa only [P, Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback_append, Function.comp_def, Fin.snoc_castSucc, id_eq] using
        A.selected_inside q
    · intro i x hx
      exact (A.background_analytic i (P x) hx).comp (P.analyticAt x)
    · intro q i hi
      simpa only [Function.comp_def, P, Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback_append, Fin.snoc_castSucc, id_eq] using
        A.background_identity q i hi
  let convertFreeFlag {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
      (anchor : Fin m) (hfree : anchor ∈ Set.range F.freeNode) (c : Space m)
      (hlead : ∃ j, anchor < j ∧ 0 < c j ∧ ∀ l, l < j → c l = 0)
      (b : Space (n + m) → ℝ) (L : ℝ) (hb : AnalyticOnNhd ℝ b A.chart)
      (hconv : Tendsto (fun q => b (Fin.append (A.ordinary q) (A.sequence.scale q))) atTop (𝓝 L))
      (heq : ∀ q, Real.log (A.sequence.scale q anchor) =
        (∑ i, c i * A.sequence.scale q i) + b (Fin.append (A.ordinary q) (A.sequence.scale q))) :
      OrdinaryFlag (Hilbert16.PackageProofs.InsertLogarithm.convertedSignature F anchor hfree c hlead) n := by
    classical
    refine {
      sequence := {
        scale := A.sequence.scale
        positive := A.sequence.positive
        diverges := A.sequence.diverges
        hierarchy := A.sequence.hierarchy
        background := fun q => Function.update (A.sequence.background q) anchor
          (b (Fin.append (A.ordinary q) (A.sequence.scale q)))
        backgroundLimit := Function.update A.sequence.backgroundLimit anchor L
        background_converges := ?_
        exact_dependency := ?_ }
      ordinary := A.ordinary
      ordinaryLimit := A.ordinaryLimit
      ordinary_converges := A.ordinary_converges
      chart := A.chart
      chart_open := A.chart_open
      selected_inside := A.selected_inside
      backgroundValue := Function.update A.backgroundValue anchor b
      background_analytic := ?_
      background_identity := ?_ }
    · apply tendsto_pi_nhds.mpr
      intro i
      by_cases hi : i = anchor
      · subst i
        simpa only [Function.update_self] using hconv
      · simpa only [Function.update_of_ne hi] using
          (tendsto_pi_nhds.mp A.sequence.background_converges) i
    · intro q i hi
      by_cases hia : i = anchor
      · subst i
        simpa only [Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_self] using heq q
      · have hnotfree : i ∉ Set.range F.freeNode := by
          intro hf
          exact hi ((Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free F anchor hfree c hlead i).mpr ⟨hf, hia⟩)
        simpa only [Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_of_ne hia] using
          A.sequence.exact_dependency q i hnotfree
    · intro i
      by_cases hi : i = anchor
      · subst i; simpa only [Function.update_self] using hb
      · simpa only [Function.update_of_ne hi] using A.background_analytic i
    · intro q i hi
      by_cases hia : i = anchor
      · subst i; simp
      · have hnotfree : i ∉ Set.range F.freeNode := by
          intro hf
          exact hi ((Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free F anchor hfree c hlead i).mpr ⟨hf, hia⟩)
        simpa only [Function.update_of_ne hia] using A.background_identity q i hnotfree
  let insertFreeFlag {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
      (R : ℕ → ℝ) (p : Fin (m + 1))
      (hp : ∀ q, 0 < R q) (hd : Tendsto R atTop atTop)
      (hbefore : ∀ i : Fin m, i.val < p.val →
        Tendsto (fun q => R q / A.sequence.scale q i) atTop (𝓝 0))
      (hafter : ∀ i : Fin m, p.val ≤ i.val →
        Tendsto (fun q => A.sequence.scale q i / R q) atTop (𝓝 0)) :
      OrdinaryFlag (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) n := by
    let hierarchy := Hilbert16.PackageProofs.InsertLogarithm.insert_scale_hierarchy A.sequence R p hp hd hbefore hafter
    let P := Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback (id : Fin n → Fin n) p.succAbove
    refine {
      sequence := {
        scale := fun q => p.insertNth (R q) (A.sequence.scale q)
        positive := hierarchy.1
        diverges := hierarchy.2.1
        hierarchy := hierarchy.2.2
        background := fun q => p.insertNth 0 (A.sequence.background q)
        backgroundLimit := p.insertNth 0 A.sequence.backgroundLimit
        background_converges := ?_
        exact_dependency := ?_ }
      ordinary := A.ordinary
      ordinaryLimit := A.ordinaryLimit
      ordinary_converges := A.ordinary_converges
      chart := P ⁻¹' A.chart
      chart_open := A.chart_open.preimage P.continuous
      selected_inside := ?_
      backgroundValue := p.insertNth (fun _ => 0) (fun i => A.backgroundValue i ∘ P)
      background_analytic := ?_
      background_identity := ?_ }
    · apply tendsto_pi_nhds.mpr
      intro i
      refine Fin.succAboveCases p ?_ (fun j => ?_) i
      · simpa only [Fin.insertNth_apply_same] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      · simpa only [Fin.insertNth_apply_succAbove] using
          (tendsto_pi_nhds.mp A.sequence.background_converges) j
    · intro q i hi
      cases i using Fin.succAboveCases p with
      | x => exact (hi (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_new F p)).elim
      | p i =>
        have hold : i ∉ Set.range F.freeNode := fun h => hi ((Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p i).mpr h)
        rw [Fin.sum_univ_succAbove _ p]
        simpa only [Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_coefficient, Hilbert16.PackageProofs.InsertLogarithm.insertedCoefficient, Fin.insertNth_apply_succAbove,
          Fin.insertNth_apply_same, zero_mul, zero_add] using A.sequence.exact_dependency q i hold
    · intro q
      change P (Fin.append (A.ordinary q) (p.insertNth (R q) (A.sequence.scale q))) ∈ A.chart
      simpa only [P, Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback_append, Function.comp_def, id_eq,
        Fin.insertNth_apply_succAbove] using A.selected_inside q
    · intro i
      refine Fin.succAboveCases p ?_ (fun j => ?_) i
      · simpa only [Fin.insertNth_apply_same] using
          (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : Space (n + (m + 1)) => (0 : ℝ)) _)
      · intro x hx
        simpa only [Fin.insertNth_apply_succAbove] using
          (A.background_analytic j (P x) hx).comp (P.analyticAt x)
    · intro q i hi
      cases i using Fin.succAboveCases p with
      | x => exact (hi (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_new F p)).elim
      | p i =>
        have hold : i ∉ Set.range F.freeNode := fun h => hi ((Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p i).mpr h)
        simpa only [Fin.insertNth_apply_succAbove, Function.comp_def, P,
          Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback_append, Fin.insertNth_apply_succAbove, id_eq] using
            A.background_identity q i hold
  obtain ⟨E⟩ := Hilbert16.PackageProofs.InsertLogarithm.scalar_elimination A.sequence.scale
    (fun q => Real.log (A.sequence.scale q (F.freeNode selected)))
    A.sequence.positive A.sequence.diverges A.sequence.hierarchy
  rcases E.residual_kind with ⟨L, hL⟩ | ⟨hp, hd, cut, hcut, hbefore, hafter⟩
  · let anchor := F.freeNode selected
    have hfree : anchor ∈ Set.range F.freeNode := ⟨selected, rfl⟩
    let A0 := restrictFlag A E.subsequence E.strictMono
    let B := addOrdinary A0 (fun q => E.multiplier * E.residual q) (E.multiplier * L)
      (hL.const_mul E.multiplier)
    let b : Space ((n + 1) + m) → ℝ := fun x => x (Fin.castAdd m (Fin.last n))
    have hb : AnalyticOnNhd ℝ b B.chart := fun x _ =>
      (ContinuousLinearMap.proj (Fin.castAdd m (Fin.last n)) : Space ((n + 1) + m) →L[ℝ] ℝ).analyticAt x
    have hbeval : ∀ q, b (Fin.append (B.ordinary q) (B.sequence.scale q)) =
        E.multiplier * E.residual q := by
      intro q
      simp only [b, B, addOrdinary, Fin.append_left, Fin.snoc_last]
    have hconv : Tendsto (fun q => b (Fin.append (B.ordinary q) (B.sequence.scale q)))
        atTop (𝓝 (E.multiplier * L)) := by
      simpa only [hbeval] using hL.const_mul E.multiplier
    have heq : ∀ q, Real.log (B.sequence.scale q anchor) =
        (∑ i, E.coefficient i * B.sequence.scale q i) +
          b (Fin.append (B.ordinary q) (B.sequence.scale q)) := by
      intro q
      rw [hbeval]
      exact E.exact_value q
    have hlead := Hilbert16.PackageProofs.InsertLogarithm.log_relation_leading B.sequence anchor E.coefficient
      (fun q => b (Fin.append (B.ordinary q) (B.sequence.scale q))) (E.multiplier * L) hconv heq
    let G := Hilbert16.PackageProofs.InsertLogarithm.convertedSignature F anchor hfree E.coefficient hlead
    let C := convertFreeFlag B anchor hfree E.coefficient hlead b (E.multiplier * L) hb hconv heq
    refine ⟨{
      scaleCount := m
      freeCount := (Hilbert16.PackageProofs.InsertLogarithm.convertedFreeSet F anchor).card
      ordinaryCount := n + 1
      signature := G
      flag := C
      subsequence := E.subsequence
      strictMono := E.strictMono
      oldNode := (OrderIso.refl _).toOrderEmbedding
      old_scale := by intros; rfl
      old_dependent := ?_
      old_background := ?_
      old_coefficient := ?_
      no_new_old_terms := ?_
      scale_count := Nat.le_succ m
      ordinary_count := le_rfl
      free_preservation := ?_
      retainedOrdinary := ⟨Fin.castSucc, fun _ _ h =>
        Fin.ext (congrArg (fun j : Fin (n + 1) => j.val) h)⟩
      retained_values := ?_
      residual_bound := ?_
    }⟩
    · intro i hi hnew
      exact hi ((Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free F anchor hfree E.coefficient hlead i).mp hnew).1
    · intro q i hi
      have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
      change C.sequence.background q i = _
      simp only [C, convertFreeFlag, Function.update_of_ne hia, B, addOrdinary,
        A0, restrictFlag, Function.comp_def]
    · intro i hi j
      have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
      change G.coefficient i j = _
      simp only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_of_ne hia]
    · intro i hi j hj
      exact (hj ⟨j, rfl⟩).elim
    · intro i hi
      change (i ∈ Set.range G.freeNode ↔ i ≠ anchor)
      simpa only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free, hi, true_and]
    · intro q i
      change C.ordinary q i.castSucc = _
      simp only [C, convertFreeFlag, B, addOrdinary, Fin.snoc_castSucc, A0, restrictFlag,
        Function.comp_def]
    · exact ⟨1, by norm_num, Eventually.of_forall fun q j hj => (hj ⟨j, rfl⟩).elim⟩
  · let anchor := F.freeNode selected
    have hfree : anchor ∈ Set.range F.freeNode := ⟨selected, rfl⟩
    let p : Fin (m + 1) := ⟨cut, Nat.lt_succ_of_le hcut⟩
    let A0 := restrictFlag A E.subsequence E.strictMono
    let B := insertFreeFlag A0 E.residual p hp hd hbefore hafter
    let anchor' := p.succAbove anchor
    have hfree' : anchor' ∈ Set.range (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p).freeNode :=
      (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p anchor).mpr hfree
    let c : Space (m + 1) := p.insertNth E.multiplier E.coefficient
    have hsum : ∀ q, (∑ i, c i * B.sequence.scale q i) =
        E.multiplier * E.residual q +
          ∑ i, E.coefficient i * A.sequence.scale (E.subsequence q) i := by
      intro q
      rw [Fin.sum_univ_succAbove _ p]
      simp only [c, B, insertFreeFlag, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        A0, restrictFlag, Function.comp_def]
    have heq : ∀ q, Real.log (B.sequence.scale q anchor') =
        (∑ i, c i * B.sequence.scale q i) + 0 := by
      intro q
      rw [hsum]
      simpa only [B, insertFreeFlag, anchor', Fin.insertNth_apply_succAbove,
        A0, restrictFlag, Function.comp_def, anchor, add_zero, zero_add, add_comm] using E.exact_value q
    have hlead := Hilbert16.PackageProofs.InsertLogarithm.log_relation_leading B.sequence anchor' c (fun _ => 0)
      0 tendsto_const_nhds heq
    let G := Hilbert16.PackageProofs.InsertLogarithm.convertedSignature (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor' hfree' c hlead
    let C := convertFreeFlag B anchor' hfree' c hlead (fun _ => 0) 0 analyticOnNhd_const
      tendsto_const_nhds heq
    obtain ⟨C0, hC0, hbound⟩ := Hilbert16.PackageProofs.InsertLogarithm.log_relation_scale_bound B.sequence anchor'
      c (fun _ => 0) 0 tendsto_const_nhds heq p
        (by simpa only [c, Fin.insertNth_apply_same] using E.multiplier_ne_zero)
    refine ⟨{
      scaleCount := m + 1
      freeCount := (Hilbert16.PackageProofs.InsertLogarithm.convertedFreeSet (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor').card
      ordinaryCount := n
      signature := G
      flag := C
      subsequence := E.subsequence
      strictMono := E.strictMono
      oldNode := Fin.succAboveOrderEmb p
      old_scale := ?_
      old_dependent := ?_
      old_background := ?_
      old_coefficient := ?_
      no_new_old_terms := ?_
      scale_count := le_rfl
      ordinary_count := Nat.le_succ n
      free_preservation := ?_
      retainedOrdinary := Function.Embedding.refl _
      retained_values := by intros; rfl
      residual_bound := ?_
    }⟩
    · intro q i
      change C.sequence.scale q (p.succAbove i) = _
      simp only [C, convertFreeFlag, B, insertFreeFlag, Fin.insertNth_apply_succAbove,
        A0, restrictFlag, Function.comp_def]
    · intro i hi hnew
      have h := (Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor' hfree' c hlead
        (p.succAbove i)).mp hnew
      exact hi ((Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p i).mp h.1)
    · intro q i hi
      have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
      have hia' : p.succAbove i ≠ anchor' := fun h => hia ((Fin.succAboveOrderEmb p).injective h)
      change C.sequence.background q (p.succAbove i) = _
      simp only [C, convertFreeFlag, Function.update_of_ne hia', B, insertFreeFlag,
        Fin.insertNth_apply_succAbove, A0, restrictFlag, Function.comp_def]
    · intro i hi j
      have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
      have hia' : p.succAbove i ≠ anchor' := fun h => hia ((Fin.succAboveOrderEmb p).injective h)
      change G.coefficient (p.succAbove i) (p.succAbove j) = _
      simp only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_of_ne hia',
        Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_coefficient, Hilbert16.PackageProofs.InsertLogarithm.insertedCoefficient, Fin.insertNth_apply_succAbove]
    · intro i hi j hj
      have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
      have hia' : p.succAbove i ≠ anchor' := fun h => hia ((Fin.succAboveOrderEmb p).injective h)
      change G.coefficient (p.succAbove i) j = 0
      cases j using Fin.succAboveCases p with
      | x =>
        simp only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_of_ne hia',
          Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_coefficient, Hilbert16.PackageProofs.InsertLogarithm.insertedCoefficient, Fin.insertNth_apply_succAbove,
          Fin.insertNth_apply_same]
      | p j => exact (hj ⟨j, rfl⟩).elim
    · intro i hi
      change (p.succAbove i ∈ Set.range G.freeNode ↔ i ≠ anchor)
      simpa only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free, Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old, hi, true_and,
        anchor', ne_eq, Fin.succAbove_right_inj]
    · refine ⟨C0, hC0, ?_⟩
      filter_upwards [hbound] with q hq
      intro j hj
      cases j using Fin.succAboveCases p with
      | x =>
        simpa only [C, convertFreeFlag, B, insertFreeFlag, anchor',
          Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, A0, restrictFlag,
          Function.comp_def] using hq
      | p j => exact (hj ⟨j, rfl⟩).elim

/-- Select the finite height comparisons, insert logarithms, and follow the
finite residual chains to a saturated extension with subsequence-stable
height blocks, without changing any old scale values on the selected
subsequence. Source: 02-flags.tex:17–23,92–158. -/
theorem flag_finite_saturation {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) : Nonempty (FlagSaturation A) := by
  classical
  set_option maxHeartbeats 20000000 in
  set_option maxRecDepth 8192 in
    have original_strong_logarithm_insertion {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (selected : Fin k) :
        ∃ I : LogarithmInsertion A selected,
          (∀ j, j ∉ Set.range I.oldNode → j ∈ Set.range I.signature.freeNode) ∧
          I.ordinaryCount + I.freeCount = n + k := by
      classical
      let restrictFlag {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
          (φ : ℕ → ℕ) (hφ : StrictMono φ) : OrdinaryFlag F n := {
        sequence := {
          scale := A.sequence.scale ∘ φ
          positive := fun q i => A.sequence.positive (φ q) i
          diverges := fun i => (A.sequence.diverges i).comp hφ.tendsto_atTop
          hierarchy := fun i j hij => (A.sequence.hierarchy i j hij).comp hφ.tendsto_atTop
          background := A.sequence.background ∘ φ
          backgroundLimit := A.sequence.backgroundLimit
          background_converges := A.sequence.background_converges.comp hφ.tendsto_atTop
          exact_dependency := fun q i hi => A.sequence.exact_dependency (φ q) i hi }
        ordinary := A.ordinary ∘ φ
        ordinaryLimit := A.ordinaryLimit
        ordinary_converges := A.ordinary_converges.comp hφ.tendsto_atTop
        chart := A.chart
        chart_open := A.chart_open
        selected_inside := fun q => A.selected_inside (φ q)
        backgroundValue := A.backgroundValue
        background_analytic := A.background_analytic
        background_identity := fun q i hi => A.background_identity (φ q) i hi }
      let addOrdinary {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
          (b : ℕ → ℝ) (L : ℝ) (hb : Tendsto b atTop (𝓝 L)) : OrdinaryFlag F (n + 1) := by
        let P := Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback (fun i : Fin n => i.castSucc) (id : Fin m → Fin m)
        refine {
          sequence := A.sequence
          ordinary := fun q => Fin.snoc (A.ordinary q) (b q)
          ordinaryLimit := Fin.snoc A.ordinaryLimit L
          ordinary_converges := ?_
          chart := P ⁻¹' A.chart
          chart_open := A.chart_open.preimage P.continuous
          selected_inside := ?_
          backgroundValue := fun i => A.backgroundValue i ∘ P
          background_analytic := ?_
          background_identity := ?_ }
        · apply tendsto_pi_nhds.mpr
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa only [Fin.snoc_last] using hb
          · simpa only [Fin.snoc_castSucc] using (tendsto_pi_nhds.mp A.ordinary_converges) j
        · intro q
          change P (Fin.append (Fin.snoc (A.ordinary q) (b q)) (A.sequence.scale q)) ∈ A.chart
          simpa only [P, Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback_append, Function.comp_def, Fin.snoc_castSucc, id_eq] using
            A.selected_inside q
        · intro i x hx
          exact (A.background_analytic i (P x) hx).comp (P.analyticAt x)
        · intro q i hi
          simpa only [Function.comp_def, P, Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback_append, Fin.snoc_castSucc, id_eq] using
            A.background_identity q i hi
      let convertFreeFlag {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
          (anchor : Fin m) (hfree : anchor ∈ Set.range F.freeNode) (c : Space m)
          (hlead : ∃ j, anchor < j ∧ 0 < c j ∧ ∀ l, l < j → c l = 0)
          (b : Space (n + m) → ℝ) (L : ℝ) (hb : AnalyticOnNhd ℝ b A.chart)
          (hconv : Tendsto (fun q => b (Fin.append (A.ordinary q) (A.sequence.scale q))) atTop (𝓝 L))
          (heq : ∀ q, Real.log (A.sequence.scale q anchor) =
            (∑ i, c i * A.sequence.scale q i) + b (Fin.append (A.ordinary q) (A.sequence.scale q))) :
          OrdinaryFlag (Hilbert16.PackageProofs.InsertLogarithm.convertedSignature F anchor hfree c hlead) n := by
        classical
        refine {
          sequence := {
            scale := A.sequence.scale
            positive := A.sequence.positive
            diverges := A.sequence.diverges
            hierarchy := A.sequence.hierarchy
            background := fun q => Function.update (A.sequence.background q) anchor
              (b (Fin.append (A.ordinary q) (A.sequence.scale q)))
            backgroundLimit := Function.update A.sequence.backgroundLimit anchor L
            background_converges := ?_
            exact_dependency := ?_ }
          ordinary := A.ordinary
          ordinaryLimit := A.ordinaryLimit
          ordinary_converges := A.ordinary_converges
          chart := A.chart
          chart_open := A.chart_open
          selected_inside := A.selected_inside
          backgroundValue := Function.update A.backgroundValue anchor b
          background_analytic := ?_
          background_identity := ?_ }
        · apply tendsto_pi_nhds.mpr
          intro i
          by_cases hi : i = anchor
          · subst i
            simpa only [Function.update_self] using hconv
          · simpa only [Function.update_of_ne hi] using
              (tendsto_pi_nhds.mp A.sequence.background_converges) i
        · intro q i hi
          by_cases hia : i = anchor
          · subst i
            simpa only [Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_self] using heq q
          · have hnotfree : i ∉ Set.range F.freeNode := by
              intro hf
              exact hi ((Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free F anchor hfree c hlead i).mpr ⟨hf, hia⟩)
            simpa only [Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_of_ne hia] using
              A.sequence.exact_dependency q i hnotfree
        · intro i
          by_cases hi : i = anchor
          · subst i; simpa only [Function.update_self] using hb
          · simpa only [Function.update_of_ne hi] using A.background_analytic i
        · intro q i hi
          by_cases hia : i = anchor
          · subst i; simp
          · have hnotfree : i ∉ Set.range F.freeNode := by
              intro hf
              exact hi ((Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free F anchor hfree c hlead i).mpr ⟨hf, hia⟩)
            simpa only [Function.update_of_ne hia] using A.background_identity q i hnotfree
      let insertFreeFlag {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
          (R : ℕ → ℝ) (p : Fin (m + 1))
          (hp : ∀ q, 0 < R q) (hd : Tendsto R atTop atTop)
          (hbefore : ∀ i : Fin m, i.val < p.val →
            Tendsto (fun q => R q / A.sequence.scale q i) atTop (𝓝 0))
          (hafter : ∀ i : Fin m, p.val ≤ i.val →
            Tendsto (fun q => A.sequence.scale q i / R q) atTop (𝓝 0)) :
          OrdinaryFlag (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) n := by
        let hierarchy := Hilbert16.PackageProofs.InsertLogarithm.insert_scale_hierarchy A.sequence R p hp hd hbefore hafter
        let P := Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback (id : Fin n → Fin n) p.succAbove
        refine {
          sequence := {
            scale := fun q => p.insertNth (R q) (A.sequence.scale q)
            positive := hierarchy.1
            diverges := hierarchy.2.1
            hierarchy := hierarchy.2.2
            background := fun q => p.insertNth 0 (A.sequence.background q)
            backgroundLimit := p.insertNth 0 A.sequence.backgroundLimit
            background_converges := ?_
            exact_dependency := ?_ }
          ordinary := A.ordinary
          ordinaryLimit := A.ordinaryLimit
          ordinary_converges := A.ordinary_converges
          chart := P ⁻¹' A.chart
          chart_open := A.chart_open.preimage P.continuous
          selected_inside := ?_
          backgroundValue := p.insertNth (fun _ => 0) (fun i => A.backgroundValue i ∘ P)
          background_analytic := ?_
          background_identity := ?_ }
        · apply tendsto_pi_nhds.mpr
          intro i
          refine Fin.succAboveCases p ?_ (fun j => ?_) i
          · simpa only [Fin.insertNth_apply_same] using
              (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
          · simpa only [Fin.insertNth_apply_succAbove] using
              (tendsto_pi_nhds.mp A.sequence.background_converges) j
        · intro q i hi
          cases i using Fin.succAboveCases p with
          | x => exact (hi (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_new F p)).elim
          | p i =>
            have hold : i ∉ Set.range F.freeNode := fun h => hi ((Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p i).mpr h)
            rw [Fin.sum_univ_succAbove _ p]
            simpa only [Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_coefficient, Hilbert16.PackageProofs.InsertLogarithm.insertedCoefficient, Fin.insertNth_apply_succAbove,
              Fin.insertNth_apply_same, zero_mul, zero_add] using A.sequence.exact_dependency q i hold
        · intro q
          change P (Fin.append (A.ordinary q) (p.insertNth (R q) (A.sequence.scale q))) ∈ A.chart
          simpa only [P, Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback_append, Function.comp_def, id_eq,
            Fin.insertNth_apply_succAbove] using A.selected_inside q
        · intro i
          refine Fin.succAboveCases p ?_ (fun j => ?_) i
          · simpa only [Fin.insertNth_apply_same] using
              (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : Space (n + (m + 1)) => (0 : ℝ)) _)
          · intro x hx
            simpa only [Fin.insertNth_apply_succAbove] using
              (A.background_analytic j (P x) hx).comp (P.analyticAt x)
        · intro q i hi
          cases i using Fin.succAboveCases p with
          | x => exact (hi (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_new F p)).elim
          | p i =>
            have hold : i ∉ Set.range F.freeNode := fun h => hi ((Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p i).mpr h)
            simpa only [Fin.insertNth_apply_succAbove, Function.comp_def, P,
              Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback_append, Fin.insertNth_apply_succAbove, id_eq] using
                A.background_identity q i hold
      obtain ⟨E⟩ := Hilbert16.PackageProofs.InsertLogarithm.scalar_elimination A.sequence.scale
        (fun q => Real.log (A.sequence.scale q (F.freeNode selected)))
        A.sequence.positive A.sequence.diverges A.sequence.hierarchy
      rcases E.residual_kind with ⟨L, hL⟩ | ⟨hp, hd, cut, hcut, hbefore, hafter⟩
      · let anchor := F.freeNode selected
        have hfree : anchor ∈ Set.range F.freeNode := ⟨selected, rfl⟩
        let A0 := restrictFlag A E.subsequence E.strictMono
        let B := addOrdinary A0 (fun q => E.multiplier * E.residual q) (E.multiplier * L)
          (hL.const_mul E.multiplier)
        let b : Space ((n + 1) + m) → ℝ := fun x => x (Fin.castAdd m (Fin.last n))
        have hb : AnalyticOnNhd ℝ b B.chart := fun x _ =>
          (ContinuousLinearMap.proj (Fin.castAdd m (Fin.last n)) : Space ((n + 1) + m) →L[ℝ] ℝ).analyticAt x
        have hbeval : ∀ q, b (Fin.append (B.ordinary q) (B.sequence.scale q)) =
            E.multiplier * E.residual q := by
          intro q
          simp only [b, B, addOrdinary, Fin.append_left, Fin.snoc_last]
        have hconv : Tendsto (fun q => b (Fin.append (B.ordinary q) (B.sequence.scale q)))
            atTop (𝓝 (E.multiplier * L)) := by
          simpa only [hbeval] using hL.const_mul E.multiplier
        have heq : ∀ q, Real.log (B.sequence.scale q anchor) =
            (∑ i, E.coefficient i * B.sequence.scale q i) +
              b (Fin.append (B.ordinary q) (B.sequence.scale q)) := by
          intro q
          rw [hbeval]
          exact E.exact_value q
        have hlead := Hilbert16.PackageProofs.InsertLogarithm.log_relation_leading B.sequence anchor E.coefficient
          (fun q => b (Fin.append (B.ordinary q) (B.sequence.scale q))) (E.multiplier * L) hconv heq
        let G := Hilbert16.PackageProofs.InsertLogarithm.convertedSignature F anchor hfree E.coefficient hlead
        let C := convertFreeFlag B anchor hfree E.coefficient hlead b (E.multiplier * L) hb hconv heq
        refine ⟨{
          scaleCount := m
          freeCount := (Hilbert16.PackageProofs.InsertLogarithm.convertedFreeSet F anchor).card
          ordinaryCount := n + 1
          signature := G
          flag := C
          subsequence := E.subsequence
          strictMono := E.strictMono
          oldNode := (OrderIso.refl _).toOrderEmbedding
          old_scale := by intros; rfl
          old_dependent := ?_
          old_background := ?_
          old_coefficient := ?_
          no_new_old_terms := ?_
          scale_count := Nat.le_succ m
          ordinary_count := le_rfl
          free_preservation := ?_
          retainedOrdinary := ⟨Fin.castSucc, fun _ _ h =>
            Fin.ext (congrArg (fun j : Fin (n + 1) => j.val) h)⟩
          retained_values := ?_
          residual_bound := ?_
        }, ?_, ?_⟩
        · intro i hi hnew
          exact hi ((Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free F anchor hfree E.coefficient hlead i).mp hnew).1
        · intro q i hi
          have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
          change C.sequence.background q i = _
          simp only [C, convertFreeFlag, Function.update_of_ne hia, B, addOrdinary,
            A0, restrictFlag, Function.comp_def]
        · intro i hi j
          have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
          change G.coefficient i j = _
          simp only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_of_ne hia]
        · intro i hi j hj
          exact (hj ⟨j, rfl⟩).elim
        · intro i hi
          change (i ∈ Set.range G.freeNode ↔ i ≠ anchor)
          simpa only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free, hi, true_and]
        · intro q i
          change C.ordinary q i.castSucc = _
          simp only [C, convertFreeFlag, B, addOrdinary, Fin.snoc_castSucc, A0, restrictFlag,
            Function.comp_def]
        · exact ⟨1, by norm_num, Eventually.of_forall fun q j hj => (hj ⟨j, rfl⟩).elim⟩
        · intro j hj
          exact (hj ⟨j, rfl⟩).elim
        · change n + 1 + (Hilbert16.PackageProofs.InsertLogarithm.convertedFreeSet F anchor).card = n + k
          have hcount := Hilbert16.PackageProofs.FiniteSaturation.converted_free_card F anchor hfree
          omega
      · let anchor := F.freeNode selected
        have hfree : anchor ∈ Set.range F.freeNode := ⟨selected, rfl⟩
        let p : Fin (m + 1) := ⟨cut, Nat.lt_succ_of_le hcut⟩
        let A0 := restrictFlag A E.subsequence E.strictMono
        let B := insertFreeFlag A0 E.residual p hp hd hbefore hafter
        let anchor' := p.succAbove anchor
        have hfree' : anchor' ∈ Set.range (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p).freeNode :=
          (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p anchor).mpr hfree
        let c : Space (m + 1) := p.insertNth E.multiplier E.coefficient
        have hsum : ∀ q, (∑ i, c i * B.sequence.scale q i) =
            E.multiplier * E.residual q +
              ∑ i, E.coefficient i * A.sequence.scale (E.subsequence q) i := by
          intro q
          rw [Fin.sum_univ_succAbove _ p]
          simp only [c, B, insertFreeFlag, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
            A0, restrictFlag, Function.comp_def]
        have heq : ∀ q, Real.log (B.sequence.scale q anchor') =
            (∑ i, c i * B.sequence.scale q i) + 0 := by
          intro q
          rw [hsum]
          simpa only [B, insertFreeFlag, anchor', Fin.insertNth_apply_succAbove,
            A0, restrictFlag, Function.comp_def, anchor, add_zero, zero_add, add_comm] using E.exact_value q
        have hlead := Hilbert16.PackageProofs.InsertLogarithm.log_relation_leading B.sequence anchor' c (fun _ => 0)
          0 tendsto_const_nhds heq
        let G := Hilbert16.PackageProofs.InsertLogarithm.convertedSignature (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor' hfree' c hlead
        let C := convertFreeFlag B anchor' hfree' c hlead (fun _ => 0) 0 analyticOnNhd_const
          tendsto_const_nhds heq
        obtain ⟨C0, hC0, hbound⟩ := Hilbert16.PackageProofs.InsertLogarithm.log_relation_scale_bound B.sequence anchor'
          c (fun _ => 0) 0 tendsto_const_nhds heq p
            (by simpa only [c, Fin.insertNth_apply_same] using E.multiplier_ne_zero)
        refine ⟨{
          scaleCount := m + 1
          freeCount := (Hilbert16.PackageProofs.InsertLogarithm.convertedFreeSet (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor').card
          ordinaryCount := n
          signature := G
          flag := C
          subsequence := E.subsequence
          strictMono := E.strictMono
          oldNode := Fin.succAboveOrderEmb p
          old_scale := ?_
          old_dependent := ?_
          old_background := ?_
          old_coefficient := ?_
          no_new_old_terms := ?_
          scale_count := le_rfl
          ordinary_count := Nat.le_succ n
          free_preservation := ?_
          retainedOrdinary := Function.Embedding.refl _
          retained_values := by intros; rfl
          residual_bound := ?_
        }, ?_, ?_⟩
        · intro q i
          change C.sequence.scale q (p.succAbove i) = _
          simp only [C, convertFreeFlag, B, insertFreeFlag, Fin.insertNth_apply_succAbove,
            A0, restrictFlag, Function.comp_def]
        · intro i hi hnew
          have h := (Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor' hfree' c hlead
            (p.succAbove i)).mp hnew
          exact hi ((Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p i).mp h.1)
        · intro q i hi
          have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
          have hia' : p.succAbove i ≠ anchor' := fun h => hia ((Fin.succAboveOrderEmb p).injective h)
          change C.sequence.background q (p.succAbove i) = _
          simp only [C, convertFreeFlag, Function.update_of_ne hia', B, insertFreeFlag,
            Fin.insertNth_apply_succAbove, A0, restrictFlag, Function.comp_def]
        · intro i hi j
          have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
          have hia' : p.succAbove i ≠ anchor' := fun h => hia ((Fin.succAboveOrderEmb p).injective h)
          change G.coefficient (p.succAbove i) (p.succAbove j) = _
          simp only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_of_ne hia',
            Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_coefficient, Hilbert16.PackageProofs.InsertLogarithm.insertedCoefficient, Fin.insertNth_apply_succAbove]
        · intro i hi j hj
          have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
          have hia' : p.succAbove i ≠ anchor' := fun h => hia ((Fin.succAboveOrderEmb p).injective h)
          change G.coefficient (p.succAbove i) j = 0
          cases j using Fin.succAboveCases p with
          | x =>
            simp only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_of_ne hia',
              Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_coefficient, Hilbert16.PackageProofs.InsertLogarithm.insertedCoefficient, Fin.insertNth_apply_succAbove,
              Fin.insertNth_apply_same]
          | p j => exact (hj ⟨j, rfl⟩).elim
        · intro i hi
          change (p.succAbove i ∈ Set.range G.freeNode ↔ i ≠ anchor)
          simpa only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free, Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old, hi, true_and,
            anchor', ne_eq, Fin.succAbove_right_inj]
        · refine ⟨C0, hC0, ?_⟩
          filter_upwards [hbound] with q hq
          intro j hj
          cases j using Fin.succAboveCases p with
          | x =>
            simpa only [C, convertFreeFlag, B, insertFreeFlag, anchor',
              Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, A0, restrictFlag,
              Function.comp_def] using hq
          | p j => exact (hj ⟨j, rfl⟩).elim
        · intro j hj
          cases j using Fin.succAboveCases p with
          | x =>
            exact (Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free
              (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor' hfree' c hlead p).mpr
              ⟨Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_new F p,
                fun h => (Fin.succAbove_ne p anchor) h.symm⟩
          | p j => exact (hj ⟨j, rfl⟩).elim
        · change n + (Hilbert16.PackageProofs.InsertLogarithm.convertedFreeSet
            (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor').card = n + k
          have hconverted := Hilbert16.PackageProofs.FiniteSaturation.converted_free_card
            (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor' hfree'
          have hinserted := Hilbert16.PackageProofs.FiniteSaturation.inserted_free_card F p
          omega


    let original_ordinary_reindex {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (σ : ℕ → ℕ) (hσ : StrictMono σ) : OrdinaryFlag F n := {
      sequence := A.sequence.reindex σ hσ
      ordinary := A.ordinary ∘ σ
      ordinaryLimit := A.ordinaryLimit
      ordinary_converges := A.ordinary_converges.comp hσ.tendsto_atTop
      chart := A.chart
      chart_open := A.chart_open
      selected_inside := fun q => A.selected_inside (σ q)
      backgroundValue := A.backgroundValue
      background_analytic := A.background_analytic
      background_identity := fun q i hi => A.background_identity (σ q) i hi }

    let RetainingData {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) : Type :=
      Σ E : FlagExtension A, {r : Fin n ↪ Fin E.ordinaryCount //
        ∀ q i, E.flag.ordinary q (r i) = A.ordinary (E.subsequence q) i}

    let retaining_refl {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) : RetainingData A :=
      ⟨{
        scaleCount := m
        freeCount := k
        ordinaryCount := n
        signature := F
        flag := A
        subsequence := id
        strictMono := strictMono_id
        oldNode := (OrderIso.refl _).toOrderEmbedding
        old_scale := by intros; rfl
        old_dependent := by intros; assumption
        old_background := by intros; rfl
        old_coefficient := by intros; rfl
        no_new_old_terms := by intro i hi j hj; exact (hj ⟨j, rfl⟩).elim },
        Function.Embedding.refl _, by intros; rfl⟩

    let retaining_restrict {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (σ : ℕ → ℕ) (hσ : StrictMono σ) : RetainingData A :=
      ⟨{
        scaleCount := m
        freeCount := k
        ordinaryCount := n
        signature := F
        flag := original_ordinary_reindex A σ hσ
        subsequence := σ
        strictMono := hσ
        oldNode := (OrderIso.refl _).toOrderEmbedding
        old_scale := by intros; rfl
        old_dependent := by intros; assumption
        old_background := by intros; rfl
        old_coefficient := by intros; rfl
        no_new_old_terms := by intro i hi j hj; exact (hj ⟨j, rfl⟩).elim },
        Function.Embedding.refl _, by intros; rfl⟩

    let retaining_insertion {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {selected : Fin k} (I : LogarithmInsertion A selected) :
        RetainingData A :=
      ⟨I.toFlagExtension, I.retainedOrdinary, I.retained_values⟩

    let retaining_trans {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} (E : RetainingData A) (D : RetainingData E.1.flag) :
        RetainingData A :=
      ⟨{
        scaleCount := D.1.scaleCount
        freeCount := D.1.freeCount
        ordinaryCount := D.1.ordinaryCount
        signature := D.1.signature
        flag := D.1.flag
        subsequence := E.1.subsequence ∘ D.1.subsequence
        strictMono := E.1.strictMono.comp D.1.strictMono
        oldNode := E.1.oldNode.trans D.1.oldNode
        old_scale := by
          intro q i
          rw [RelEmbedding.coe_trans, Function.comp_apply, D.1.old_scale, E.1.old_scale]
          rfl
        old_dependent := fun i hi => D.1.old_dependent (E.1.oldNode i) (E.1.old_dependent i hi)
        old_background := by
          intro q i hi
          rw [RelEmbedding.coe_trans, Function.comp_apply,
            D.1.old_background q (E.1.oldNode i) (E.1.old_dependent i hi), E.1.old_background _ i hi]
          rfl
        old_coefficient := by
          intro i hi j
          rw [RelEmbedding.coe_trans, Function.comp_apply, Function.comp_apply,
            D.1.old_coefficient (E.1.oldNode i) (E.1.old_dependent i hi), E.1.old_coefficient i hi j]
        no_new_old_terms := by
          intro i hi j hj
          exact Hilbert16.PackageProofs.FiniteSaturation.no_new_terms_comp E.1.oldNode D.1.oldNode E.1.signature.coefficient
            D.1.signature.coefficient (fun a => a ∉ Set.range F.freeNode)
            (fun a => a ∉ Set.range E.1.signature.freeNode) E.1.old_dependent
            D.1.old_coefficient E.1.no_new_old_terms D.1.no_new_old_terms i hi j hj },
        E.2.val.trans D.2.val, by
          intro q i
          change D.1.flag.ordinary q (D.2.val (E.2.val i)) =
            A.ordinary (E.1.subsequence (D.1.subsequence q)) i
          exact (D.2.property q (E.2.val i)).trans (E.2.property (D.1.subsequence q) i)⟩

    let ControlledData {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (T : ℕ → ℝ) (E : RetainingData A) : Prop :=
      E.1.ordinaryCount + E.1.freeCount = n + k ∧
        ∀ j, j ∉ Set.range E.1.signature.freeNode →
          (∃ i, i ∉ Set.range F.freeNode ∧ E.1.oldNode i = j) ∨
          (Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => E.1.flag.sequence.scale q j) (T ∘ E.1.subsequence) ∧
            ∃ N, Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => E.1.flag.sequence.scale q j) (T ∘ E.1.subsequence) N)

    have controlled_refl {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (T : ℕ → ℝ) : ControlledData A T (retaining_refl A) :=
      ⟨rfl, fun j hj => Or.inl ⟨j, hj, rfl⟩⟩

    have controlled_restrict {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (T : ℕ → ℝ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
        ControlledData A T (retaining_restrict A σ hσ) :=
      ⟨rfl, fun j hj => Or.inl ⟨j, hj, rfl⟩⟩

    have controlled_trans {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {T : ℕ → ℝ} (E : RetainingData A)
        (D : RetainingData E.1.flag) (hE : ControlledData A T E)
        (hD : ControlledData E.1.flag (T ∘ E.1.subsequence) D) :
        ControlledData A T (retaining_trans E D) := by
      refine ⟨hD.1.trans hE.1, ?_⟩
      intro j hj
      rcases hD.2 j hj with ⟨i, hi, rfl⟩ | hnew
      · rcases hE.2 i hi with ⟨a, ha, hmap⟩ | ⟨hlower, N, hheight⟩
        · exact Or.inl ⟨a, ha, congrArg D.1.oldNode hmap⟩
        · exact Or.inr ⟨Hilbert16.PackageProofs.FiniteSaturation.retained_lowerLog (f := fun q => E.1.flag.sequence.scale q i)
            D.1.subsequence D.1.strictMono (fun q => D.1.old_scale q i) hlower,
            N, Hilbert16.PackageProofs.FiniteSaturation.retained_height_bound (f := fun q => E.1.flag.sequence.scale q i)
            D.1.subsequence D.1.strictMono (fun q => D.1.old_scale q i) hheight⟩
      · exact Or.inr hnew

    have controlled_insertion {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {selected : Fin k} (I : LogarithmInsertion A selected)
        (hnew : ∀ j, j ∉ Set.range I.oldNode → j ∈ Set.range I.signature.freeNode)
        (hbalance : I.ordinaryCount + I.freeCount = n + k) {T : ℕ → ℝ} {N : ℕ}
        (hlower : Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => A.sequence.scale q (F.freeNode selected)) T)
        (hheight : Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T N) :
        ControlledData A T (retaining_insertion I) := by
      refine ⟨hbalance, ?_⟩
      intro j hj
      by_cases hold : j ∈ Set.range I.oldNode
      · obtain ⟨i, rfl⟩ := hold
        by_cases hi : i ∈ Set.range F.freeNode
        · have hsame : i = F.freeNode selected := by
            by_contra hne
            exact hj ((I.free_preservation i hi).mpr hne)
          subst i
          exact Or.inr ⟨Hilbert16.PackageProofs.FiniteSaturation.retained_lowerLog (f := fun q => A.sequence.scale q (F.freeNode selected))
            I.subsequence I.strictMono (fun q => I.old_scale q (F.freeNode selected)) hlower,
            N, Hilbert16.PackageProofs.FiniteSaturation.retained_height_bound (f := fun q => A.sequence.scale q (F.freeNode selected))
            I.subsequence I.strictMono (fun q => I.old_scale q (F.freeNode selected)) hheight⟩
        · exact Or.inl ⟨i, hi, rfl⟩
      · exact (hj (hnew j hold)).elim

    let ResolvedData {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (selected : Fin k) (T : ℕ → ℝ) (E : RetainingData A) : Prop :=
      ControlledData A T E ∧
        (∀ i, i ∈ Set.range F.freeNode → i ≠ F.freeNode selected →
          E.1.oldNode i ∈ Set.range E.1.signature.freeNode) ∧
        (Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => A.sequence.scale q (F.freeNode selected)) T →
          E.1.oldNode (F.freeNode selected) ∈ Set.range E.1.signature.freeNode) ∧
        ∀ j, j ∈ Set.range E.1.signature.freeNode →
          (∃ i, i ∈ Set.range F.freeNode ∧ i ≠ F.freeNode selected ∧ E.1.oldNode i = j) ∨
          Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j) (T ∘ E.1.subsequence)

    have resolved_stop {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (selected : Fin k) (T : ℕ → ℝ)
        (hsmall : Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => A.sequence.scale q (F.freeNode selected)) T) :
        ResolvedData A selected T (retaining_refl A) := by
      refine ⟨controlled_refl A T, fun _ hi _ => hi, fun _ => ⟨selected, rfl⟩, ?_⟩
      intro j hj
      by_cases hsame : j = F.freeNode selected
      · subst j
        exact Or.inr hsmall
      · exact Or.inl ⟨j, hj, hsame, rfl⟩

    have resolved_prepend {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (selected : Fin k) (T : ℕ → ℝ)
        (σ : ℕ → ℕ) (hσ : StrictMono σ)
        (D : RetainingData (original_ordinary_reindex A σ hσ))
        (hD : ResolvedData (original_ordinary_reindex A σ hσ) selected (T ∘ σ) D) :
        ResolvedData A selected T (retaining_trans (retaining_restrict A σ hσ) D) :=
      ⟨controlled_trans _ _ (controlled_restrict A T σ hσ) hD.1, hD.2.1,
        fun hsmall => hD.2.2.1 (hsmall.subsequence σ hσ), hD.2.2.2⟩

    have resolved_finish {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {selected : Fin k} (I : LogarithmInsertion A selected)
        (hnew : ∀ j, j ∉ Set.range I.oldNode → j ∈ Set.range I.signature.freeNode)
        (hbalance : I.ordinaryCount + I.freeCount = n + k) {T : ℕ → ℝ} {N : ℕ}
        (hT : Tendsto T atTop atTop)
        (hlower : Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => A.sequence.scale q (F.freeNode selected)) T)
        (hheight : Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T N)
        (hsmall : ∀ j, j ∉ Set.range I.oldNode →
          Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => I.flag.sequence.scale q j) (T ∘ I.subsequence)) :
        ResolvedData A selected T (retaining_insertion I) := by
      refine ⟨controlled_insertion I hnew hbalance hlower hheight,
        fun i hi hne => (I.free_preservation i hi).mpr hne,
        fun h => (hlower.not_smallLog hT h).elim, ?_⟩
      intro j hj
      by_cases hold : j ∈ Set.range I.oldNode
      · obtain ⟨i, rfl⟩ := hold
        have hi : i ∈ Set.range F.freeNode := by
          by_contra hn
          exact I.old_dependent i hn hj
        exact Or.inl ⟨i, hi, (I.free_preservation i hi).mp hj, rfl⟩
      · exact Or.inr (hsmall j hold)

    have resolved_descend {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {selected : Fin k} (I : LogarithmInsertion A selected)
        (hnew : ∀ j, j ∉ Set.range I.oldNode → j ∈ Set.range I.signature.freeNode)
        (hbalance : I.ordinaryCount + I.freeCount = n + k) {T : ℕ → ℝ} {N : ℕ}
        (hT : Tendsto T atTop atTop)
        (hlower : Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => A.sequence.scale q (F.freeNode selected)) T)
        (hheight : Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T N)
        (fresh : Fin I.scaleCount) (hfresh : fresh ∉ Set.range I.oldNode)
        (child : Fin I.freeCount) (hchild : I.signature.freeNode child = fresh)
        (D : RetainingData I.flag) (hD : ResolvedData I.flag child (T ∘ I.subsequence) D) :
        ResolvedData A selected T (retaining_trans (retaining_insertion I) D) := by
      refine ⟨controlled_trans _ _ (controlled_insertion I hnew hbalance hlower hheight) hD.1,
        ?_, fun h => (hlower.not_smallLog hT h).elim, ?_⟩
      · intro i hi hne
        have hfree := (I.free_preservation i hi).mpr hne
        apply hD.2.1 (I.oldNode i) hfree
        intro heq
        exact hfresh ⟨i, heq.trans hchild⟩
      · intro j hj
        rcases hD.2.2.2 j hj with ⟨a, ha, hne, hmap⟩ | hsmall
        · have hold : a ∈ Set.range I.oldNode := by
            by_contra hnot
            exact hne ((Hilbert16.PackageProofs.FiniteSaturation.outside_range_unique I.oldNode.toEmbedding I.scale_count hnot hfresh).trans
              hchild.symm)
          obtain ⟨i, hi⟩ := hold
          have hfree : I.oldNode i ∈ Set.range I.signature.freeNode := hi.symm ▸ ha
          have hiold : i ∈ Set.range F.freeNode := by
            by_contra hn
            exact I.old_dependent i hn hfree
          exact Or.inl ⟨i, hiold, (I.free_preservation i hiold).mp hfree,
            (congrArg D.1.oldNode hi).trans hmap⟩
        · exact Or.inr hsmall

    have original_resolve_free_node (N : ℕ) :
        ∀ {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
          (selected : Fin k) (T : ℕ → ℝ), Tendsto T atTop atTop →
          Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T N →
          ∃ E : RetainingData A, ResolvedData A selected T E := by
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro m k n F A selected T hT hheight
        obtain ⟨σ, hσ, hsmall | hlower⟩ := Hilbert16.PackageProofs.FiniteSaturation.select_log_comparison
          (A.sequence.diverges (F.freeNode selected)) hT
        · let B := original_ordinary_reindex A σ hσ
          exact ⟨retaining_trans (retaining_restrict A σ hσ) (retaining_refl B),
            resolved_prepend A selected T σ hσ (retaining_refl B)
              (resolved_stop B selected (T ∘ σ) hsmall)⟩
        · let B := original_ordinary_reindex A σ hσ
          have hTB : Tendsto (T ∘ σ) atTop atTop := hT.comp hσ.tendsto_atTop
          have hheightB : Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => B.sequence.scale q (F.freeNode selected))
              (T ∘ σ) N := hheight.subsequence σ hσ
          obtain ⟨I, hnew, hbalance⟩ := original_strong_logarithm_insertion B selected
          have hresidual (j : Fin I.scaleCount) (hj : j ∉ Set.range I.oldNode) :
              ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop,
                I.flag.sequence.scale q j ≤ C * Real.log (B.sequence.scale (I.subsequence q)
                  (F.freeNode selected)) := by
            obtain ⟨C, hC, hbound⟩ := I.residual_bound
            exact ⟨C, hC, hbound.mono (fun _ h => h j hj)⟩
          cases N with
          | zero =>
            have hstop := fun j hj => Hilbert16.PackageProofs.FiniteSaturation.reindexed_residual_smallLog I.subsequence I.strictMono
              (fun q => B.sequence.positive q (F.freeNode selected)) (I.flag.sequence.diverges j)
              hTB hheightB (hresidual j hj)
            exact ⟨retaining_trans (retaining_restrict A σ hσ) (retaining_insertion I),
              resolved_prepend A selected T σ hσ (retaining_insertion I)
                (resolved_finish I hnew hbalance hTB hlower hheightB hstop)⟩
          | succ N =>
            by_cases hwork : ∃ j, j ∉ Set.range I.oldNode
            · obtain ⟨fresh, hfresh⟩ := hwork
              obtain ⟨child, hchild⟩ := hnew fresh hfresh
              have hchildHeight : Hilbert16.PackageProofs.FiniteSaturation.HeightBound
                  (fun q => I.flag.sequence.scale q (I.signature.freeNode child))
                  ((T ∘ σ) ∘ I.subsequence) N := by
                rw [hchild]
                exact Hilbert16.PackageProofs.FiniteSaturation.reindexed_residual_height I.subsequence I.strictMono
                  (fun q => B.sequence.positive q (F.freeNode selected)) hTB hheightB
                  (hresidual fresh hfresh)
              obtain ⟨D, hD⟩ := ih N (Nat.lt_succ_self N) I.flag child
                ((T ∘ σ) ∘ I.subsequence) (hTB.comp I.strictMono.tendsto_atTop) hchildHeight
              exact ⟨retaining_trans (retaining_restrict A σ hσ)
                  (retaining_trans (retaining_insertion I) D),
                resolved_prepend A selected T σ hσ _
                  (resolved_descend I hnew hbalance hTB hlower hheightB fresh hfresh child hchild D hD)⟩
            · exact ⟨retaining_trans (retaining_restrict A σ hσ) (retaining_insertion I),
                resolved_prepend A selected T σ hσ _
                  (resolved_finish I hnew hbalance hTB hlower hheightB
                    (fun j hj => (hwork ⟨j, hj⟩).elim))⟩

    have resolved_preserves_small {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {selected : Fin k} {T : ℕ → ℝ} {E : RetainingData A}
        (hE : ResolvedData A selected T E) (i : Fin m) (hi : i ∈ Set.range F.freeNode)
        (hsmall : Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => A.sequence.scale q i) T) :
        E.1.oldNode i ∈ Set.range E.1.signature.freeNode := by
      by_cases hsame : i = F.freeNode selected
      · subst i
        exact hE.2.2.1 hsmall
      · exact hE.2.1 i hi hsame


    let ResolvedSetData {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (roots : Finset (Fin m)) (T : ℕ → ℝ)
        (E : RetainingData A) : Prop :=
      ControlledData A T E ∧
        (∀ i, i ∈ Set.range F.freeNode → i ∉ roots →
          E.1.oldNode i ∈ Set.range E.1.signature.freeNode) ∧
        (∀ i, i ∈ Set.range F.freeNode → Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => A.sequence.scale q i) T →
          E.1.oldNode i ∈ Set.range E.1.signature.freeNode) ∧
        ∀ j, j ∈ Set.range E.1.signature.freeNode →
          (∃ i, i ∈ Set.range F.freeNode ∧ i ∉ roots ∧ E.1.oldNode i = j) ∨
          Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j) (T ∘ E.1.subsequence)

    have resolved_set_empty {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (T : ℕ → ℝ) :
        ResolvedSetData A ∅ T (retaining_refl A) :=
      ⟨controlled_refl A T, fun _ hi _ => hi, fun _ hi _ => hi,
        fun j hj => Or.inl ⟨j, hj, Finset.notMem_empty j, rfl⟩⟩

    have resolved_set_add_dependent {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {roots : Finset (Fin m)} {T : ℕ → ℝ}
        (E : RetainingData A) (hE : ResolvedSetData A roots T E)
        (a : Fin m) (ha : a ∉ Set.range F.freeNode) :
        ResolvedSetData A (insert a roots) T E := by
      refine ⟨hE.1, ?_, hE.2.2.1, ?_⟩
      · intro i hi hnot
        exact hE.2.1 i hi (fun himem => hnot (Finset.mem_insert_of_mem himem))
      · intro j hj
        rcases hE.2.2.2 j hj with ⟨i, hi, hnot, hmap⟩ | hsmall
        · refine Or.inl ⟨i, hi, ?_, hmap⟩
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun hia => ha (hia ▸ hi), hnot⟩
        · exact Or.inr hsmall

    have resolved_set_add_free {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {roots : Finset (Fin m)} {T : ℕ → ℝ}
        (E : RetainingData A) (hE : ResolvedSetData A roots T E) (a : Fin m)
        (selected : Fin E.1.freeCount)
        (hselected : E.1.signature.freeNode selected = E.1.oldNode a)
        (D : RetainingData E.1.flag)
        (hD : ResolvedData E.1.flag selected (T ∘ E.1.subsequence) D) :
        ResolvedSetData A (insert a roots) T (retaining_trans E D) := by
      refine ⟨controlled_trans E D hE.1 hD.1, ?_, ?_, ?_⟩
      · intro i hi hnot
        have hnot' : i ∉ roots := fun himem => hnot (Finset.mem_insert_of_mem himem)
        apply hD.2.1 (E.1.oldNode i) (hE.2.1 i hi hnot')
        intro heq
        have hia : i = a := E.1.oldNode.injective (heq.trans hselected)
        exact hnot (Finset.mem_insert.mpr (Or.inl hia))
      · intro i hi hsmall
        exact resolved_preserves_small hD (E.1.oldNode i) (hE.2.2.1 i hi hsmall)
          (Hilbert16.PackageProofs.FiniteSaturation.retained_smallLog (f := fun q => A.sequence.scale q i)
            E.1.subsequence E.1.strictMono (fun q => E.1.old_scale q i) hsmall)
      · intro j hj
        rcases hD.2.2.2 j hj with ⟨b, hb, hne, hmap⟩ | hsmall
        · rcases hE.2.2.2 b hb with ⟨i, hi, hnot, hiMap⟩ | hsmall
          · refine Or.inl ⟨i, hi, ?_, (congrArg D.1.oldNode hiMap).trans hmap⟩
            simp only [Finset.mem_insert, not_or]
            refine ⟨?_, hnot⟩
            intro hia
            subst i
            exact hne (hiMap.symm.trans hselected.symm)
          · right
            change Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => D.1.flag.sequence.scale q j)
              ((T ∘ E.1.subsequence) ∘ D.1.subsequence)
            rw [← hmap]
            exact Hilbert16.PackageProofs.FiniteSaturation.retained_smallLog (f := fun q => E.1.flag.sequence.scale q b)
              D.1.subsequence D.1.strictMono (fun q => D.1.old_scale q b) hsmall
        · exact Or.inr hsmall

    have original_resolve_free_set {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
        (roots : Finset (Fin m)) :
        (∀ i ∈ roots, i ∈ Set.range F.freeNode →
          ∃ N : ℕ, Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => A.sequence.scale q i) T N) →
        ∃ E : RetainingData A, ResolvedSetData A roots T E := by
      classical
      induction roots using Finset.induction_on with
      | empty => intro _; exact ⟨retaining_refl A, resolved_set_empty A T⟩
      | @insert a roots ha ih =>
        intro hheight
        obtain ⟨E, hE⟩ := ih (fun i hi => hheight i (Finset.mem_insert_of_mem hi))
        by_cases hfree : a ∈ Set.range F.freeNode
        · obtain ⟨selected, hselected⟩ := hE.2.1 a hfree ha
          obtain ⟨N, hN⟩ := hheight a (Finset.mem_insert_self a roots) hfree
          have hselectedHeight : Hilbert16.PackageProofs.FiniteSaturation.HeightBound
              (fun q => E.1.flag.sequence.scale q (E.1.signature.freeNode selected))
              (T ∘ E.1.subsequence) N := by
            rw [hselected]
            exact Hilbert16.PackageProofs.FiniteSaturation.retained_height_bound (f := fun q => A.sequence.scale q a)
              E.1.subsequence E.1.strictMono (fun q => E.1.old_scale q a) hN
          obtain ⟨D, hD⟩ := original_resolve_free_node N E.1.flag selected (T ∘ E.1.subsequence)
            (hT.comp E.1.strictMono.tendsto_atTop) hselectedHeight
          exact ⟨retaining_trans E D, resolved_set_add_free E hE a selected hselected D hD⟩
        · exact ⟨E, resolved_set_add_dependent E hE a hfree⟩

    have original_block_roots_resolved {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (reference : Fin m) :
        ∃ E : RetainingData A,
          ResolvedSetData A (Hilbert16.PackageProofs.FiniteSaturation.heightBlockRoots A.sequence reference)
            (fun q => A.sequence.scale q reference) E := by
      exact original_resolve_free_set A (fun q => A.sequence.scale q reference)
        (A.sequence.diverges reference) (Hilbert16.PackageProofs.FiniteSaturation.heightBlockRoots A.sequence reference)
        (fun i hi _ => Hilbert16.PackageProofs.FiniteSaturation.heightBound_of_sameHeight (Hilbert16.PackageProofs.FiniteSaturation.mem_heightBlockRoots.mp hi))

    have resolved_set_post_restriction {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {roots : Finset (Fin m)} {T : ℕ → ℝ}
        (E : RetainingData A) (hE : ResolvedSetData A roots T E)
        (σ : ℕ → ℕ) (hσ : StrictMono σ) :
        ResolvedSetData A roots T (retaining_trans E (retaining_restrict E.1.flag σ hσ)) := by
      refine ⟨controlled_trans _ _ hE.1
        (controlled_restrict E.1.flag (T ∘ E.1.subsequence) σ hσ), hE.2.1, hE.2.2.1, ?_⟩
      intro j hj
      rcases hE.2.2.2 j hj with hold | hsmall
      · exact Or.inl hold
      · exact Or.inr (hsmall.subsequence σ hσ)

    have controlled_dependent_class {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {reference : Fin m}
        (E : RetainingData A)
        (hE : ControlledData A (fun q => A.sequence.scale q reference) E)
        (j : Fin E.1.scaleCount) (hj : j ∉ Set.range E.1.signature.freeNode) :
        (∃ i, i ∉ Set.range F.freeNode ∧ E.1.oldNode i = j) ∨
          SameHeight E.1.flag.sequence j (E.1.oldNode reference) := by
      rcases hE.2 j hj with hold | ⟨hlower, N, hheight⟩
      · exact Or.inl hold
      · right
        apply Hilbert16.PackageProofs.FiniteSaturation.sameHeight_of_heightBound_lowerLog (N := N)
        · simpa only [E.1.old_scale, Function.comp_def] using hheight
        · simpa only [E.1.old_scale, Function.comp_def] using hlower

    have original_resolve_height_block {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (hA : HeightSeparated A.sequence) (reference : Fin m) :
        ∃ E : RetainingData A,
          ResolvedSetData A (Hilbert16.PackageProofs.FiniteSaturation.heightBlockRoots A.sequence reference)
            (fun q => A.sequence.scale q reference) E ∧
          HeightSeparated E.1.flag.sequence ∧
          ∀ j, j ∈ Set.range E.1.signature.freeNode →
            SameHeight E.1.flag.sequence j (E.1.oldNode reference) →
            Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j)
              (fun q => E.1.flag.sequence.scale q (E.1.oldNode reference)) := by
      obtain ⟨E, hE⟩ := original_block_roots_resolved A reference
      obtain ⟨σ, hσ, hselected⟩ := Hilbert16.PackageProofs.FiniteSaturation.exists_heightSeparated_subsequence E.1.flag.sequence
      let D := retaining_trans E (retaining_restrict E.1.flag σ hσ)
      have hD := resolved_set_post_restriction E hE σ hσ
      refine ⟨D, hD, hselected, ?_⟩
      intro j hj hclass
      rcases hD.2.2.2 j hj with ⟨i, hi, houtside, hmap⟩ | hsmall
      · have hsame : SameHeight A.sequence i reference :=
          (Hilbert16.PackageProofs.FiniteSaturation.retained_selected_height_iff A.sequence D.1.flag.sequence D.1.oldNode
            D.1.subsequence D.1.strictMono D.1.old_scale hA i reference).mp (hmap.symm ▸ hclass)
        exact (houtside (Hilbert16.PackageProofs.FiniteSaturation.mem_heightBlockRoots.mpr hsame)).elim
      · simpa only [D.1.old_scale, Function.comp_def] using hsmall

    have resolved_height_block_cut {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} (hA : HeightSeparated A.sequence) (reference : Fin m)
        {roots : Finset (Fin m)} (E : RetainingData A)
        (hE : ResolvedSetData A roots (fun q => A.sequence.scale q reference) E)
        (hold : ∀ i, i ∉ Set.range F.freeNode → SameHeight A.sequence i reference →
          Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => A.sequence.scale q i) (fun q => A.sequence.scale q reference))
        (hfree : ∀ j, j ∈ Set.range E.1.signature.freeNode →
          SameHeight E.1.flag.sequence j (E.1.oldNode reference) →
          Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j)
            (fun q => E.1.flag.sequence.scale q (E.1.oldNode reference)))
        (i j : Fin E.1.scaleCount) (hi : i ∉ Set.range E.1.signature.freeNode)
        (hj : j ∈ Set.range E.1.signature.freeNode)
        (hiClass : SameHeight E.1.flag.sequence i (E.1.oldNode reference))
        (hijClass : SameHeight E.1.flag.sequence i j) :
        i < j ∧ Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j)
          (fun q => E.1.flag.sequence.scale q i) := by
      have hjClass := Hilbert16.PackageProofs.FiniteSaturation.sameHeight_transitive ⟨hijClass.2, hijClass.1⟩ hiClass
      have hlower : Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => E.1.flag.sequence.scale q i)
          (fun q => E.1.flag.sequence.scale q (E.1.oldNode reference)) := by
        rcases hE.1.2 i hi with ⟨a, ha, rfl⟩ | ⟨hlower, _⟩
        · have hclass := (Hilbert16.PackageProofs.FiniteSaturation.retained_selected_height_iff A.sequence E.1.flag.sequence E.1.oldNode
            E.1.subsequence E.1.strictMono E.1.old_scale hA a reference).mp hiClass
          have htransport := Hilbert16.PackageProofs.FiniteSaturation.retained_lowerLog (f := fun q => A.sequence.scale q a)
            E.1.subsequence E.1.strictMono (fun q => E.1.old_scale q a) (hold a ha hclass)
          simpa only [E.1.old_scale, Function.comp_def] using htransport
        · simpa only [E.1.old_scale, Function.comp_def] using hlower
      exact Hilbert16.PackageProofs.FiniteSaturation.reference_logarithmic_cut (E.1.flag.sequence.diverges (E.1.oldNode reference))
        (hfree j hj hjClass) hlower

    let BlockData {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (reference : Fin m) (E : RetainingData A) : Prop :=
      ResolvedSetData A (Hilbert16.PackageProofs.FiniteSaturation.heightBlockRoots A.sequence reference)
        (fun q => A.sequence.scale q reference) E ∧
      HeightSeparated E.1.flag.sequence ∧
      ∀ i j, i ∉ Set.range E.1.signature.freeNode →
        j ∈ Set.range E.1.signature.freeNode →
        SameHeight E.1.flag.sequence i (E.1.oldNode reference) →
        SameHeight E.1.flag.sequence i j → i < j ∧
          Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j) (fun q => E.1.flag.sequence.scale q i)

    have original_saturate_one_height_block {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (hA : HeightSeparated A.sequence) (reference : Fin m) :
        ∃ last : Fin m, SameHeight A.sequence last reference ∧
          ∃ E : RetainingData A, BlockData A last E := by
      classical
      let block := Hilbert16.PackageProofs.FiniteSaturation.heightBlockRoots A.sequence reference
      have hnonempty : block.Nonempty := by
        refine ⟨reference, Hilbert16.PackageProofs.FiniteSaturation.mem_heightBlockRoots.mpr ?_⟩
        exact ⟨⟨0, Eventually.of_forall (fun _ => le_rfl)⟩,
          ⟨0, Eventually.of_forall (fun _ => le_rfl)⟩⟩
      let last := block.max' hnonempty
      have hlast : SameHeight A.sequence last reference :=
        Hilbert16.PackageProofs.FiniteSaturation.mem_heightBlockRoots.mp (block.max'_mem hnonempty)
      obtain ⟨E, hE, hselected, hfree⟩ := original_resolve_height_block A hA last
      have hold : ∀ i, i ∉ Set.range F.freeNode → SameHeight A.sequence i last →
          Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => A.sequence.scale q i) (fun q => A.sequence.scale q last) := by
        intro i _ hi
        apply Hilbert16.PackageProofs.FiniteSaturation.lowerLog_of_index_le A.sequence
        apply block.le_max' i
        exact Hilbert16.PackageProofs.FiniteSaturation.mem_heightBlockRoots.mpr (Hilbert16.PackageProofs.FiniteSaturation.sameHeight_transitive hi hlast)
      exact ⟨last, hlast, E, hE, hselected, resolved_height_block_cut hA last E hE hold hfree⟩

    /- The outer processing caller selects its height comparisons from the
    original flag before requesting the actual first block construction. -/


    have actual_block_progress {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} (hA : HeightSeparated A.sequence)
        {barrier : Option (Fin m)} (hcut : Hilbert16.PackageProofs.FiniteSaturation.ProcessedSaturationCut A.sequence barrier)
        {d reference : Fin m} (hd : Hilbert16.PackageProofs.FiniteSaturation.UnprocessedDependent A.sequence barrier d)
        (hfirst : ∀ a, Hilbert16.PackageProofs.FiniteSaturation.UnprocessedDependent A.sequence barrier a → d ≤ a)
        (hclass : SameHeight A.sequence d reference)
        (E : RetainingData A) (hE : BlockData A reference E) :
        (Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents E.1.flag.sequence (some (E.1.oldNode reference))).card <
            (Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents A.sequence barrier).card ∧
          Hilbert16.PackageProofs.FiniteSaturation.ProcessedSaturationCut E.1.flag.sequence (some (E.1.oldNode reference)) := by
      have hdep := controlled_dependent_class E hE.1.1
      have hfree : ∀ j, j ∈ Set.range E.1.signature.freeNode →
          (∃ a, a ∈ Set.range F.freeNode ∧ E.1.oldNode a = j) ∨
            Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j)
              (fun q => A.sequence.scale (E.1.subsequence q) reference) := by
        intro j hj
        rcases hE.1.2.2.2 j hj with ⟨a, ha, _, hmap⟩ | hsmall
        · exact Or.inl ⟨a, ha, hmap⟩
        · exact Or.inr hsmall
      exact ⟨Hilbert16.PackageProofs.FiniteSaturation.unprocessed_count_after_extension A.sequence E.1.flag.sequence E.1.oldNode
          E.1.subsequence E.1.strictMono E.1.old_scale hA hd hclass hdep,
        Hilbert16.PackageProofs.FiniteSaturation.processed_cut_after_extension A.sequence E.1.flag.sequence E.1.oldNode
          E.1.subsequence E.1.strictMono E.1.old_scale hA hcut hfirst hclass hdep hfree hE.2.2⟩

    have original_saturation_from_barrier (N : ℕ) :
        ∀ {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
          (barrier : Option (Fin m)), HeightSeparated A.sequence →
          Hilbert16.PackageProofs.FiniteSaturation.ProcessedSaturationCut A.sequence barrier →
          (Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents A.sequence barrier).card = N →
          ∃ E : RetainingData A, Saturated E.1.flag.sequence := by
      classical
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro m k n F A barrier hA hcut hcard
        by_cases hwork : (Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents A.sequence barrier).Nonempty
        · let pending := Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents A.sequence barrier
          let d := pending.min' hwork
          have hd : Hilbert16.PackageProofs.FiniteSaturation.UnprocessedDependent A.sequence barrier d :=
            Hilbert16.PackageProofs.FiniteSaturation.mem_unprocessedDependents.mp (pending.min'_mem hwork)
          have hfirst : ∀ a, Hilbert16.PackageProofs.FiniteSaturation.UnprocessedDependent A.sequence barrier a → d ≤ a := by
            intro a ha
            exact pending.min'_le a (Hilbert16.PackageProofs.FiniteSaturation.mem_unprocessedDependents.mpr ha)
          obtain ⟨reference, hreference, E, hE⟩ := original_saturate_one_height_block A hA d
          have hclass : SameHeight A.sequence d reference := ⟨hreference.2, hreference.1⟩
          have hprogress := actual_block_progress hA hcut hd hfirst hclass E hE
          have hsmaller : (Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents E.1.flag.sequence
              (some (E.1.oldNode reference))).card < N := by
            rw [← hcard]
            exact hprogress.1
          obtain ⟨D, hD⟩ := ih _ hsmaller E.1.flag (some (E.1.oldNode reference))
            hE.2.1 hprogress.2 rfl
          exact ⟨retaining_trans E D, hD⟩
        · have hnone : ∀ i, ¬ Hilbert16.PackageProofs.FiniteSaturation.UnprocessedDependent A.sequence barrier i := by
            intro i hi
            exact hwork ⟨i, Hilbert16.PackageProofs.FiniteSaturation.mem_unprocessedDependents.mpr hi⟩
          refine ⟨retaining_refl A, hA, ?_⟩
          intro i j hi hj hheight
          exact hcut i j hi hj (hnone i) hheight

    have original_finite_saturation {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) : Nonempty (FlagSaturation A) := by
      obtain ⟨σ, hσ, hselected⟩ := Hilbert16.PackageProofs.FiniteSaturation.exists_heightSeparated_subsequence A.sequence
      let B := original_ordinary_reindex A σ hσ
      obtain ⟨D, hD⟩ := original_saturation_from_barrier
        (Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents B.sequence none).card B none hselected
          (Hilbert16.PackageProofs.FiniteSaturation.processed_cut_initial B.sequence) rfl
      let E := retaining_trans (retaining_restrict A σ hσ) D
      exact ⟨{
        toFlagExtension := E.1
        saturated := hD
        retainedOrdinary := E.2.val
        retained_values := E.2.property }⟩

    exact original_finite_saturation A

/-- Promotion of one signed ordinary coordinate tending to zero preserves
all old free coordinates and does not increase the ordinary dimension.
Selected height comparisons prevent distinct old blocks from merging on
the promotion subsequence; the output retains this selection certificate.
Source: 02-flags.tex:17–23,101–105,159–188. -/
theorem flag_ordinary_promotion {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (hA : Saturated A.sequence)
    (coordinate : Fin n) (sign : Bool)
    (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
    (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate) :
    Nonempty (OrdinaryPromotion A coordinate sign) := by
  classical
  set_option maxRecDepth 8192 in
  focus
    let restrictFlag {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
        (φ : ℕ → ℕ) (hφ : StrictMono φ) : OrdinaryFlag F n := {
      sequence := {
        scale := A.sequence.scale ∘ φ
        positive := fun q i => A.sequence.positive (φ q) i
        diverges := fun i => (A.sequence.diverges i).comp hφ.tendsto_atTop
        hierarchy := fun i j hij => (A.sequence.hierarchy i j hij).comp hφ.tendsto_atTop
        background := A.sequence.background ∘ φ
        backgroundLimit := A.sequence.backgroundLimit
        background_converges := A.sequence.background_converges.comp hφ.tendsto_atTop
        exact_dependency := fun q i hi => A.sequence.exact_dependency (φ q) i hi }
      ordinary := A.ordinary ∘ φ
      ordinaryLimit := A.ordinaryLimit
      ordinary_converges := A.ordinary_converges.comp hφ.tendsto_atTop
      chart := A.chart
      chart_open := A.chart_open
      selected_inside := fun q => A.selected_inside (φ q)
      backgroundValue := A.backgroundValue
      background_analytic := A.background_analytic
      background_identity := fun q i hi => A.background_identity (φ q) i hi }

    let addOrdinary {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
        (b : ℕ → ℝ) (L : ℝ) (hb : Tendsto b atTop (𝓝 L)) : OrdinaryFlag F (n + 1) := by
      let P := Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback (fun i : Fin n => i.castSucc) (id : Fin m → Fin m)
      refine {
        sequence := A.sequence
        ordinary := fun q => Fin.snoc (A.ordinary q) (b q)
        ordinaryLimit := Fin.snoc A.ordinaryLimit L
        ordinary_converges := ?_
        chart := P ⁻¹' A.chart
        chart_open := A.chart_open.preimage P.continuous
        selected_inside := ?_
        backgroundValue := fun i => A.backgroundValue i ∘ P
        background_analytic := ?_
        background_identity := ?_ }
      · apply tendsto_pi_nhds.mpr
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using hb
        · simpa only [Fin.snoc_castSucc] using (tendsto_pi_nhds.mp A.ordinary_converges) j
      · intro q
        change P (Fin.append (Fin.snoc (A.ordinary q) (b q)) (A.sequence.scale q)) ∈ A.chart
        simpa only [P, Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback_append, Function.comp_def, Fin.snoc_castSucc, id_eq] using
          A.selected_inside q
      · intro i x hx
        exact (A.background_analytic i (P x) hx).comp (P.analyticAt x)
      · intro q i hi
        simpa only [Function.comp_def, P, Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback_append, Fin.snoc_castSucc, id_eq] using
          A.background_identity q i hi

    let insertFreeFlag {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
        (R : ℕ → ℝ) (p : Fin (m + 1))
        (hp : ∀ q, 0 < R q) (hd : Tendsto R atTop atTop)
        (hbefore : ∀ i : Fin m, i.val < p.val →
          Tendsto (fun q => R q / A.sequence.scale q i) atTop (𝓝 0))
        (hafter : ∀ i : Fin m, p.val ≤ i.val →
          Tendsto (fun q => A.sequence.scale q i / R q) atTop (𝓝 0)) :
        OrdinaryFlag (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) n := by
      let hierarchy := Hilbert16.PackageProofs.InsertLogarithm.insert_scale_hierarchy A.sequence R p hp hd hbefore hafter
      let P := Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback (id : Fin n → Fin n) p.succAbove
      refine {
        sequence := {
          scale := fun q => p.insertNth (R q) (A.sequence.scale q)
          positive := hierarchy.1
          diverges := hierarchy.2.1
          hierarchy := hierarchy.2.2
          background := fun q => p.insertNth 0 (A.sequence.background q)
          backgroundLimit := p.insertNth 0 A.sequence.backgroundLimit
          background_converges := ?_
          exact_dependency := ?_ }
        ordinary := A.ordinary
        ordinaryLimit := A.ordinaryLimit
        ordinary_converges := A.ordinary_converges
        chart := P ⁻¹' A.chart
        chart_open := A.chart_open.preimage P.continuous
        selected_inside := ?_
        backgroundValue := p.insertNth (fun _ => 0) (fun i => A.backgroundValue i ∘ P)
        background_analytic := ?_
        background_identity := ?_ }
      · apply tendsto_pi_nhds.mpr
        intro i
        refine Fin.succAboveCases p ?_ (fun j => ?_) i
        · simpa only [Fin.insertNth_apply_same] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
        · simpa only [Fin.insertNth_apply_succAbove] using
            (tendsto_pi_nhds.mp A.sequence.background_converges) j
      · intro q i hi
        cases i using Fin.succAboveCases p with
        | x => exact (hi (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_new F p)).elim
        | p i =>
          have hold : i ∉ Set.range F.freeNode := fun h => hi ((Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p i).mpr h)
          rw [Fin.sum_univ_succAbove _ p]
          simpa only [Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_coefficient, Hilbert16.PackageProofs.InsertLogarithm.insertedCoefficient, Fin.insertNth_apply_succAbove,
            Fin.insertNth_apply_same, zero_mul, zero_add] using A.sequence.exact_dependency q i hold
      · intro q
        change P (Fin.append (A.ordinary q) (p.insertNth (R q) (A.sequence.scale q))) ∈ A.chart
        simpa only [P, Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback_append, Function.comp_def, id_eq,
          Fin.insertNth_apply_succAbove] using A.selected_inside q
      · intro i
        refine Fin.succAboveCases p ?_ (fun j => ?_) i
        · simpa only [Fin.insertNth_apply_same] using
            (analyticOnNhd_const : AnalyticOnNhd ℝ (fun _ : Space (n + (m + 1)) => (0 : ℝ)) _)
        · intro x hx
          simpa only [Fin.insertNth_apply_succAbove] using
            (A.background_analytic j (P x) hx).comp (P.analyticAt x)
      · intro q i hi
        cases i using Fin.succAboveCases p with
        | x => exact (hi (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_new F p)).elim
        | p i =>
          have hold : i ∉ Set.range F.freeNode := fun h => hi ((Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p i).mpr h)
          simpa only [Fin.insertNth_apply_succAbove, Function.comp_def, P,
            Hilbert16.PackageProofs.InsertLogarithm.coordinatePullback_append, Fin.insertNth_apply_succAbove, id_eq] using
              A.background_identity q i hold
    /- Delete a recovered ordinary coordinate and analytically substitute its
    formula into all old background expressions. Source: 02-flags.tex:159–188. -/

    have original_strong_logarithm_insertion {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (selected : Fin k) :
        ∃ I : LogarithmInsertion A selected,
          (∀ j, j ∉ Set.range I.oldNode → j ∈ Set.range I.signature.freeNode) ∧
          I.ordinaryCount + I.freeCount = n + k := by
      classical
      let convertFreeFlag {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
          (anchor : Fin m) (hfree : anchor ∈ Set.range F.freeNode) (c : Space m)
          (hlead : ∃ j, anchor < j ∧ 0 < c j ∧ ∀ l, l < j → c l = 0)
          (b : Space (n + m) → ℝ) (L : ℝ) (hb : AnalyticOnNhd ℝ b A.chart)
          (hconv : Tendsto (fun q => b (Fin.append (A.ordinary q) (A.sequence.scale q))) atTop (𝓝 L))
          (heq : ∀ q, Real.log (A.sequence.scale q anchor) =
            (∑ i, c i * A.sequence.scale q i) + b (Fin.append (A.ordinary q) (A.sequence.scale q))) :
          OrdinaryFlag (Hilbert16.PackageProofs.InsertLogarithm.convertedSignature F anchor hfree c hlead) n := by
        classical
        refine {
          sequence := {
            scale := A.sequence.scale
            positive := A.sequence.positive
            diverges := A.sequence.diverges
            hierarchy := A.sequence.hierarchy
            background := fun q => Function.update (A.sequence.background q) anchor
              (b (Fin.append (A.ordinary q) (A.sequence.scale q)))
            backgroundLimit := Function.update A.sequence.backgroundLimit anchor L
            background_converges := ?_
            exact_dependency := ?_ }
          ordinary := A.ordinary
          ordinaryLimit := A.ordinaryLimit
          ordinary_converges := A.ordinary_converges
          chart := A.chart
          chart_open := A.chart_open
          selected_inside := A.selected_inside
          backgroundValue := Function.update A.backgroundValue anchor b
          background_analytic := ?_
          background_identity := ?_ }
        · apply tendsto_pi_nhds.mpr
          intro i
          by_cases hi : i = anchor
          · subst i
            simpa only [Function.update_self] using hconv
          · simpa only [Function.update_of_ne hi] using
              (tendsto_pi_nhds.mp A.sequence.background_converges) i
        · intro q i hi
          by_cases hia : i = anchor
          · subst i
            simpa only [Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_self] using heq q
          · have hnotfree : i ∉ Set.range F.freeNode := by
              intro hf
              exact hi ((Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free F anchor hfree c hlead i).mpr ⟨hf, hia⟩)
            simpa only [Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_of_ne hia] using
              A.sequence.exact_dependency q i hnotfree
        · intro i
          by_cases hi : i = anchor
          · subst i; simpa only [Function.update_self] using hb
          · simpa only [Function.update_of_ne hi] using A.background_analytic i
        · intro q i hi
          by_cases hia : i = anchor
          · subst i; simp
          · have hnotfree : i ∉ Set.range F.freeNode := by
              intro hf
              exact hi ((Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free F anchor hfree c hlead i).mpr ⟨hf, hia⟩)
            simpa only [Function.update_of_ne hia] using A.background_identity q i hnotfree
      obtain ⟨E⟩ := Hilbert16.PackageProofs.InsertLogarithm.scalar_elimination A.sequence.scale
        (fun q => Real.log (A.sequence.scale q (F.freeNode selected)))
        A.sequence.positive A.sequence.diverges A.sequence.hierarchy
      rcases E.residual_kind with ⟨L, hL⟩ | ⟨hp, hd, cut, hcut, hbefore, hafter⟩
      · let anchor := F.freeNode selected
        have hfree : anchor ∈ Set.range F.freeNode := ⟨selected, rfl⟩
        let A0 := restrictFlag A E.subsequence E.strictMono
        let B := addOrdinary A0 (fun q => E.multiplier * E.residual q) (E.multiplier * L)
          (hL.const_mul E.multiplier)
        let b : Space ((n + 1) + m) → ℝ := fun x => x (Fin.castAdd m (Fin.last n))
        have hb : AnalyticOnNhd ℝ b B.chart := fun x _ =>
          (ContinuousLinearMap.proj (Fin.castAdd m (Fin.last n)) : Space ((n + 1) + m) →L[ℝ] ℝ).analyticAt x
        have hbeval : ∀ q, b (Fin.append (B.ordinary q) (B.sequence.scale q)) =
            E.multiplier * E.residual q := by
          intro q
          simp only [b, B, addOrdinary, Fin.append_left, Fin.snoc_last]
        have hconv : Tendsto (fun q => b (Fin.append (B.ordinary q) (B.sequence.scale q)))
            atTop (𝓝 (E.multiplier * L)) := by
          simpa only [hbeval] using hL.const_mul E.multiplier
        have heq : ∀ q, Real.log (B.sequence.scale q anchor) =
            (∑ i, E.coefficient i * B.sequence.scale q i) +
              b (Fin.append (B.ordinary q) (B.sequence.scale q)) := by
          intro q
          rw [hbeval]
          exact E.exact_value q
        have hlead := Hilbert16.PackageProofs.InsertLogarithm.log_relation_leading B.sequence anchor E.coefficient
          (fun q => b (Fin.append (B.ordinary q) (B.sequence.scale q))) (E.multiplier * L) hconv heq
        let G := Hilbert16.PackageProofs.InsertLogarithm.convertedSignature F anchor hfree E.coefficient hlead
        let C := convertFreeFlag B anchor hfree E.coefficient hlead b (E.multiplier * L) hb hconv heq
        refine ⟨{
          scaleCount := m
          freeCount := (Hilbert16.PackageProofs.InsertLogarithm.convertedFreeSet F anchor).card
          ordinaryCount := n + 1
          signature := G
          flag := C
          subsequence := E.subsequence
          strictMono := E.strictMono
          oldNode := (OrderIso.refl _).toOrderEmbedding
          old_scale := by intros; rfl
          old_dependent := ?_
          old_background := ?_
          old_coefficient := ?_
          no_new_old_terms := ?_
          scale_count := Nat.le_succ m
          ordinary_count := le_rfl
          free_preservation := ?_
          retainedOrdinary := ⟨Fin.castSucc, fun _ _ h =>
            Fin.ext (congrArg (fun j : Fin (n + 1) => j.val) h)⟩
          retained_values := ?_
          residual_bound := ?_
        }, ?_, ?_⟩
        · intro i hi hnew
          exact hi ((Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free F anchor hfree E.coefficient hlead i).mp hnew).1
        · intro q i hi
          have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
          change C.sequence.background q i = _
          simp only [C, convertFreeFlag, Function.update_of_ne hia, B, addOrdinary,
            A0, restrictFlag, Function.comp_def]
        · intro i hi j
          have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
          change G.coefficient i j = _
          simp only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_of_ne hia]
        · intro i hi j hj
          exact (hj ⟨j, rfl⟩).elim
        · intro i hi
          change (i ∈ Set.range G.freeNode ↔ i ≠ anchor)
          simpa only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free, hi, true_and]
        · intro q i
          change C.ordinary q i.castSucc = _
          simp only [C, convertFreeFlag, B, addOrdinary, Fin.snoc_castSucc, A0, restrictFlag,
            Function.comp_def]
        · exact ⟨1, by norm_num, Eventually.of_forall fun q j hj => (hj ⟨j, rfl⟩).elim⟩
        · intro j hj
          exact (hj ⟨j, rfl⟩).elim
        · change n + 1 + (Hilbert16.PackageProofs.InsertLogarithm.convertedFreeSet F anchor).card = n + k
          have hcount := Hilbert16.PackageProofs.FiniteSaturation.converted_free_card F anchor hfree
          omega
      · let anchor := F.freeNode selected
        have hfree : anchor ∈ Set.range F.freeNode := ⟨selected, rfl⟩
        let p : Fin (m + 1) := ⟨cut, Nat.lt_succ_of_le hcut⟩
        let A0 := restrictFlag A E.subsequence E.strictMono
        let B := insertFreeFlag A0 E.residual p hp hd hbefore hafter
        let anchor' := p.succAbove anchor
        have hfree' : anchor' ∈ Set.range (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p).freeNode :=
          (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p anchor).mpr hfree
        let c : Space (m + 1) := p.insertNth E.multiplier E.coefficient
        have hsum : ∀ q, (∑ i, c i * B.sequence.scale q i) =
            E.multiplier * E.residual q +
              ∑ i, E.coefficient i * A.sequence.scale (E.subsequence q) i := by
          intro q
          rw [Fin.sum_univ_succAbove _ p]
          simp only [c, B, insertFreeFlag, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
            A0, restrictFlag, Function.comp_def]
        have heq : ∀ q, Real.log (B.sequence.scale q anchor') =
            (∑ i, c i * B.sequence.scale q i) + 0 := by
          intro q
          rw [hsum]
          simpa only [B, insertFreeFlag, anchor', Fin.insertNth_apply_succAbove,
            A0, restrictFlag, Function.comp_def, anchor, add_zero, zero_add, add_comm] using E.exact_value q
        have hlead := Hilbert16.PackageProofs.InsertLogarithm.log_relation_leading B.sequence anchor' c (fun _ => 0)
          0 tendsto_const_nhds heq
        let G := Hilbert16.PackageProofs.InsertLogarithm.convertedSignature (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor' hfree' c hlead
        let C := convertFreeFlag B anchor' hfree' c hlead (fun _ => 0) 0 analyticOnNhd_const
          tendsto_const_nhds heq
        obtain ⟨C0, hC0, hbound⟩ := Hilbert16.PackageProofs.InsertLogarithm.log_relation_scale_bound B.sequence anchor'
          c (fun _ => 0) 0 tendsto_const_nhds heq p
            (by simpa only [c, Fin.insertNth_apply_same] using E.multiplier_ne_zero)
        refine ⟨{
          scaleCount := m + 1
          freeCount := (Hilbert16.PackageProofs.InsertLogarithm.convertedFreeSet (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor').card
          ordinaryCount := n
          signature := G
          flag := C
          subsequence := E.subsequence
          strictMono := E.strictMono
          oldNode := Fin.succAboveOrderEmb p
          old_scale := ?_
          old_dependent := ?_
          old_background := ?_
          old_coefficient := ?_
          no_new_old_terms := ?_
          scale_count := le_rfl
          ordinary_count := Nat.le_succ n
          free_preservation := ?_
          retainedOrdinary := Function.Embedding.refl _
          retained_values := by intros; rfl
          residual_bound := ?_
        }, ?_, ?_⟩
        · intro q i
          change C.sequence.scale q (p.succAbove i) = _
          simp only [C, convertFreeFlag, B, insertFreeFlag, Fin.insertNth_apply_succAbove,
            A0, restrictFlag, Function.comp_def]
        · intro i hi hnew
          have h := (Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor' hfree' c hlead
            (p.succAbove i)).mp hnew
          exact hi ((Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p i).mp h.1)
        · intro q i hi
          have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
          have hia' : p.succAbove i ≠ anchor' := fun h => hia ((Fin.succAboveOrderEmb p).injective h)
          change C.sequence.background q (p.succAbove i) = _
          simp only [C, convertFreeFlag, Function.update_of_ne hia', B, insertFreeFlag,
            Fin.insertNth_apply_succAbove, A0, restrictFlag, Function.comp_def]
        · intro i hi j
          have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
          have hia' : p.succAbove i ≠ anchor' := fun h => hia ((Fin.succAboveOrderEmb p).injective h)
          change G.coefficient (p.succAbove i) (p.succAbove j) = _
          simp only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_of_ne hia',
            Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_coefficient, Hilbert16.PackageProofs.InsertLogarithm.insertedCoefficient, Fin.insertNth_apply_succAbove]
        · intro i hi j hj
          have hia : i ≠ anchor := fun h => hi (h.symm ▸ hfree)
          have hia' : p.succAbove i ≠ anchor' := fun h => hia ((Fin.succAboveOrderEmb p).injective h)
          change G.coefficient (p.succAbove i) j = 0
          cases j using Fin.succAboveCases p with
          | x =>
            simp only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_coefficient, Function.update_of_ne hia',
              Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_coefficient, Hilbert16.PackageProofs.InsertLogarithm.insertedCoefficient, Fin.insertNth_apply_succAbove,
              Fin.insertNth_apply_same]
          | p j => exact (hj ⟨j, rfl⟩).elim
        · intro i hi
          change (p.succAbove i ∈ Set.range G.freeNode ↔ i ≠ anchor)
          simpa only [G, Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free, Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old, hi, true_and,
            anchor', ne_eq, Fin.succAbove_right_inj]
        · refine ⟨C0, hC0, ?_⟩
          filter_upwards [hbound] with q hq
          intro j hj
          cases j using Fin.succAboveCases p with
          | x =>
            simpa only [C, convertFreeFlag, B, insertFreeFlag, anchor',
              Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, A0, restrictFlag,
              Function.comp_def] using hq
          | p j => exact (hj ⟨j, rfl⟩).elim
        · intro j hj
          cases j using Fin.succAboveCases p with
          | x =>
            exact (Hilbert16.PackageProofs.InsertLogarithm.convertedSignature_free
              (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor' hfree' c hlead p).mpr
              ⟨Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_new F p,
                fun h => (Fin.succAbove_ne p anchor) h.symm⟩
          | p j => exact (hj ⟨j, rfl⟩).elim
        · change n + (Hilbert16.PackageProofs.InsertLogarithm.convertedFreeSet
            (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor').card = n + k
          have hconverted := Hilbert16.PackageProofs.FiniteSaturation.converted_free_card
            (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p) anchor' hfree'
          have hinserted := Hilbert16.PackageProofs.FiniteSaturation.inserted_free_card F p
          omega



    let original_ordinary_reindex {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (σ : ℕ → ℕ) (hσ : StrictMono σ) : OrdinaryFlag F n := {
      sequence := A.sequence.reindex σ hσ
      ordinary := A.ordinary ∘ σ
      ordinaryLimit := A.ordinaryLimit
      ordinary_converges := A.ordinary_converges.comp hσ.tendsto_atTop
      chart := A.chart
      chart_open := A.chart_open
      selected_inside := fun q => A.selected_inside (σ q)
      backgroundValue := A.backgroundValue
      background_analytic := A.background_analytic
      background_identity := fun q i hi => A.background_identity (σ q) i hi }

    let RetainingData {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) : Type :=
      Σ E : FlagExtension A, {r : Fin n ↪ Fin E.ordinaryCount //
        ∀ q i, E.flag.ordinary q (r i) = A.ordinary (E.subsequence q) i}


    let retaining_refl {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) : RetainingData A :=
      ⟨{
        scaleCount := m
        freeCount := k
        ordinaryCount := n
        signature := F
        flag := A
        subsequence := id
        strictMono := strictMono_id
        oldNode := (OrderIso.refl _).toOrderEmbedding
        old_scale := by intros; rfl
        old_dependent := by intros; assumption
        old_background := by intros; rfl
        old_coefficient := by intros; rfl
        no_new_old_terms := by intro i hi j hj; exact (hj ⟨j, rfl⟩).elim },
        Function.Embedding.refl _, by intros; rfl⟩


    let retaining_restrict {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (σ : ℕ → ℕ) (hσ : StrictMono σ) : RetainingData A :=
      ⟨{
        scaleCount := m
        freeCount := k
        ordinaryCount := n
        signature := F
        flag := original_ordinary_reindex A σ hσ
        subsequence := σ
        strictMono := hσ
        oldNode := (OrderIso.refl _).toOrderEmbedding
        old_scale := by intros; rfl
        old_dependent := by intros; assumption
        old_background := by intros; rfl
        old_coefficient := by intros; rfl
        no_new_old_terms := by intro i hi j hj; exact (hj ⟨j, rfl⟩).elim },
        Function.Embedding.refl _, by intros; rfl⟩


    let retaining_insertion {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {selected : Fin k} (I : LogarithmInsertion A selected) :
        RetainingData A :=
      ⟨I.toFlagExtension, I.retainedOrdinary, I.retained_values⟩


    let retaining_trans {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} (E : RetainingData A) (D : RetainingData E.1.flag) :
        RetainingData A :=
      ⟨{
        scaleCount := D.1.scaleCount
        freeCount := D.1.freeCount
        ordinaryCount := D.1.ordinaryCount
        signature := D.1.signature
        flag := D.1.flag
        subsequence := E.1.subsequence ∘ D.1.subsequence
        strictMono := E.1.strictMono.comp D.1.strictMono
        oldNode := E.1.oldNode.trans D.1.oldNode
        old_scale := by
          intro q i
          rw [RelEmbedding.coe_trans, Function.comp_apply, D.1.old_scale, E.1.old_scale]
          rfl
        old_dependent := fun i hi => D.1.old_dependent (E.1.oldNode i) (E.1.old_dependent i hi)
        old_background := by
          intro q i hi
          rw [RelEmbedding.coe_trans, Function.comp_apply,
            D.1.old_background q (E.1.oldNode i) (E.1.old_dependent i hi), E.1.old_background _ i hi]
          rfl
        old_coefficient := by
          intro i hi j
          rw [RelEmbedding.coe_trans, Function.comp_apply, Function.comp_apply,
            D.1.old_coefficient (E.1.oldNode i) (E.1.old_dependent i hi), E.1.old_coefficient i hi j]
        no_new_old_terms := by
          intro i hi j hj
          exact Hilbert16.PackageProofs.FiniteSaturation.no_new_terms_comp E.1.oldNode D.1.oldNode E.1.signature.coefficient
            D.1.signature.coefficient (fun a => a ∉ Set.range F.freeNode)
            (fun a => a ∉ Set.range E.1.signature.freeNode) E.1.old_dependent
            D.1.old_coefficient E.1.no_new_old_terms D.1.no_new_old_terms i hi j hj },
        E.2.val.trans D.2.val, by
          intro q i
          change D.1.flag.ordinary q (D.2.val (E.2.val i)) =
            A.ordinary (E.1.subsequence (D.1.subsequence q)) i
          exact (D.2.property q (E.2.val i)).trans (E.2.property (D.1.subsequence q) i)⟩


    let ControlledData {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (T : ℕ → ℝ) (E : RetainingData A) : Prop :=
      E.1.ordinaryCount + E.1.freeCount = n + k ∧
        ∀ j, j ∉ Set.range E.1.signature.freeNode →
          (∃ i, i ∉ Set.range F.freeNode ∧ E.1.oldNode i = j) ∨
          (Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => E.1.flag.sequence.scale q j) (T ∘ E.1.subsequence) ∧
            ∃ N, Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => E.1.flag.sequence.scale q j) (T ∘ E.1.subsequence) N)


    have controlled_refl {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (T : ℕ → ℝ) : ControlledData A T (retaining_refl A) :=
      ⟨rfl, fun j hj => Or.inl ⟨j, hj, rfl⟩⟩


    have controlled_restrict {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (T : ℕ → ℝ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
        ControlledData A T (retaining_restrict A σ hσ) :=
      ⟨rfl, fun j hj => Or.inl ⟨j, hj, rfl⟩⟩


    have controlled_trans {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {T : ℕ → ℝ} (E : RetainingData A)
        (D : RetainingData E.1.flag) (hE : ControlledData A T E)
        (hD : ControlledData E.1.flag (T ∘ E.1.subsequence) D) :
        ControlledData A T (retaining_trans E D) := by
      refine ⟨hD.1.trans hE.1, ?_⟩
      intro j hj
      rcases hD.2 j hj with ⟨i, hi, rfl⟩ | hnew
      · rcases hE.2 i hi with ⟨a, ha, hmap⟩ | ⟨hlower, N, hheight⟩
        · exact Or.inl ⟨a, ha, congrArg D.1.oldNode hmap⟩
        · exact Or.inr ⟨Hilbert16.PackageProofs.FiniteSaturation.retained_lowerLog (f := fun q => E.1.flag.sequence.scale q i)
            D.1.subsequence D.1.strictMono (fun q => D.1.old_scale q i) hlower,
            N, Hilbert16.PackageProofs.FiniteSaturation.retained_height_bound (f := fun q => E.1.flag.sequence.scale q i)
            D.1.subsequence D.1.strictMono (fun q => D.1.old_scale q i) hheight⟩
      · exact Or.inr hnew


    have controlled_insertion {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {selected : Fin k} (I : LogarithmInsertion A selected)
        (hnew : ∀ j, j ∉ Set.range I.oldNode → j ∈ Set.range I.signature.freeNode)
        (hbalance : I.ordinaryCount + I.freeCount = n + k) {T : ℕ → ℝ} {N : ℕ}
        (hlower : Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => A.sequence.scale q (F.freeNode selected)) T)
        (hheight : Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T N) :
        ControlledData A T (retaining_insertion I) := by
      refine ⟨hbalance, ?_⟩
      intro j hj
      by_cases hold : j ∈ Set.range I.oldNode
      · obtain ⟨i, rfl⟩ := hold
        by_cases hi : i ∈ Set.range F.freeNode
        · have hsame : i = F.freeNode selected := by
            by_contra hne
            exact hj ((I.free_preservation i hi).mpr hne)
          subst i
          exact Or.inr ⟨Hilbert16.PackageProofs.FiniteSaturation.retained_lowerLog (f := fun q => A.sequence.scale q (F.freeNode selected))
            I.subsequence I.strictMono (fun q => I.old_scale q (F.freeNode selected)) hlower,
            N, Hilbert16.PackageProofs.FiniteSaturation.retained_height_bound (f := fun q => A.sequence.scale q (F.freeNode selected))
            I.subsequence I.strictMono (fun q => I.old_scale q (F.freeNode selected)) hheight⟩
        · exact Or.inl ⟨i, hi, rfl⟩
      · exact (hj (hnew j hold)).elim


    let ResolvedData {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (selected : Fin k) (T : ℕ → ℝ) (E : RetainingData A) : Prop :=
      ControlledData A T E ∧
        (∀ i, i ∈ Set.range F.freeNode → i ≠ F.freeNode selected →
          E.1.oldNode i ∈ Set.range E.1.signature.freeNode) ∧
        (Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => A.sequence.scale q (F.freeNode selected)) T →
          E.1.oldNode (F.freeNode selected) ∈ Set.range E.1.signature.freeNode) ∧
        ∀ j, j ∈ Set.range E.1.signature.freeNode →
          (∃ i, i ∈ Set.range F.freeNode ∧ i ≠ F.freeNode selected ∧ E.1.oldNode i = j) ∨
          Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j) (T ∘ E.1.subsequence)


    have resolved_stop {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (selected : Fin k) (T : ℕ → ℝ)
        (hsmall : Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => A.sequence.scale q (F.freeNode selected)) T) :
        ResolvedData A selected T (retaining_refl A) := by
      refine ⟨controlled_refl A T, fun _ hi _ => hi, fun _ => ⟨selected, rfl⟩, ?_⟩
      intro j hj
      by_cases hsame : j = F.freeNode selected
      · subst j
        exact Or.inr hsmall
      · exact Or.inl ⟨j, hj, hsame, rfl⟩


    have resolved_prepend {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (selected : Fin k) (T : ℕ → ℝ)
        (σ : ℕ → ℕ) (hσ : StrictMono σ)
        (D : RetainingData (original_ordinary_reindex A σ hσ))
        (hD : ResolvedData (original_ordinary_reindex A σ hσ) selected (T ∘ σ) D) :
        ResolvedData A selected T (retaining_trans (retaining_restrict A σ hσ) D) :=
      ⟨controlled_trans _ _ (controlled_restrict A T σ hσ) hD.1, hD.2.1,
        fun hsmall => hD.2.2.1 (hsmall.subsequence σ hσ), hD.2.2.2⟩


    have resolved_finish {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {selected : Fin k} (I : LogarithmInsertion A selected)
        (hnew : ∀ j, j ∉ Set.range I.oldNode → j ∈ Set.range I.signature.freeNode)
        (hbalance : I.ordinaryCount + I.freeCount = n + k) {T : ℕ → ℝ} {N : ℕ}
        (hT : Tendsto T atTop atTop)
        (hlower : Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => A.sequence.scale q (F.freeNode selected)) T)
        (hheight : Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T N)
        (hsmall : ∀ j, j ∉ Set.range I.oldNode →
          Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => I.flag.sequence.scale q j) (T ∘ I.subsequence)) :
        ResolvedData A selected T (retaining_insertion I) := by
      refine ⟨controlled_insertion I hnew hbalance hlower hheight,
        fun i hi hne => (I.free_preservation i hi).mpr hne,
        fun h => (hlower.not_smallLog hT h).elim, ?_⟩
      intro j hj
      by_cases hold : j ∈ Set.range I.oldNode
      · obtain ⟨i, rfl⟩ := hold
        have hi : i ∈ Set.range F.freeNode := by
          by_contra hn
          exact I.old_dependent i hn hj
        exact Or.inl ⟨i, hi, (I.free_preservation i hi).mp hj, rfl⟩
      · exact Or.inr (hsmall j hold)


    have resolved_descend {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {selected : Fin k} (I : LogarithmInsertion A selected)
        (hnew : ∀ j, j ∉ Set.range I.oldNode → j ∈ Set.range I.signature.freeNode)
        (hbalance : I.ordinaryCount + I.freeCount = n + k) {T : ℕ → ℝ} {N : ℕ}
        (hT : Tendsto T atTop atTop)
        (hlower : Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => A.sequence.scale q (F.freeNode selected)) T)
        (hheight : Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T N)
        (fresh : Fin I.scaleCount) (hfresh : fresh ∉ Set.range I.oldNode)
        (child : Fin I.freeCount) (hchild : I.signature.freeNode child = fresh)
        (D : RetainingData I.flag) (hD : ResolvedData I.flag child (T ∘ I.subsequence) D) :
        ResolvedData A selected T (retaining_trans (retaining_insertion I) D) := by
      refine ⟨controlled_trans _ _ (controlled_insertion I hnew hbalance hlower hheight) hD.1,
        ?_, fun h => (hlower.not_smallLog hT h).elim, ?_⟩
      · intro i hi hne
        have hfree := (I.free_preservation i hi).mpr hne
        apply hD.2.1 (I.oldNode i) hfree
        intro heq
        exact hfresh ⟨i, heq.trans hchild⟩
      · intro j hj
        rcases hD.2.2.2 j hj with ⟨a, ha, hne, hmap⟩ | hsmall
        · have hold : a ∈ Set.range I.oldNode := by
            by_contra hnot
            exact hne ((Hilbert16.PackageProofs.FiniteSaturation.outside_range_unique I.oldNode.toEmbedding I.scale_count hnot hfresh).trans
              hchild.symm)
          obtain ⟨i, hi⟩ := hold
          have hfree : I.oldNode i ∈ Set.range I.signature.freeNode := hi.symm ▸ ha
          have hiold : i ∈ Set.range F.freeNode := by
            by_contra hn
            exact I.old_dependent i hn hfree
          exact Or.inl ⟨i, hiold, (I.free_preservation i hiold).mp hfree,
            (congrArg D.1.oldNode hi).trans hmap⟩
        · exact Or.inr hsmall


    have original_resolve_free_node (N : ℕ) :
        ∀ {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
          (selected : Fin k) (T : ℕ → ℝ), Tendsto T atTop atTop →
          Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T N →
          ∃ E : RetainingData A, ResolvedData A selected T E := by
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro m k n F A selected T hT hheight
        obtain ⟨σ, hσ, hsmall | hlower⟩ := Hilbert16.PackageProofs.FiniteSaturation.select_log_comparison
          (A.sequence.diverges (F.freeNode selected)) hT
        · let B := original_ordinary_reindex A σ hσ
          exact ⟨retaining_trans (retaining_restrict A σ hσ) (retaining_refl B),
            resolved_prepend A selected T σ hσ (retaining_refl B)
              (resolved_stop B selected (T ∘ σ) hsmall)⟩
        · let B := original_ordinary_reindex A σ hσ
          have hTB : Tendsto (T ∘ σ) atTop atTop := hT.comp hσ.tendsto_atTop
          have hheightB : Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => B.sequence.scale q (F.freeNode selected))
              (T ∘ σ) N := hheight.subsequence σ hσ
          obtain ⟨I, hnew, hbalance⟩ := original_strong_logarithm_insertion B selected
          have hresidual (j : Fin I.scaleCount) (hj : j ∉ Set.range I.oldNode) :
              ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop,
                I.flag.sequence.scale q j ≤ C * Real.log (B.sequence.scale (I.subsequence q)
                  (F.freeNode selected)) := by
            obtain ⟨C, hC, hbound⟩ := I.residual_bound
            exact ⟨C, hC, hbound.mono (fun _ h => h j hj)⟩
          cases N with
          | zero =>
            have hstop := fun j hj => Hilbert16.PackageProofs.FiniteSaturation.reindexed_residual_smallLog I.subsequence I.strictMono
              (fun q => B.sequence.positive q (F.freeNode selected)) (I.flag.sequence.diverges j)
              hTB hheightB (hresidual j hj)
            exact ⟨retaining_trans (retaining_restrict A σ hσ) (retaining_insertion I),
              resolved_prepend A selected T σ hσ (retaining_insertion I)
                (resolved_finish I hnew hbalance hTB hlower hheightB hstop)⟩
          | succ N =>
            by_cases hwork : ∃ j, j ∉ Set.range I.oldNode
            · obtain ⟨fresh, hfresh⟩ := hwork
              obtain ⟨child, hchild⟩ := hnew fresh hfresh
              have hchildHeight : Hilbert16.PackageProofs.FiniteSaturation.HeightBound
                  (fun q => I.flag.sequence.scale q (I.signature.freeNode child))
                  ((T ∘ σ) ∘ I.subsequence) N := by
                rw [hchild]
                exact Hilbert16.PackageProofs.FiniteSaturation.reindexed_residual_height I.subsequence I.strictMono
                  (fun q => B.sequence.positive q (F.freeNode selected)) hTB hheightB
                  (hresidual fresh hfresh)
              obtain ⟨D, hD⟩ := ih N (Nat.lt_succ_self N) I.flag child
                ((T ∘ σ) ∘ I.subsequence) (hTB.comp I.strictMono.tendsto_atTop) hchildHeight
              exact ⟨retaining_trans (retaining_restrict A σ hσ)
                  (retaining_trans (retaining_insertion I) D),
                resolved_prepend A selected T σ hσ _
                  (resolved_descend I hnew hbalance hTB hlower hheightB fresh hfresh child hchild D hD)⟩
            · exact ⟨retaining_trans (retaining_restrict A σ hσ) (retaining_insertion I),
                resolved_prepend A selected T σ hσ _
                  (resolved_finish I hnew hbalance hTB hlower hheightB
                    (fun j hj => (hwork ⟨j, hj⟩).elim))⟩


    have resolved_preserves_small {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {selected : Fin k} {T : ℕ → ℝ} {E : RetainingData A}
        (hE : ResolvedData A selected T E) (i : Fin m) (hi : i ∈ Set.range F.freeNode)
        (hsmall : Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => A.sequence.scale q i) T) :
        E.1.oldNode i ∈ Set.range E.1.signature.freeNode := by
      by_cases hsame : i = F.freeNode selected
      · subst i
        exact hE.2.2.1 hsmall
      · exact hE.2.1 i hi hsame


    let ResolvedSetData {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (roots : Finset (Fin m)) (T : ℕ → ℝ)
        (E : RetainingData A) : Prop :=
      ControlledData A T E ∧
        (∀ i, i ∈ Set.range F.freeNode → i ∉ roots →
          E.1.oldNode i ∈ Set.range E.1.signature.freeNode) ∧
        (∀ i, i ∈ Set.range F.freeNode → Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => A.sequence.scale q i) T →
          E.1.oldNode i ∈ Set.range E.1.signature.freeNode) ∧
        ∀ j, j ∈ Set.range E.1.signature.freeNode →
          (∃ i, i ∈ Set.range F.freeNode ∧ i ∉ roots ∧ E.1.oldNode i = j) ∨
          Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j) (T ∘ E.1.subsequence)


    have resolved_set_empty {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (T : ℕ → ℝ) :
        ResolvedSetData A ∅ T (retaining_refl A) :=
      ⟨controlled_refl A T, fun _ hi _ => hi, fun _ hi _ => hi,
        fun j hj => Or.inl ⟨j, hj, Finset.notMem_empty j, rfl⟩⟩


    have resolved_set_add_dependent {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {roots : Finset (Fin m)} {T : ℕ → ℝ}
        (E : RetainingData A) (hE : ResolvedSetData A roots T E)
        (a : Fin m) (ha : a ∉ Set.range F.freeNode) :
        ResolvedSetData A (insert a roots) T E := by
      refine ⟨hE.1, ?_, hE.2.2.1, ?_⟩
      · intro i hi hnot
        exact hE.2.1 i hi (fun himem => hnot (Finset.mem_insert_of_mem himem))
      · intro j hj
        rcases hE.2.2.2 j hj with ⟨i, hi, hnot, hmap⟩ | hsmall
        · refine Or.inl ⟨i, hi, ?_, hmap⟩
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun hia => ha (hia ▸ hi), hnot⟩
        · exact Or.inr hsmall


    have resolved_set_add_free {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {roots : Finset (Fin m)} {T : ℕ → ℝ}
        (E : RetainingData A) (hE : ResolvedSetData A roots T E) (a : Fin m)
        (selected : Fin E.1.freeCount)
        (hselected : E.1.signature.freeNode selected = E.1.oldNode a)
        (D : RetainingData E.1.flag)
        (hD : ResolvedData E.1.flag selected (T ∘ E.1.subsequence) D) :
        ResolvedSetData A (insert a roots) T (retaining_trans E D) := by
      refine ⟨controlled_trans E D hE.1 hD.1, ?_, ?_, ?_⟩
      · intro i hi hnot
        have hnot' : i ∉ roots := fun himem => hnot (Finset.mem_insert_of_mem himem)
        apply hD.2.1 (E.1.oldNode i) (hE.2.1 i hi hnot')
        intro heq
        have hia : i = a := E.1.oldNode.injective (heq.trans hselected)
        exact hnot (Finset.mem_insert.mpr (Or.inl hia))
      · intro i hi hsmall
        exact resolved_preserves_small hD (E.1.oldNode i) (hE.2.2.1 i hi hsmall)
          (Hilbert16.PackageProofs.FiniteSaturation.retained_smallLog (f := fun q => A.sequence.scale q i)
            E.1.subsequence E.1.strictMono (fun q => E.1.old_scale q i) hsmall)
      · intro j hj
        rcases hD.2.2.2 j hj with ⟨b, hb, hne, hmap⟩ | hsmall
        · rcases hE.2.2.2 b hb with ⟨i, hi, hnot, hiMap⟩ | hsmall
          · refine Or.inl ⟨i, hi, ?_, (congrArg D.1.oldNode hiMap).trans hmap⟩
            simp only [Finset.mem_insert, not_or]
            refine ⟨?_, hnot⟩
            intro hia
            subst i
            exact hne (hiMap.symm.trans hselected.symm)
          · right
            change Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => D.1.flag.sequence.scale q j)
              ((T ∘ E.1.subsequence) ∘ D.1.subsequence)
            rw [← hmap]
            exact Hilbert16.PackageProofs.FiniteSaturation.retained_smallLog (f := fun q => E.1.flag.sequence.scale q b)
              D.1.subsequence D.1.strictMono (fun q => D.1.old_scale q b) hsmall
        · exact Or.inr hsmall


    have original_resolve_free_set {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
        (roots : Finset (Fin m)) :
        (∀ i ∈ roots, i ∈ Set.range F.freeNode →
          ∃ N : ℕ, Hilbert16.PackageProofs.FiniteSaturation.HeightBound (fun q => A.sequence.scale q i) T N) →
        ∃ E : RetainingData A, ResolvedSetData A roots T E := by
      classical
      induction roots using Finset.induction_on with
      | empty => intro _; exact ⟨retaining_refl A, resolved_set_empty A T⟩
      | @insert a roots ha ih =>
        intro hheight
        obtain ⟨E, hE⟩ := ih (fun i hi => hheight i (Finset.mem_insert_of_mem hi))
        by_cases hfree : a ∈ Set.range F.freeNode
        · obtain ⟨selected, hselected⟩ := hE.2.1 a hfree ha
          obtain ⟨N, hN⟩ := hheight a (Finset.mem_insert_self a roots) hfree
          have hselectedHeight : Hilbert16.PackageProofs.FiniteSaturation.HeightBound
              (fun q => E.1.flag.sequence.scale q (E.1.signature.freeNode selected))
              (T ∘ E.1.subsequence) N := by
            rw [hselected]
            exact Hilbert16.PackageProofs.FiniteSaturation.retained_height_bound (f := fun q => A.sequence.scale q a)
              E.1.subsequence E.1.strictMono (fun q => E.1.old_scale q a) hN
          obtain ⟨D, hD⟩ := original_resolve_free_node N E.1.flag selected (T ∘ E.1.subsequence)
            (hT.comp E.1.strictMono.tendsto_atTop) hselectedHeight
          exact ⟨retaining_trans E D, resolved_set_add_free E hE a selected hselected D hD⟩
        · exact ⟨E, resolved_set_add_dependent E hE a hfree⟩


    have original_block_roots_resolved {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (reference : Fin m) :
        ∃ E : RetainingData A,
          ResolvedSetData A (Hilbert16.PackageProofs.FiniteSaturation.heightBlockRoots A.sequence reference)
            (fun q => A.sequence.scale q reference) E := by
      exact original_resolve_free_set A (fun q => A.sequence.scale q reference)
        (A.sequence.diverges reference) (Hilbert16.PackageProofs.FiniteSaturation.heightBlockRoots A.sequence reference)
        (fun i hi _ => Hilbert16.PackageProofs.FiniteSaturation.heightBound_of_sameHeight (Hilbert16.PackageProofs.FiniteSaturation.mem_heightBlockRoots.mp hi))


    have resolved_set_post_restriction {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {roots : Finset (Fin m)} {T : ℕ → ℝ}
        (E : RetainingData A) (hE : ResolvedSetData A roots T E)
        (σ : ℕ → ℕ) (hσ : StrictMono σ) :
        ResolvedSetData A roots T (retaining_trans E (retaining_restrict E.1.flag σ hσ)) := by
      refine ⟨controlled_trans _ _ hE.1
        (controlled_restrict E.1.flag (T ∘ E.1.subsequence) σ hσ), hE.2.1, hE.2.2.1, ?_⟩
      intro j hj
      rcases hE.2.2.2 j hj with hold | hsmall
      · exact Or.inl hold
      · exact Or.inr (hsmall.subsequence σ hσ)


    have controlled_dependent_class {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {reference : Fin m}
        (E : RetainingData A)
        (hE : ControlledData A (fun q => A.sequence.scale q reference) E)
        (j : Fin E.1.scaleCount) (hj : j ∉ Set.range E.1.signature.freeNode) :
        (∃ i, i ∉ Set.range F.freeNode ∧ E.1.oldNode i = j) ∨
          SameHeight E.1.flag.sequence j (E.1.oldNode reference) := by
      rcases hE.2 j hj with hold | ⟨hlower, N, hheight⟩
      · exact Or.inl hold
      · right
        apply Hilbert16.PackageProofs.FiniteSaturation.sameHeight_of_heightBound_lowerLog (N := N)
        · simpa only [E.1.old_scale, Function.comp_def] using hheight
        · simpa only [E.1.old_scale, Function.comp_def] using hlower


    have original_resolve_height_block {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (hA : HeightSeparated A.sequence) (reference : Fin m) :
        ∃ E : RetainingData A,
          ResolvedSetData A (Hilbert16.PackageProofs.FiniteSaturation.heightBlockRoots A.sequence reference)
            (fun q => A.sequence.scale q reference) E ∧
          HeightSeparated E.1.flag.sequence ∧
          ∀ j, j ∈ Set.range E.1.signature.freeNode →
            SameHeight E.1.flag.sequence j (E.1.oldNode reference) →
            Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j)
              (fun q => E.1.flag.sequence.scale q (E.1.oldNode reference)) := by
      obtain ⟨E, hE⟩ := original_block_roots_resolved A reference
      obtain ⟨σ, hσ, hselected⟩ := Hilbert16.PackageProofs.FiniteSaturation.exists_heightSeparated_subsequence E.1.flag.sequence
      let D := retaining_trans E (retaining_restrict E.1.flag σ hσ)
      have hD := resolved_set_post_restriction E hE σ hσ
      refine ⟨D, hD, hselected, ?_⟩
      intro j hj hclass
      rcases hD.2.2.2 j hj with ⟨i, hi, houtside, hmap⟩ | hsmall
      · have hsame : SameHeight A.sequence i reference :=
          (Hilbert16.PackageProofs.FiniteSaturation.retained_selected_height_iff A.sequence D.1.flag.sequence D.1.oldNode
            D.1.subsequence D.1.strictMono D.1.old_scale hA i reference).mp (hmap.symm ▸ hclass)
        exact (houtside (Hilbert16.PackageProofs.FiniteSaturation.mem_heightBlockRoots.mpr hsame)).elim
      · simpa only [D.1.old_scale, Function.comp_def] using hsmall


    have resolved_height_block_cut {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} (hA : HeightSeparated A.sequence) (reference : Fin m)
        {roots : Finset (Fin m)} (E : RetainingData A)
        (hE : ResolvedSetData A roots (fun q => A.sequence.scale q reference) E)
        (hold : ∀ i, i ∉ Set.range F.freeNode → SameHeight A.sequence i reference →
          Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => A.sequence.scale q i) (fun q => A.sequence.scale q reference))
        (hfree : ∀ j, j ∈ Set.range E.1.signature.freeNode →
          SameHeight E.1.flag.sequence j (E.1.oldNode reference) →
          Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j)
            (fun q => E.1.flag.sequence.scale q (E.1.oldNode reference)))
        (i j : Fin E.1.scaleCount) (hi : i ∉ Set.range E.1.signature.freeNode)
        (hj : j ∈ Set.range E.1.signature.freeNode)
        (hiClass : SameHeight E.1.flag.sequence i (E.1.oldNode reference))
        (hijClass : SameHeight E.1.flag.sequence i j) :
        i < j ∧ Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j)
          (fun q => E.1.flag.sequence.scale q i) := by
      have hjClass := Hilbert16.PackageProofs.FiniteSaturation.sameHeight_transitive ⟨hijClass.2, hijClass.1⟩ hiClass
      have hlower : Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => E.1.flag.sequence.scale q i)
          (fun q => E.1.flag.sequence.scale q (E.1.oldNode reference)) := by
        rcases hE.1.2 i hi with ⟨a, ha, rfl⟩ | ⟨hlower, _⟩
        · have hclass := (Hilbert16.PackageProofs.FiniteSaturation.retained_selected_height_iff A.sequence E.1.flag.sequence E.1.oldNode
            E.1.subsequence E.1.strictMono E.1.old_scale hA a reference).mp hiClass
          have htransport := Hilbert16.PackageProofs.FiniteSaturation.retained_lowerLog (f := fun q => A.sequence.scale q a)
            E.1.subsequence E.1.strictMono (fun q => E.1.old_scale q a) (hold a ha hclass)
          simpa only [E.1.old_scale, Function.comp_def] using htransport
        · simpa only [E.1.old_scale, Function.comp_def] using hlower
      exact Hilbert16.PackageProofs.FiniteSaturation.reference_logarithmic_cut (E.1.flag.sequence.diverges (E.1.oldNode reference))
        (hfree j hj hjClass) hlower


    let BlockData {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (reference : Fin m) (E : RetainingData A) : Prop :=
      ResolvedSetData A (Hilbert16.PackageProofs.FiniteSaturation.heightBlockRoots A.sequence reference)
        (fun q => A.sequence.scale q reference) E ∧
      HeightSeparated E.1.flag.sequence ∧
      ∀ i j, i ∉ Set.range E.1.signature.freeNode →
        j ∈ Set.range E.1.signature.freeNode →
        SameHeight E.1.flag.sequence i (E.1.oldNode reference) →
        SameHeight E.1.flag.sequence i j → i < j ∧
          Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j) (fun q => E.1.flag.sequence.scale q i)


    have actual_block_progress {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} (hA : HeightSeparated A.sequence)
        {barrier : Option (Fin m)} (hcut : Hilbert16.PackageProofs.FiniteSaturation.ProcessedSaturationCut A.sequence barrier)
        {d reference : Fin m} (hd : Hilbert16.PackageProofs.FiniteSaturation.UnprocessedDependent A.sequence barrier d)
        (hfirst : ∀ a, Hilbert16.PackageProofs.FiniteSaturation.UnprocessedDependent A.sequence barrier a → d ≤ a)
        (hclass : SameHeight A.sequence d reference)
        (E : RetainingData A) (hE : BlockData A reference E) :
        (Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents E.1.flag.sequence (some (E.1.oldNode reference))).card <
            (Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents A.sequence barrier).card ∧
          Hilbert16.PackageProofs.FiniteSaturation.ProcessedSaturationCut E.1.flag.sequence (some (E.1.oldNode reference)) := by
      have hdep := controlled_dependent_class E hE.1.1
      have hfree : ∀ j, j ∈ Set.range E.1.signature.freeNode →
          (∃ a, a ∈ Set.range F.freeNode ∧ E.1.oldNode a = j) ∨
            Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q j)
              (fun q => A.sequence.scale (E.1.subsequence q) reference) := by
        intro j hj
        rcases hE.1.2.2.2 j hj with ⟨a, ha, _, hmap⟩ | hsmall
        · exact Or.inl ⟨a, ha, hmap⟩
        · exact Or.inr hsmall
      exact ⟨Hilbert16.PackageProofs.FiniteSaturation.unprocessed_count_after_extension A.sequence E.1.flag.sequence E.1.oldNode
          E.1.subsequence E.1.strictMono E.1.old_scale hA hd hclass hdep,
        Hilbert16.PackageProofs.FiniteSaturation.processed_cut_after_extension A.sequence E.1.flag.sequence E.1.oldNode
          E.1.subsequence E.1.strictMono E.1.old_scale hA hcut hfirst hclass hdep hfree hE.2.2⟩


    have original_saturate_dependent_block {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (hA : HeightSeparated A.sequence)
        (reference : Fin m) (href : reference ∉ Set.range F.freeNode) :
        ∃ last : Fin m, SameHeight A.sequence last reference ∧
          last ∉ Set.range F.freeNode ∧ ∃ E : RetainingData A, BlockData A last E := by
      classical
      let block := Finset.univ.filter (fun i : Fin m =>
        i ∉ Set.range F.freeNode ∧ SameHeight A.sequence i reference)
      have hnonempty : block.Nonempty := by
        refine ⟨reference, Finset.mem_filter.mpr ⟨Finset.mem_univ _, href, ?_⟩⟩
        exact ⟨⟨0, Eventually.of_forall (fun _ => le_rfl)⟩,
          ⟨0, Eventually.of_forall (fun _ => le_rfl)⟩⟩
      let last := block.max' hnonempty
      have hlast := (Finset.mem_filter.mp (block.max'_mem hnonempty)).2
      obtain ⟨E, hE, hselected, hfree⟩ := original_resolve_height_block A hA last
      have hold : ∀ i, i ∉ Set.range F.freeNode → SameHeight A.sequence i last →
          Hilbert16.PackageProofs.FiniteSaturation.LowerLog (fun q => A.sequence.scale q i) (fun q => A.sequence.scale q last) := by
        intro i hi hclass
        apply Hilbert16.PackageProofs.FiniteSaturation.lowerLog_of_index_le A.sequence
        exact block.le_max' i (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hi, Hilbert16.PackageProofs.FiniteSaturation.sameHeight_transitive hclass hlast.2⟩)
      exact ⟨last, hlast.2, hlast.1, E, hE, hselected,
        resolved_height_block_cut hA last E hE hold hfree⟩


    have original_kept_free_after_block {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} {kept : Finset (Fin m)}
        (hprotected : Hilbert16.PackageProofs.OrdinaryPromotion.ProtectedFreeCut A.sequence kept)
        {reference : Fin m} (href : reference ∉ Set.range F.freeNode)
        (E : RetainingData A) (hE : BlockData A reference E) :
        ∀ j ∈ kept, E.1.oldNode j ∈ Set.range E.1.signature.freeNode := by
      classical
      intro j hj
      obtain ⟨hfree, hcut⟩ := hprotected j hj
      by_cases hclass : SameHeight A.sequence j reference
      · exact hE.1.2.2.1 j hfree (hcut reference href ⟨hclass.2, hclass.1⟩)
      · exact hE.1.2.1 j hfree (fun hmem => hclass (Hilbert16.PackageProofs.FiniteSaturation.mem_heightBlockRoots.mp hmem))


    have original_protected_cut_after_block {m k n : ℕ} {F : FlagSignature m k}
        {A : OrdinaryFlag F n} (hA : HeightSeparated A.sequence)
        {kept : Finset (Fin m)} (hprotected : Hilbert16.PackageProofs.OrdinaryPromotion.ProtectedFreeCut A.sequence kept)
        {reference : Fin m} (href : reference ∉ Set.range F.freeNode)
        (E : RetainingData A) (hE : BlockData A reference E) :
        Hilbert16.PackageProofs.OrdinaryPromotion.ProtectedFreeCut E.1.flag.sequence (kept.map E.1.oldNode.toEmbedding) := by
      classical
      intro j hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
      refine ⟨original_kept_free_after_block hprotected href E hE a ha, ?_⟩
      intro i hi hclass
      change SameHeight E.1.flag.sequence i (E.1.oldNode a) at hclass
      change Hilbert16.PackageProofs.FiniteSaturation.SmallLog (fun q => E.1.flag.sequence.scale q (E.1.oldNode a))
        (fun q => E.1.flag.sequence.scale q i)
      rcases hE.1.1.2 i hi with ⟨b, hb, rfl⟩ | ⟨hlower, N, hheight⟩
      · have hsame := (Hilbert16.PackageProofs.FiniteSaturation.retained_selected_height_iff A.sequence E.1.flag.sequence E.1.oldNode
          E.1.subsequence E.1.strictMono E.1.old_scale hA b a).mp hclass
        have hsmall := (hprotected a ha).2 b hb hsame
        simpa only [Hilbert16.PackageProofs.FiniteSaturation.SmallLog, E.1.old_scale, Function.comp_def] using
          hsmall.comp E.1.strictMono.tendsto_atTop
      · have hiclass : SameHeight E.1.flag.sequence i (E.1.oldNode reference) := by
          apply Hilbert16.PackageProofs.FiniteSaturation.sameHeight_of_heightBound_lowerLog (N := N)
          · simpa only [E.1.old_scale, Function.comp_def] using hheight
          · simpa only [E.1.old_scale, Function.comp_def] using hlower
        have haclass := Hilbert16.PackageProofs.FiniteSaturation.sameHeight_transitive ⟨hclass.2, hclass.1⟩ hiclass
        have haold := (Hilbert16.PackageProofs.FiniteSaturation.retained_selected_height_iff A.sequence E.1.flag.sequence E.1.oldNode
          E.1.subsequence E.1.strictMono E.1.old_scale hA a reference).mp haclass
        have hsmall := (hprotected a ha).2 reference href ⟨haold.2, haold.1⟩
        exact Hilbert16.PackageProofs.FiniteSaturation.smallLog_of_lowerLog
          (Hilbert16.PackageProofs.FiniteSaturation.retained_smallLog (f := fun q => A.sequence.scale q a)
            E.1.subsequence E.1.strictMono (fun q => E.1.old_scale q a) hsmall) hlower
          (E.1.flag.sequence.diverges (E.1.oldNode a)) (E.1.flag.sequence.diverges i)
          ((A.sequence.diverges reference).comp E.1.strictMono.tendsto_atTop)


    have original_protected_saturation_from_barrier (N : ℕ) :
        ∀ {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
          (barrier : Option (Fin m)) (kept : Finset (Fin m)), HeightSeparated A.sequence →
          Hilbert16.PackageProofs.FiniteSaturation.ProcessedSaturationCut A.sequence barrier → Hilbert16.PackageProofs.OrdinaryPromotion.ProtectedFreeCut A.sequence kept →
          (Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents A.sequence barrier).card = N →
          ∃ E : RetainingData A, Saturated E.1.flag.sequence ∧
            E.1.ordinaryCount + E.1.freeCount = n + k ∧
            ∀ j ∈ kept, E.1.oldNode j ∈ Set.range E.1.signature.freeNode := by
      classical
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro m k n F A barrier kept hA hcut hkept hcard
        by_cases hwork : (Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents A.sequence barrier).Nonempty
        · let pending := Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents A.sequence barrier
          let d := pending.min' hwork
          have hd : Hilbert16.PackageProofs.FiniteSaturation.UnprocessedDependent A.sequence barrier d :=
            Hilbert16.PackageProofs.FiniteSaturation.mem_unprocessedDependents.mp (pending.min'_mem hwork)
          have hfirst : ∀ a, Hilbert16.PackageProofs.FiniteSaturation.UnprocessedDependent A.sequence barrier a → d ≤ a := by
            intro a ha
            exact pending.min'_le a (Hilbert16.PackageProofs.FiniteSaturation.mem_unprocessedDependents.mpr ha)
          obtain ⟨reference, hreference, href, E, hE⟩ :=
            original_saturate_dependent_block A hA d hd.1
          have hclass : SameHeight A.sequence d reference := ⟨hreference.2, hreference.1⟩
          have hprogress := actual_block_progress hA hcut hd hfirst hclass E hE
          have hkeptNext := original_protected_cut_after_block hA hkept href E hE
          have hsmaller : (Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents E.1.flag.sequence
              (some (E.1.oldNode reference))).card < N := by
            rw [← hcard]
            exact hprogress.1
          obtain ⟨D, hD, hdimension, hretained⟩ := ih _ hsmaller E.1.flag
            (some (E.1.oldNode reference)) (kept.map E.1.oldNode.toEmbedding)
            hE.2.1 hprogress.2 hkeptNext rfl
          refine ⟨retaining_trans E D, hD, hdimension.trans hE.1.1.1, ?_⟩
          intro j hj
          exact hretained (E.1.oldNode j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
        · have hnone : ∀ i, ¬ Hilbert16.PackageProofs.FiniteSaturation.UnprocessedDependent A.sequence barrier i := by
            intro i hi
            exact hwork ⟨i, Hilbert16.PackageProofs.FiniteSaturation.mem_unprocessedDependents.mpr hi⟩
          refine ⟨retaining_refl A, ⟨hA, ?_⟩, rfl, ?_⟩
          · intro i j hi hj hheight
            exact hcut i j hi hj (hnone i) hheight
          · intro j hj
            exact (hkept j hj).1


    have original_protected_saturation {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (hA : HeightSeparated A.sequence)
        (kept : Finset (Fin m)) (hkept : Hilbert16.PackageProofs.OrdinaryPromotion.ProtectedFreeCut A.sequence kept) :
        ∃ E : RetainingData A, Saturated E.1.flag.sequence ∧
          E.1.ordinaryCount + E.1.freeCount = n + k ∧
          ∀ j ∈ kept, E.1.oldNode j ∈ Set.range E.1.signature.freeNode :=
      original_protected_saturation_from_barrier (Hilbert16.PackageProofs.FiniteSaturation.unprocessedDependents A.sequence none).card
        A none kept hA (Hilbert16.PackageProofs.FiniteSaturation.processed_cut_initial A.sequence) hkept rfl



    let removeOrdinary {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F (n + 1))
        (coordinate : Fin (n + 1)) (recovery : Space (n + m) → ℝ)
        (hanalytic : ∀ x, AnalyticAt ℝ recovery x)
        (hexact : ∀ q, recovery
          (Fin.append (A.ordinary q ∘ coordinate.succAbove) (A.sequence.scale q)) =
            A.ordinary q coordinate) : OrdinaryFlag F n := by
      let P := Hilbert16.PackageProofs.OrdinaryPromotion.ordinaryReconstruction coordinate recovery
      have hP : ∀ x, AnalyticAt ℝ P x := Hilbert16.PackageProofs.OrdinaryPromotion.ordinaryReconstruction_analytic coordinate recovery hanalytic
      have heq : ∀ q, P (Fin.append (A.ordinary q ∘ coordinate.succAbove) (A.sequence.scale q)) =
          Fin.append (A.ordinary q) (A.sequence.scale q) := fun q =>
            Hilbert16.PackageProofs.OrdinaryPromotion.ordinaryReconstruction_exact coordinate recovery _ _ (hexact q)
      refine {
        sequence := A.sequence
        ordinary := fun q => A.ordinary q ∘ coordinate.succAbove
        ordinaryLimit := A.ordinaryLimit ∘ coordinate.succAbove
        ordinary_converges := ?_
        chart := P ⁻¹' A.chart
        chart_open := A.chart_open.preimage (continuous_iff_continuousAt.mpr fun x => (hP x).continuousAt)
        selected_inside := ?_
        backgroundValue := fun i => A.backgroundValue i ∘ P
        background_analytic := fun i x hx => (A.background_analytic i (P x) hx).comp (hP x)
        background_identity := ?_ }
      · exact tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp A.ordinary_converges) _
      · intro q
        change P _ ∈ A.chart
        rw [heq]
        exact A.selected_inside q
      · intro q i hi
        change A.sequence.background q i = A.backgroundValue i (P _)
        rw [heq]
        exact A.background_identity q i hi


    have removeOrdinary_scale {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F (n + 1)) (coordinate : Fin (n + 1))
        (recovery : Space (n + m) → ℝ) (hanalytic : ∀ x, AnalyticAt ℝ recovery x)
        (hexact : ∀ q, recovery
          (Fin.append (A.ordinary q ∘ coordinate.succAbove) (A.sequence.scale q)) =
            A.ordinary q coordinate) :
        (removeOrdinary A coordinate recovery hanalytic hexact).sequence = A.sequence := rfl


    let InitialData {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (coordinate : Fin n) : Type :=
      Σ E : FlagExtension A,
      Σ retained : {i : Fin n // i ≠ coordinate} ↪ Fin E.ordinaryCount,
      Σ c : Space E.scaleCount, Σ first : Fin E.scaleCount,
      Σ residual : Space E.ordinaryCount →L[ℝ] ℝ, {constant : ℝ //
        (∀ i, i ∈ Set.range F.freeNode → E.oldNode i ∈ Set.range E.signature.freeNode) ∧
        (∀ i, i ∉ Set.range E.signature.freeNode →
          ∃ a, a ∉ Set.range F.freeNode ∧ E.oldNode a = i) ∧
        E.ordinaryCount + E.freeCount = n + k ∧
        (∀ q i, E.flag.ordinary q (retained i) = A.ordinary (E.subsequence q) i.val) ∧
        0 < c first ∧ (∀ i, i < first → c i = 0) ∧
        ∀ q, -Real.log |A.ordinary (E.subsequence q) coordinate| =
          (∑ i, c i * E.flag.sequence.scale q i) +
            (residual (E.flag.ordinary q) + constant)}

    /- A convergent scalar residual becomes one ordinary coordinate, replacing
    the consumed old coordinate without increasing the dimension. -/

    have initialPromotion_bounded {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F (n + 1)) (coordinate : Fin (n + 1)) (sign : Bool)
        (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate)
        (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
        (D : Hilbert16.PackageProofs.InsertLogarithm.ScalarExpansion A.sequence.scale (fun q => -Real.log |A.ordinary q coordinate|))
        (L : ℝ) (hL : Tendsto D.residual atTop (𝓝 L)) :
        Nonempty (InitialData A coordinate) := by
      classical
      let A0 := restrictFlag A D.subsequence D.strictMono
      let B := addOrdinary A0 (fun q => D.multiplier * D.residual q) (D.multiplier * L)
        (hL.const_mul D.multiplier)
      let slot : Fin ((n + 1) + 1) := coordinate.castSucc
      let last : {i : Fin ((n + 1) + 1) // i ≠ slot} :=
        ⟨Fin.last (n + 1), by
          intro h
          have hv := congrArg Fin.val h
          have hc := coordinate.isLt
          simp only [slot, Fin.val_last, Fin.val_castSucc] at hv
          omega⟩
      let residual : Space (n + 1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Hilbert16.PackageProofs.OrdinaryPromotion.otherOrdinaryEquiv slot last)
      let recovery := Hilbert16.PackageProofs.OrdinaryPromotion.promotionRecovery sign D.coefficient residual 0
      have heval : ∀ q, residual (B.ordinary q ∘ slot.succAbove) = D.multiplier * D.residual q := by
        intro q
        simp only [residual, ContinuousLinearMap.proj_apply, Function.comp_apply,
          Hilbert16.PackageProofs.OrdinaryPromotion.otherOrdinaryEquiv_values]
        simp only [last, B, addOrdinary, Fin.snoc_last]
      have hexact : ∀ q, recovery
          (Fin.append (B.ordinary q ∘ slot.succAbove) (B.sequence.scale q)) = B.ordinary q slot := by
        intro q
        simp only [recovery, Hilbert16.PackageProofs.OrdinaryPromotion.promotionRecovery_append, heval, add_zero]
        simp only [B, addOrdinary, slot, Fin.snoc_castSucc, A0, restrictFlag, Function.comp_apply]
        rw [sub_eq_add_neg, ← neg_add, ← D.exact_value]
        exact Hilbert16.PackageProofs.OrdinaryPromotion.signed_exponential_recovery sign _ (hsign _)
      let C := removeOrdinary B slot recovery (Hilbert16.PackageProofs.OrdinaryPromotion.promotionRecovery_analytic _ _ _ _) hexact
      have hlog : ∀ q, -Real.log |A.ordinary (D.subsequence q) coordinate| =
          (∑ i, D.coefficient i * C.sequence.scale q i) + (residual (C.ordinary q) + 0) := by
        intro q
        change _ = (∑ i, D.coefficient i * A.sequence.scale (D.subsequence q) i) +
          (residual (B.ordinary q ∘ slot.succAbove) + 0)
        rw [heval, add_zero]
        exact D.exact_value q
      have hdiv := (Hilbert16.PackageProofs.OrdinaryPromotion.vanishing_coordinate_log_diverges _ sign hzero hsign).comp D.strictMono.tendsto_atTop
      have hres : Tendsto (fun q => residual (C.ordinary q) + 0) atTop (𝓝 (D.multiplier * L)) := by
        change Tendsto (fun q => residual (B.ordinary q ∘ slot.succAbove) + 0) _ _
        simpa only [add_zero, heval] using hL.const_mul D.multiplier
      obtain ⟨first, hfirst, hbefore⟩ := Hilbert16.PackageProofs.OrdinaryPromotion.divergent_affine_leading C.sequence
        _ hdiv D.coefficient _ _ hres hlog
      refine ⟨{
        scaleCount := m
        freeCount := k
        ordinaryCount := n + 1
        signature := F
        flag := C
        subsequence := D.subsequence
        strictMono := D.strictMono
        oldNode := (OrderIso.refl _).toOrderEmbedding
        old_scale := by intros; rfl
        old_dependent := by intros; assumption
        old_background := by intros; rfl
        old_coefficient := by intros; rfl
        no_new_old_terms := by intro i hi j hj; exact (hj ⟨j, rfl⟩).elim
      }, Hilbert16.PackageProofs.OrdinaryPromotion.promotedRetainedOrdinary coordinate, D.coefficient, first, residual, 0,
        (by intros; assumption), (fun i hi => ⟨i, hi, rfl⟩), rfl, ?_,
        hfirst, hbefore, hlog⟩
      intro q i
      change B.ordinary q (slot.succAbove (Hilbert16.PackageProofs.OrdinaryPromotion.promotedRetainedOrdinary coordinate i)) = _
      rw [Hilbert16.PackageProofs.OrdinaryPromotion.promotedRetainedOrdinary_values]
      simp only [B, addOrdinary, Fin.snoc_castSucc, A0, restrictFlag, Function.comp_apply]


    /- An unbounded scalar residual contributes a free scale, while the consumed
    ordinary coordinate is removed by its signed exponential recovery formula.
    Source: 02-flags.tex:159–188. -/

    have initialPromotion_unbounded {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F (n + 1)) (coordinate : Fin (n + 1)) (sign : Bool)
        (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate)
        (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
        (D : Hilbert16.PackageProofs.InsertLogarithm.ScalarExpansion A.sequence.scale (fun q => -Real.log |A.ordinary q coordinate|))
        (hp : ∀ q, 0 < D.residual q) (hd : Tendsto D.residual atTop atTop)
        (cut : ℕ) (hcut : cut ≤ m)
        (hbefore : ∀ i : Fin m, i.val < cut → Tendsto
          (fun q => D.residual q / A.sequence.scale (D.subsequence q) i) atTop (𝓝 0))
        (hafter : ∀ i : Fin m, cut ≤ i.val → Tendsto
          (fun q => A.sequence.scale (D.subsequence q) i / D.residual q) atTop (𝓝 0)) :
        Nonempty (InitialData A coordinate) := by
      classical
      let p : Fin (m + 1) := ⟨cut, by omega⟩
      let A0 := restrictFlag A D.subsequence D.strictMono
      let B := insertFreeFlag A0 D.residual p hp hd hbefore hafter
      let c : Space (m + 1) := p.insertNth D.multiplier D.coefficient
      let recovery := Hilbert16.PackageProofs.OrdinaryPromotion.promotionRecovery sign c (0 : Space n →L[ℝ] ℝ) 0
      have heq : ∀ q, -Real.log |A.ordinary (D.subsequence q) coordinate| =
          ∑ i, c i * B.sequence.scale q i := by
        intro q
        rw [Fin.sum_univ_succAbove _ p]
        simp only [c, B, insertFreeFlag, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        have he := D.exact_value q
        change _ = _ + ∑ i, D.coefficient i * A.sequence.scale (D.subsequence q) i
        linarith
      have hexact : ∀ q, recovery
          (Fin.append (B.ordinary q ∘ coordinate.succAbove) (B.sequence.scale q)) =
            B.ordinary q coordinate := by
        intro q
        simp only [recovery, Hilbert16.PackageProofs.OrdinaryPromotion.promotionRecovery_append, zero_apply, add_zero, sub_zero]
        rw [← heq]
        exact Hilbert16.PackageProofs.OrdinaryPromotion.signed_exponential_recovery sign _ (hsign _)
      let C := removeOrdinary B coordinate recovery (Hilbert16.PackageProofs.OrdinaryPromotion.promotionRecovery_analytic _ _ _ _) hexact
      have hlog : ∀ q, -Real.log |A.ordinary (D.subsequence q) coordinate| =
          (∑ i, c i * C.sequence.scale q i) +
            ((0 : Space n →L[ℝ] ℝ) (C.ordinary q) + 0) := by
        intro q
        simpa only [C, removeOrdinary_scale, zero_apply, add_zero] using heq q
      have hdiv := (Hilbert16.PackageProofs.OrdinaryPromotion.vanishing_coordinate_log_diverges _ sign hzero hsign).comp D.strictMono.tendsto_atTop
      obtain ⟨first, hfirst, hlead⟩ := Hilbert16.PackageProofs.OrdinaryPromotion.divergent_affine_leading C.sequence
        _ hdiv c (fun _ => 0) 0 tendsto_const_nhds (by
          intro q
          simpa only [C, removeOrdinary_scale, Function.comp_apply, add_zero] using heq q)
      refine ⟨{
        scaleCount := m + 1
        freeCount := (Hilbert16.PackageProofs.InsertLogarithm.insertedFreeSet F p).card
        ordinaryCount := n
        signature := Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p
        flag := C
        subsequence := D.subsequence
        strictMono := D.strictMono
        oldNode := Fin.succAboveOrderEmb p
        old_scale := ?_
        old_dependent := ?_
        old_background := ?_
        old_coefficient := ?_
        no_new_old_terms := ?_
      }, (Hilbert16.PackageProofs.OrdinaryPromotion.otherOrdinaryEquiv coordinate).toEmbedding, c, first, 0, 0,
        ?_, ?_, ?_, ?_, hfirst, hlead, hlog⟩
      · intro q i
        change C.sequence.scale q (p.succAbove i) = _
        simp only [C, removeOrdinary_scale, B, insertFreeFlag, Fin.insertNth_apply_succAbove,
          A0, restrictFlag, Function.comp_apply]
      · intro i hi hf
        exact hi ((Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p i).mp hf)
      · intro q i hi
        change C.sequence.background q (p.succAbove i) = _
        simp only [C, removeOrdinary_scale, B, insertFreeFlag, Fin.insertNth_apply_succAbove,
          A0, restrictFlag, Function.comp_apply]
      · intro i hi j
        change (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature F p).coefficient (p.succAbove i) (p.succAbove j) = _
        simp only [Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_coefficient, Hilbert16.PackageProofs.InsertLogarithm.insertedCoefficient, Fin.insertNth_apply_succAbove]
      · intro i hi j hj
        cases j using Fin.succAboveCases p with
        | x => simp [Hilbert16.PackageProofs.InsertLogarithm.insertedCoefficient]
        | p j => exact (hj ⟨j, rfl⟩).elim
      · intro i hi
        exact (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p i).mpr hi
      · intro i hi
        cases i using Fin.succAboveCases p with
        | x => exact (hi (Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_new F p)).elim
        | p i => exact ⟨i, fun h => hi ((Hilbert16.PackageProofs.InsertLogarithm.insertedSignature_free_old F p i).mpr h), rfl⟩
      · change n + (Hilbert16.PackageProofs.InsertLogarithm.insertedFreeSet F p).card = (n + 1) + k
        have hcount := Hilbert16.PackageProofs.FiniteSaturation.inserted_free_card F p
        omega
      · intro q i
        change A.ordinary (D.subsequence q) (coordinate.succAbove (Hilbert16.PackageProofs.OrdinaryPromotion.otherOrdinaryEquiv coordinate i)) = _
        exact congrArg (A.ordinary (D.subsequence q)) (Hilbert16.PackageProofs.OrdinaryPromotion.otherOrdinaryEquiv_values coordinate i)



    have original_initial_promotion {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (coordinate : Fin n) (sign : Bool)
        (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
        (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate) :
        Nonempty (InitialData A coordinate) := by
      cases n with
      | zero => exact coordinate.elim0
      | succ n =>
        obtain ⟨D⟩ := Hilbert16.PackageProofs.InsertLogarithm.scalar_elimination A.sequence.scale
          (fun q => -Real.log |A.ordinary q coordinate|)
          A.sequence.positive A.sequence.diverges A.sequence.hierarchy
        rcases D.residual_kind with ⟨L, hL⟩ | ⟨hp, hd, cut, hcut, hbefore, hafter⟩
        · exact initialPromotion_bounded A coordinate sign hsign hzero D L hL
        · exact initialPromotion_unbounded A coordinate sign hsign hzero D hp hd cut hcut hbefore hafter


    have original_selected_initial_promotion {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (coordinate : Fin n) (sign : Bool)
        (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
        (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate) :
        ∃ D : InitialData A coordinate, HeightSeparated D.1.flag.sequence := by
      obtain ⟨⟨E, retained, c, first, residual, constant,
        hfree, hdependent, hbalance, hretained, hpositive, hbefore, hlog⟩⟩ :=
          original_initial_promotion A coordinate sign hzero hsign
      obtain ⟨σ, hσ, hselected⟩ := Hilbert16.PackageProofs.FiniteSaturation.exists_heightSeparated_subsequence E.flag.sequence
      refine ⟨⟨{
        scaleCount := E.scaleCount
        freeCount := E.freeCount
        ordinaryCount := E.ordinaryCount
        signature := E.signature
        flag := restrictFlag E.flag σ hσ
        subsequence := E.subsequence ∘ σ
        strictMono := E.strictMono.comp hσ
        oldNode := E.oldNode
        old_scale := fun q i => E.old_scale (σ q) i
        old_dependent := E.old_dependent
        old_background := fun q i hi => E.old_background (σ q) i hi
        old_coefficient := E.old_coefficient
        no_new_old_terms := E.no_new_old_terms },
        retained, c, first, residual, constant,
        hfree, hdependent, hbalance, (fun q i => hretained (σ q) i),
        hpositive, hbefore, (fun q => hlog (σ q))⟩, hselected⟩


    have original_ordinary_promotion {m k n : ℕ} {F : FlagSignature m k}
        (A : OrdinaryFlag F n) (hA : Saturated A.sequence)
        (coordinate : Fin n) (sign : Bool)
        (hzero : Tendsto (fun q => A.ordinary q coordinate) atTop (𝓝 0))
        (hsign : ∀ q, 0 < lateralSign sign * A.ordinary q coordinate) :
        Nonempty (OrdinaryPromotion A coordinate sign) := by
      classical
      obtain ⟨initial, hselected⟩ := original_selected_initial_promotion A coordinate sign hzero hsign
      rcases initial with ⟨E, retained, c, first, residual, constant,
        hfree, hdependent, hbalance, hretained, hpositive, hbefore, hlog⟩
      let kept := (Finset.univ.filter (fun i => i ∈ Set.range F.freeNode)).map E.oldNode.toEmbedding
      have hkept : Hilbert16.PackageProofs.OrdinaryPromotion.ProtectedFreeCut E.flag.sequence kept :=
        Hilbert16.PackageProofs.OrdinaryPromotion.free_extension_protects_cut A.sequence E.flag.sequence hA E.oldNode
          E.subsequence E.strictMono E.old_scale hfree hdependent
      obtain ⟨D, hD, hDbalance, hDkept⟩ := original_protected_saturation E.flag hselected kept hkept
      have hfreeD : ∀ j, j ∈ Set.range F.freeNode →
          D.1.oldNode (E.oldNode j) ∈ Set.range D.1.signature.freeNode := by
        intro j hj
        exact hDkept (E.oldNode j)
          (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
      have hcard : k ≤ D.1.freeCount := by
        have hsubset : kept.map D.1.oldNode.toEmbedding ⊆
            Finset.univ.filter (fun j => j ∈ Set.range D.1.signature.freeNode) := by
          intro j hj
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDkept a ha⟩
        have hc := Finset.card_le_card hsubset
        simpa only [Finset.card_map, Hilbert16.PackageProofs.FiniteSaturation.free_node_set_card, kept] using hc
      have hdimension : D.1.ordinaryCount ≤ n := by omega
      have hprojection : ∀ q, Hilbert16.PackageProofs.OrdinaryPromotion.ordinaryCoordinateProjection D.2.val (D.1.flag.ordinary q) =
          E.flag.ordinary (D.1.subsequence q) := by
        intro q
        ext i
        exact D.2.property q i
      refine ⟨{
        scaleCount := D.1.scaleCount
        freeCount := D.1.freeCount
        ordinaryCount := D.1.ordinaryCount
        signature := D.1.signature
        flag := D.1.flag
        subsequence := E.subsequence ∘ D.1.subsequence
        strictMono := E.strictMono.comp D.1.strictMono
        oldNode := E.oldNode.trans D.1.oldNode
        old_scale := ?_
        old_dependent := fun i hi => D.1.old_dependent (E.oldNode i) (E.old_dependent i hi)
        old_background := ?_
        old_coefficient := ?_
        no_new_old_terms := ?_
        saturated := hD
        old_free := hfreeD
        ordinary_count := hdimension
        retainedOrdinary := retained.trans D.2.val
        retained_values := ?_
        exponent := Hilbert16.PackageProofs.OrdinaryPromotion.extendScaleCoefficient D.1.oldNode c
        first := D.1.oldNode first
        first_positive := ?_
        before_first := Hilbert16.PackageProofs.OrdinaryPromotion.extendScaleCoefficient_before D.1.oldNode c first hbefore
        residualLinear := residual.comp (Hilbert16.PackageProofs.OrdinaryPromotion.ordinaryCoordinateProjection D.2.val)
        residualConstant := constant
        recovery := ?_ }⟩
      · intro q i
        rw [RelEmbedding.coe_trans, Function.comp_apply, D.1.old_scale, E.old_scale]
        rfl
      · intro q i hi
        rw [RelEmbedding.coe_trans, Function.comp_apply,
          D.1.old_background q (E.oldNode i) (E.old_dependent i hi), E.old_background _ i hi]
        rfl
      · intro i hi j
        rw [RelEmbedding.coe_trans, Function.comp_apply, Function.comp_apply,
          D.1.old_coefficient (E.oldNode i) (E.old_dependent i hi), E.old_coefficient i hi j]
      · intro i hi j hj
        exact Hilbert16.PackageProofs.FiniteSaturation.no_new_terms_comp E.oldNode D.1.oldNode E.signature.coefficient
          D.1.signature.coefficient (fun a => a ∉ Set.range F.freeNode)
          (fun a => a ∉ Set.range E.signature.freeNode) E.old_dependent
          D.1.old_coefficient E.no_new_old_terms D.1.no_new_old_terms i hi j hj
      · intro q i
        change D.1.flag.ordinary q (D.2.val (retained i)) =
          A.ordinary (E.subsequence (D.1.subsequence q)) i.val
        exact (D.2.property q (retained i)).trans (hretained (D.1.subsequence q) i)
      · change 0 < Hilbert16.PackageProofs.OrdinaryPromotion.extendScaleCoefficient D.1.oldNode c (D.1.oldNode first)
        rw [Hilbert16.PackageProofs.OrdinaryPromotion.extendScaleCoefficient_old]
        exact hpositive
      · intro q
        change A.ordinary (E.subsequence (D.1.subsequence q)) coordinate = lateralSign sign * Real.exp
          (-(∑ j, Hilbert16.PackageProofs.OrdinaryPromotion.extendScaleCoefficient D.1.oldNode c j * D.1.flag.sequence.scale q j) -
            ((residual.comp (Hilbert16.PackageProofs.OrdinaryPromotion.ordinaryCoordinateProjection D.2.val)) (D.1.flag.ordinary q) + constant))
        rw [Hilbert16.PackageProofs.OrdinaryPromotion.extendScaleCoefficient_sum, ContinuousLinearMap.comp_apply, hprojection]
        simp only [D.1.old_scale]
        rw [sub_eq_add_neg, ← neg_add, ← hlog]
        exact (Hilbert16.PackageProofs.OrdinaryPromotion.signed_exponential_recovery sign _ (hsign _)).symm

    exact original_ordinary_promotion A hA coordinate sign hzero hsign

/-- On a saturated flag with selected height blocks, bounded background
changes preserve divergence, all ordered scale ratios, and affine leading
terms uniformly on each fixed bounded real set.
Source: 02-flags.tex:17–23,197–259. -/
theorem flag_bounded_background_stability {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (hA : Saturated A)
    (V : RealBackgroundVariation A) :
    Nonempty (StableBackgroundScales V) := by
  let hierarchy := Hilbert16.PackageProofs.BoundedBackgroundStability.uniform_hierarchy
    A V.scale V.positive V.free_fixed V.dependent hA
  refine ⟨{
    divergent := fun M hM i => (hierarchy M hM i).1
    separated := fun M hM i j hij => (hierarchy M hM i).2 j hij
    affine := ?_
  }⟩
  intro M hM c j remainder hc hbefore hbound
  have h := hierarchy M hM j
  exact Hilbert16.PackageProofs.BoundedBackgroundStability.affine_div_leading_limit
    (fun i (t : ℕ × Space m) => V.scale t.1 t.2 i) j
    (fun t => V.positive t.1 t.2 j) h.1 h.2 c hc hbefore remainder hbound

end Packages

/-- Affine comparisons retain the actual current scale in their denominator.
Source: 02-flags.tex:202–217,252–259. -/
theorem stable_background_affine_limit {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (hA : Saturated A)
    (V : RealBackgroundVariation A)
    (M : ℝ) (hM : 0 ≤ M) {c : Fin m → ℝ} {j : Fin m}
    {remainder : ℕ × Space m → ℝ} (hc : c j ≠ 0)
    (hbefore : ∀ i, i < j → c i = 0)
    (hbound : ∃ C : ℝ, ∀ᶠ t in backgroundVariationFilter m M, |remainder t| ≤ C) :
    Tendsto (fun t : ℕ × Space m =>
      ((∑ i, c i * V.scale t.1 t.2 i) + remainder t) / (c j * V.scale t.1 t.2 j))
      (backgroundVariationFilter m M) (𝓝 1) := by
  exact (Packages.flag_bounded_background_stability A hA V).some.affine
    M hM c j remainder hc hbefore hbound

/-- The whole output invariant survives every later increasing subsequence,
including the dependent/free logarithmic cut. -/
theorem FlagRefinement.reindex_invariants {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (S : FlagRefinement A) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    Saturated (S.flag.sequence.reindex σ hσ) ∧
      SelectedHeightComparisons (S.flag.sequence.reindex σ hσ) := by
  exact ⟨S.saturated.reindex σ hσ,
    SelectedHeightComparisons.reindex S.saturated.1 σ hσ⟩

/-- Saturation supplies both inputs of the next ordinary promotion; each
promotion again returns them through its refinement certificate. -/
theorem FlagSaturation.promote {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (S : FlagSaturation A) (coordinate : Fin S.ordinaryCount)
    (sign : Bool)
    (hzero : Tendsto (fun q => S.flag.ordinary q coordinate) atTop (𝓝 0))
    (hsign : ∀ q, 0 < lateralSign sign * S.flag.ordinary q coordinate) :
    Nonempty (OrdinaryPromotion S.flag coordinate sign) := by
  exact Packages.flag_ordinary_promotion S.flag S.saturated
    coordinate sign hzero hsign

/-- Either saturation or a later promotion supplies the selected-block
hypothesis of bounded-background stability without an additional choice. -/
theorem FlagRefinement.background_stable {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} (S : FlagRefinement A)
    (V : RealBackgroundVariation S.flag.sequence) : Nonempty (StableBackgroundScales V) := by
  exact Packages.flag_bounded_background_stability S.flag.sequence S.saturated V

#print axioms Packages.flag_linear_reduction
#print axioms Packages.flag_insert_logarithm
#print axioms Packages.flag_finite_saturation
#print axioms Packages.flag_ordinary_promotion
#print axioms Packages.flag_bounded_background_stability
#print axioms stable_background_affine_limit
#print axioms FlagRefinement.reindex_invariants
#print axioms FlagSaturation.promote
#print axioms FlagRefinement.background_stable

end Hilbert16.Blueprint
