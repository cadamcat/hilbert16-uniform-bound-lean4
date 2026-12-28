import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.AdditiveB.Pending.AnchorDifference
import Hilbert16.AdditiveB.Pending.BlockPowerRatio
import Hilbert16.AdditiveB.Pending.CompositionConvolution
import Hilbert16.AdditiveB.Pending.InterpolatedMajorant
import Hilbert16.AdditiveB.Pending.LinearGrowth
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Exponentially close anchors with summable majorants on one fixed-side tail -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Fix `kind`, `r`; `side := true` for `r = .left m`, `false` for `.right n`.
(1) `residual_block_power_ratio r` gives `K` and the block `B := residualRequestBlock r`
(down-closed, contains `r.index ν`). `residual_anchor_difference T K` gives `W₀ J₀` and the
pointwise bound by `b := residualAnchorDifferenceBound T W₀ J₀ side` on the reservoirs, which
all contain the disk of radius `T.stateRadius / 4`.
(2) Geometric growth on the block: let `δ μ := (b μ).1 + (b μ).2` for `μ ∈ B` and `0` otherwise.
On `B`: the side degree is bounded (`≤ |m|` resp. `≤ |n|`), so `residualReservoirCauchy ≤ C_c`;
`T.majorant` restricted to `B` is jointly summable on `T.fastRadius` (finitely many fixed-side
parts below `m` resp. `n`, `rows_summable` resp. `columns_summable`), hence
`βB := residualAnchorMajorant T W₀ · 1_B` is summable on `ρ₀ := T.fastRadius / L` with
`L := 1 + max_j residualBarrierLoss` and has `βB 0 = 0`, and the starting bounds are
`≤ C₁ Λ₁^{|μ|}`. For `μ ∈ B` every index read by `residualDifferenceBound` lies in `B`, so the
composition parts use `βB`; `residualCompositionLinear_le_convolution` with
`F := residualBarrierFieldMajorant` (geometric: `residualFieldMajorant` times the losses) gives a
kernel `a`, and the drift parts are convolutions with `C_c · βB + (4 / r) · βB`. So
`δ μ ≤ (J₀ + 1) (C₁ Λ₁^{|μ|} + Σ_{ν<μ} a' (μ - ν) δ ν)` with `a' := a + C_c βB + (4/r) βB`
(`a' 0 = 0`, summable on `min ρ ρ₀`), and `linear_recursion_geometric` gives `δ μ ≤ C Λ^{|μ|}`.
(3) On the polygon `residualBarrierScale S W₀ w j ≤ residualBarrierLoss j` (‖w‖ ≥ obstacle q / 2,
`q > 1`), so the anchor differences at `r.index ν` are `≤ C' Λ'^{|ν|} exp (-(depth / 8))`; they
are also `≤ 2 · T.majorant` at `r.index ν` (`T.majorizes` at both anchors). Apply
`exists_interpolated_majorant` with `A ν := 2 T.majorant (parts of r.index ν)` (summable on
`f₀ := T.fastRadius` by `rows_summable m` resp. `columns_summable n`), `x := depth ≥ 0`;
`c := θ / 8`, `M ν := A ν ^ (1 - θ) (C' Λ'^{|ν|}) ^ θ`. -/
/-- For each kind and each fixed-side request, the coefficients of two anchors `R ≤ R'` differ on
the low part of the polygon of `R`, on the box of `R'` and a quarter of the state disk, by
summable majorants on half the fast radius times `exp (-(c · depth))`.
Source: `06-additive.tex:357–415,594–664,696–726`. -/
private lemma residualLeftPart_append {S : AdditiveBSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    residualLeftPart (Fin.append m n) = m := by
  funext i
  rw [residualLeftPart, Fin.append_left]

private lemma residualRightPart_append {S : AdditiveBSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    residualRightPart (Fin.append m n) = n := by
  funext j
  rw [residualRightPart, Fin.append_right]

private lemma residualLeftPart_zero {S : AdditiveBSpec} :
    residualLeftPart (0 : AdditiveFastIndex S) = 0 := by
  funext i
  rfl

private lemma residualRightPart_zero {S : AdditiveBSpec} :
    residualRightPart (0 : AdditiveFastIndex S) = 0 := by
  funext j
  rfl

private lemma residual_barrier_loss_nonneg {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (j : Fin (S.left.count + S.right.count)) :
    0 ≤ residualBarrierLoss T.geometry S W₀ j := by
  unfold residualBarrierLoss
  exact Real.rpow_nonneg
    (div_nonneg (mul_nonneg (by norm_num) (by linarith))
      T.geometry.obstacle_positive.le) _

private lemma residual_barrier_loss_le_sum {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (j : Fin (S.left.count + S.right.count)) :
    residualBarrierLoss T.geometry S W₀ j ≤
      ∑ k, residualBarrierLoss T.geometry S W₀ k :=
  Finset.single_le_sum
    (fun k _ => residual_barrier_loss_nonneg T W₀ hW₀ k) (Finset.mem_univ j)

private lemma residual_barrier_monomial_le {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (μ : AdditiveFastIndex S) :
    (∏ j, residualBarrierLoss T.geometry S W₀ j ^ μ j) ≤
      (1 + ∑ j, residualBarrierLoss T.geometry S W₀ j) ^ additiveFastDegree μ := by
  let L : ℝ := 1 + ∑ j, residualBarrierLoss T.geometry S W₀ j
  have hL : 0 ≤ L := by
    have hsum : 0 ≤ ∑ j, residualBarrierLoss T.geometry S W₀ j :=
      Finset.sum_nonneg fun j _ => residual_barrier_loss_nonneg T W₀ hW₀ j
    dsimp [L]
    linarith
  have hfactor (j : Fin (S.left.count + S.right.count)) :
      residualBarrierLoss T.geometry S W₀ j ≤ L := by
    dsimp [L]
    linarith [residual_barrier_loss_le_sum T W₀ hW₀ j]
  calc
    (∏ j, residualBarrierLoss T.geometry S W₀ j ^ μ j) ≤
        ∏ j, L ^ μ j :=
      Finset.prod_le_prod₀
        (fun j _ => pow_nonneg (residual_barrier_loss_nonneg T W₀ hW₀ j) _)
        (fun j _ => pow_le_pow_left₀ (residual_barrier_loss_nonneg T W₀ hW₀ j)
          (hfactor j) _)
    _ = L ^ additiveFastDegree μ := by
      rw [Finset.prod_pow_eq_pow_sum]
      rfl
    _ = (1 + ∑ j, residualBarrierLoss T.geometry S W₀ j) ^ additiveFastDegree μ := by
      rfl

private lemma residual_anchor_majorant_nonneg {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (μ : AdditiveFastIndex S) : 0 ≤ residualAnchorMajorant T W₀ μ := by
  unfold residualAnchorMajorant
  split_ifs with hzero
  · exact le_rfl
  · apply mul_nonneg (T.majorant_nonnegative _ _)
    exact Finset.prod_nonneg fun j _ =>
      pow_nonneg (residual_barrier_loss_nonneg T W₀ hW₀ j) _

private lemma residual_anchor_majorant_shrunk_le {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (μ : AdditiveFastIndex S) :
    residualAnchorMajorant T W₀ μ *
        (T.fastRadius / (1 + ∑ j, residualBarrierLoss T.geometry S W₀ j)) ^
          additiveFastDegree μ ≤
      T.majorant (residualLeftPart μ) (residualRightPart μ) *
        T.fastRadius ^ additiveFastDegree μ := by
  let L : ℝ := 1 + ∑ j, residualBarrierLoss T.geometry S W₀ j
  have hsum : 0 ≤ ∑ j, residualBarrierLoss T.geometry S W₀ j :=
    Finset.sum_nonneg fun j _ => residual_barrier_loss_nonneg T W₀ hW₀ j
  have hL : 0 < L := by dsimp [L]; linarith
  have hρ : 0 ≤ T.fastRadius / L := div_nonneg T.fastRadius_positive.le hL.le
  have hρpow : 0 ≤ (T.fastRadius / L) ^ additiveFastDegree μ := pow_nonneg hρ _
  by_cases hzero : μ = 0
  · subst μ
    rw [residualLeftPart_zero, residualRightPart_zero]
    simp [residualAnchorMajorant, additiveFastDegree]
    exact T.majorant_nonnegative 0 0
  · have hanchor : residualAnchorMajorant T W₀ μ =
        T.majorant (residualLeftPart μ) (residualRightPart μ) *
          ∏ j, residualBarrierLoss T.geometry S W₀ j ^ μ j := by
      simp [residualAnchorMajorant, hzero]
    rw [hanchor]
    have hprod := residual_barrier_monomial_le T W₀ hW₀ μ
    calc
      (T.majorant (residualLeftPart μ) (residualRightPart μ) *
          ∏ j, residualBarrierLoss T.geometry S W₀ j ^ μ j) * (T.fastRadius / L) ^
            additiveFastDegree μ ≤
        (T.majorant (residualLeftPart μ) (residualRightPart μ) *
          L ^ additiveFastDegree μ) * (T.fastRadius / L) ^ additiveFastDegree μ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod (T.majorant_nonnegative _ _)) hρpow
      _ = T.majorant (residualLeftPart μ) (residualRightPart μ) *
          T.fastRadius ^ additiveFastDegree μ := by
        calc
          _ = T.majorant (residualLeftPart μ) (residualRightPart μ) *
              (L ^ additiveFastDegree μ * (T.fastRadius / L) ^ additiveFastDegree μ) := by ring
          _ = T.majorant (residualLeftPart μ) (residualRightPart μ) *
              (L * (T.fastRadius / L)) ^ additiveFastDegree μ := by rw [← mul_pow]
          _ = _ := by
            congr 1
            dsimp [L]
            field_simp [ne_of_gt hL]

private lemma residual_request_majorant_summable {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (r : AdditiveBTailRequest S) :
    Summable (fun ν : Fin r.dimension → ℕ =>
      T.majorant (residualLeftPart (r.index ν)) (residualRightPart (r.index ν)) *
        T.fastRadius ^ additiveFastDegree (r.index ν)) := by
  cases r with
  | left m =>
      simp only [AdditiveBTailRequest.dimension, AdditiveBTailRequest.index]
      simp_rw [residualLeftPart_append, residualRightPart_append]
      change Summable (fun ν : Fin S.right.count → ℕ =>
        T.majorant m ν * T.fastRadius ^ additiveFastDegree (Fin.append m ν))
      have hdeg (ν : Fin S.right.count → ℕ) :
          additiveFastDegree (Fin.append m ν) = (∑ i, m i) + ∑ j, ν j := by
        unfold additiveFastDegree
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
      have hrow : Summable (fun ν : Fin S.right.count → ℕ =>
          T.majorant m ν * T.fastRadius ^ (∑ j, ν j)) := by
        simpa [mul_comm] using T.rows_summable m
      have hscaled := hrow.mul_left (T.fastRadius ^ (∑ i, m i))
      apply hscaled.congr
      intro ν
      rw [hdeg ν, pow_add]
      ring
  | right n =>
      simp only [AdditiveBTailRequest.dimension, AdditiveBTailRequest.index]
      simp_rw [residualLeftPart_append, residualRightPart_append]
      change Summable (fun ν : Fin S.left.count → ℕ =>
        T.majorant ν n * T.fastRadius ^ additiveFastDegree (Fin.append ν n))
      have hdeg (ν : Fin S.left.count → ℕ) :
          additiveFastDegree (Fin.append ν n) = (∑ i, ν i) + ∑ j, n j := by
        unfold additiveFastDegree
        rw [Fin.sum_univ_add]
        simp only [Fin.append_left, Fin.append_right]
      have hcol : Summable (fun ν : Fin S.left.count → ℕ =>
          T.majorant ν n * T.fastRadius ^ (∑ i, ν i)) := by
        simpa [mul_comm] using T.columns_summable n
      have hscaled := hcol.mul_left (T.fastRadius ^ (∑ j, n j))
      apply hscaled.congr
      intro ν
      rw [hdeg ν, pow_add]
      ring

private lemma residual_fast_degree_append {S : AdditiveBSpec}
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    additiveFastDegree (Fin.append m n) = additiveFastDegree m + additiveFastDegree n := by
  simp only [additiveFastDegree, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

set_option maxHeartbeats 500000 in
open Classical in
private lemma residual_anchor_block_majorant_summable {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (r : AdditiveBTailRequest S) :
    ∃ ρ : ℝ, 0 < ρ ∧ Summable (fun μ : AdditiveFastIndex S =>
      (if μ ∈ residualRequestBlock r then residualAnchorMajorant T W₀ μ else 0) *
        ρ ^ additiveFastDegree μ) := by
  classical
  let ρ : ℝ := T.fastRadius /
    (1 + ∑ j, residualBarrierLoss T.geometry S W₀ j)
  have hρ : 0 < ρ := by
    dsimp [ρ]
    apply div_pos T.fastRadius_positive
    have hsum : 0 ≤ ∑ j, residualBarrierLoss T.geometry S W₀ j :=
      Finset.sum_nonneg fun j _ => residual_barrier_loss_nonneg T W₀ hW₀ j
    linarith
  have hanchor_nonneg (μ : AdditiveFastIndex S) :
      0 ≤ residualAnchorMajorant T W₀ μ :=
    residual_anchor_majorant_nonneg T W₀ hW₀ μ
  have hradius_nonneg : 0 ≤ ρ := hρ.le
  cases r with
  | left m =>
      let f : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) → ℝ := fun p =>
        if p.1 ≤ m then
          T.majorant p.1 p.2 *
            T.fastRadius ^ (additiveFastDegree p.1 + additiveFastDegree p.2)
        else 0
      have hf_nonneg (p : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ)) : 0 ≤ f p := by
        simp only [f]
        split_ifs
        · exact mul_nonneg (T.majorant_nonnegative _ _) (pow_nonneg T.fastRadius_positive.le _)
        · exact le_rfl
      have hf : Summable f := by
        rw [summable_prod_of_nonneg hf_nonneg]
        constructor
        · intro l
          by_cases hl : l ≤ m
          · have hrow := (T.rows_summable l).mul_left
              (T.fastRadius ^ additiveFastDegree l)
            apply hrow.congr
            intro n
            simp only [f, if_pos hl]
            rw [pow_add]
            simp only [additiveFastDegree]
            ring
          · have hzero : (fun n : Fin S.right.count → ℕ => f (l, n)) = 0 := by
              funext n
              simp [f, hl]
            rw [hzero]
            exact summable_zero
        · let bounded : Set (Fin S.left.count → ℕ) := {l | ∀ i, l i ≤ m i}
          have hbounded : bounded.Finite :=
            Set.Finite.pi' fun i => Set.finite_le_nat (m i)
          apply summable_of_ne_finset_zero (s := hbounded.toFinset)
          intro l hl
          have hl_not : ¬ l ≤ m := by
            intro hle
            apply hl
            have hle' : ∀ i, l i ≤ m i := Pi.le_def.mp hle
            exact hbounded.mem_toFinset.mpr hle'
          simp [f, hl_not]
      have hmajorant : Summable (fun μ : AdditiveFastIndex S =>
          (if residualLeftPart μ ≤ m then
            T.majorant (residualLeftPart μ) (residualRightPart μ) *
              T.fastRadius ^ additiveFastDegree μ else 0)) := by
        let H : AdditiveFastIndex S → ℝ := fun μ =>
          if residualLeftPart μ ≤ m then
            T.majorant (residualLeftPart μ) (residualRightPart μ) *
              T.fastRadius ^ additiveFastDegree μ else 0
        have hpair : Summable (fun p : (Fin S.left.count → ℕ) ×
            (Fin S.right.count → ℕ) => H (Fin.append p.1 p.2)) := by
          have hEq : (fun p : (Fin S.left.count → ℕ) ×
              (Fin S.right.count → ℕ) => H (Fin.append p.1 p.2)) = f := by
            funext p
            simp [H, f, residualLeftPart_append, residualRightPart_append,
              residual_fast_degree_append]
          rw [hEq]
          exact hf
        exact ((Fin.appendEquiv S.left.count S.right.count).summable_iff
          (f := H)).mp hpair
      have hsum : Summable (fun μ : AdditiveFastIndex S =>
          (if residualLeftPart μ ≤ m then residualAnchorMajorant T W₀ μ else 0) *
            ρ ^ additiveFastDegree μ) := by
        apply Summable.of_nonneg_of_le
          (fun μ => by
            split_ifs with hμ
            · exact mul_nonneg (hanchor_nonneg μ) (pow_nonneg hradius_nonneg _)
            · simp)
          (fun μ => by
            by_cases hμ : residualLeftPart μ ≤ m
            · simp only [if_pos hμ]
              exact residual_anchor_majorant_shrunk_le T W₀ hW₀ μ
            · simp [hμ])
          hmajorant
      refine ⟨ρ, hρ, ?_⟩
      simpa only [residualRequestBlock, Set.mem_setOf_eq] using hsum
  | right n =>
      let f : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ) → ℝ := fun p =>
        if p.1 ≤ n then
          T.majorant p.2 p.1 *
            T.fastRadius ^ (additiveFastDegree p.1 + additiveFastDegree p.2)
        else 0
      have hf_nonneg (p : (Fin S.right.count → ℕ) × (Fin S.left.count → ℕ)) : 0 ≤ f p := by
        simp only [f]
        split_ifs
        · exact mul_nonneg (T.majorant_nonnegative _ _) (pow_nonneg T.fastRadius_positive.le _)
        · exact le_rfl
      have hf : Summable f := by
        rw [summable_prod_of_nonneg hf_nonneg]
        constructor
        · intro n'
          by_cases hn : n' ≤ n
          · have hcol := (T.columns_summable n').mul_left
              (T.fastRadius ^ additiveFastDegree n')
            apply hcol.congr
            intro m
            simp only [f, if_pos hn]
            rw [pow_add]
            simp only [additiveFastDegree]
            ring
          · have hzero : (fun m : Fin S.left.count → ℕ => f (n', m)) = 0 := by
              funext m
              simp [f, hn]
            rw [hzero]
            exact summable_zero
        · let bounded : Set (Fin S.right.count → ℕ) := {l | ∀ i, l i ≤ n i}
          have hbounded : bounded.Finite :=
            Set.Finite.pi' fun i => Set.finite_le_nat (n i)
          apply summable_of_ne_finset_zero (s := hbounded.toFinset)
          intro l hl
          have hl_not : ¬ l ≤ n := by
            intro hle
            apply hl
            have hle' : ∀ i, l i ≤ n i := Pi.le_def.mp hle
            exact hbounded.mem_toFinset.mpr hle'
          simp [f, hl_not]
      have hmajorant : Summable (fun μ : AdditiveFastIndex S =>
          (if residualRightPart μ ≤ n then
            T.majorant (residualLeftPart μ) (residualRightPart μ) *
              T.fastRadius ^ additiveFastDegree μ else 0)) := by
        let H : AdditiveFastIndex S → ℝ := fun μ =>
          if residualRightPart μ ≤ n then
            T.majorant (residualLeftPart μ) (residualRightPart μ) *
              T.fastRadius ^ additiveFastDegree μ else 0
        have hpairSwap : Summable (fun p : (Fin S.left.count → ℕ) ×
            (Fin S.right.count → ℕ) => f (p.2, p.1)) := by
          exact (Equiv.prodComm (Fin S.left.count → ℕ) (Fin S.right.count → ℕ)).summable_iff
            (f := f) |>.mpr hf
        have hpair : Summable (fun p : (Fin S.left.count → ℕ) ×
            (Fin S.right.count → ℕ) => H (Fin.append p.1 p.2)) := by
          have hEq : (fun p : (Fin S.left.count → ℕ) ×
              (Fin S.right.count → ℕ) => H (Fin.append p.1 p.2)) =
              fun p => f (p.2, p.1) := by
            funext p
            simp [H, f, residualLeftPart_append, residualRightPart_append,
              residual_fast_degree_append, add_comm]
          rw [hEq]
          exact hpairSwap
        exact ((Fin.appendEquiv S.left.count S.right.count).summable_iff
          (f := H)).mp hpair
      have hsum : Summable (fun μ : AdditiveFastIndex S =>
          (if residualRightPart μ ≤ n then residualAnchorMajorant T W₀ μ else 0) *
            ρ ^ additiveFastDegree μ) := by
        apply Summable.of_nonneg_of_le
          (fun μ => by
            split_ifs with hμ
            · exact mul_nonneg (hanchor_nonneg μ) (pow_nonneg hradius_nonneg _)
            · simp)
          (fun μ => by
            by_cases hμ : residualRightPart μ ≤ n
            · simp only [if_pos hμ]
              exact residual_anchor_majorant_shrunk_le T W₀ hW₀ μ
            · simp [hμ])
          hmajorant
      refine ⟨ρ, hρ, ?_⟩
      simpa only [residualRequestBlock, Set.mem_setOf_eq] using hsum

private theorem residual_realFastPolynomial_coeff {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℝ) (m : Fin n →₀ ℕ) :
    (realFastPolynomial N c).coeff m =
      if ∑ i, m i ≤ N then c (fun i => m i) else 0 := by
  classical
  let S : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ S,
      MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · simp only [hN, ↓reduceIte]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, μm] using hi
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ hμ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · simp only [hN, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by
      simpa [S] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (μ i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hμN
      exact hN hμN
    simp [hnot]

private theorem residual_drift_majorant_le_convolution {S : AdditiveBSpec}
    (β δ : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S)
    (hβ : ∀ ν, 0 ≤ β ν) (hδ : ∀ ν, 0 ≤ δ ν) (hβ0 : β 0 = 0) :
    residualDriftMajorant S β δ μ ≤
      ∑ ν ∈ Finset.Iio μ, β (μ - ν) * δ ν := by
  classical
  let N := additiveFastDegree μ
  let P := realFastPolynomial N β
  let Q := realFastPolynomial N δ
  let m : Fin (S.left.count + S.right.count) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm μ
  let Dfin : Finset ((Fin (S.left.count + S.right.count) →₀ ℕ) ×
      (Fin (S.left.count + S.right.count) →₀ ℕ)) := Finset.antidiagonal m
  let idx : (Fin (S.left.count + S.right.count) →₀ ℕ) ×
      (Fin (S.left.count + S.right.count) →₀ ℕ) → AdditiveFastIndex S :=
    fun d i => d.2 i
  let term : AdditiveFastIndex S → ℝ := fun ν => β (μ - ν) * δ ν
  have hpt : ∀ d ∈ Dfin, ∀ i : Fin (S.left.count + S.right.count),
      d.1 i + d.2 i = μ i := by
    intro d hd i
    have hadd : d.1 + d.2 = m := Finset.mem_antidiagonal.mp (by simpa [Dfin] using hd)
    have hi := congrArg (fun v : Fin (S.left.count + S.right.count) →₀ ℕ => v i) hadd
    simpa [m, Finsupp.equivFunOnFinite] using hi
  have hsum_degree (d : (Fin (S.left.count + S.right.count) →₀ ℕ) ×
      (Fin (S.left.count + S.right.count) →₀ ℕ)) (hd : d ∈ Dfin) :
      (∑ i, d.1 i) + ∑ i, d.2 i = N := by
    calc
      (∑ i, d.1 i) + ∑ i, d.2 i = ∑ i, (d.1 i + d.2 i) :=
        Finset.sum_add_distrib.symm
      _ = ∑ i, μ i := Finset.sum_congr rfl (fun i _ => hpt d hd i)
      _ = N := by rfl
  have hPcoeff : ∀ d ∈ Dfin, P.coeff d.1 = β (fun i => d.1 i) := by
    intro d hd
    have hdegree : (∑ i, d.1 i) ≤ N := by
      have hs := hsum_degree d hd
      have hN : N = ∑ i, μ i := rfl
      rw [hN] at hs
      change (∑ i, d.1 i) + ∑ i, d.2 i = ∑ i, μ i at hs
      omega
    dsimp [P]
    rw [residual_realFastPolynomial_coeff, if_pos hdegree]
  have hQcoeff : ∀ d ∈ Dfin, Q.coeff d.2 = δ (idx d) := by
    intro d hd
    have hdegree : (∑ i, d.2 i) ≤ N := by
      have hs := hsum_degree d hd
      have hN : N = ∑ i, μ i := rfl
      rw [hN] at hs
      change (∑ i, d.1 i) + ∑ i, d.2 i = ∑ i, μ i at hs
      omega
    dsimp [Q, idx]
    rw [residual_realFastPolynomial_coeff, if_pos hdegree]
  have hsub : ∀ d ∈ Dfin, μ - idx d = fun i => d.1 i := by
    intro d hd
    funext i
    simp only [Pi.sub_apply, idx]
    have hi := hpt d hd i
    omega
  have hcoeffsum :
      (∑ d ∈ Dfin, P.coeff d.1 * Q.coeff d.2) ≤
        ∑ d ∈ Dfin, term (idx d) := by
    apply Finset.sum_le_sum
    intro d hd
    rw [hPcoeff d hd, hQcoeff d hd]
    have hs := hsub d hd
    simp only [term]
    rw [← hs]
  have hinj : Set.InjOn idx (↑Dfin : Set ((Fin (S.left.count + S.right.count) →₀ ℕ) ×
      (Fin (S.left.count + S.right.count) →₀ ℕ))) := by
    intro d hd e he hde
    have hsecond : d.2 = e.2 := by
      ext i
      exact congrFun hde i
    have haddD : d.1 + d.2 = m := Finset.mem_antidiagonal.mp (by simpa [Dfin] using hd)
    have haddE : e.1 + e.2 = m := Finset.mem_antidiagonal.mp (by simpa [Dfin] using he)
    apply Prod.ext
    · ext i
      have hdpt := congrArg (fun v : Fin (S.left.count + S.right.count) →₀ ℕ => v i) haddD
      have hept := congrArg (fun v : Fin (S.left.count + S.right.count) →₀ ℕ => v i) haddE
      have hi : d.2 i = e.2 i := congrFun hde i
      simp only [Finsupp.add_apply] at hdpt hept
      omega
    · exact hsecond
  have himage : Dfin.image idx ⊆ Finset.Iic μ := by
    intro ν hν
    rcases Finset.mem_image.mp hν with ⟨d, hd, rfl⟩
    apply Finset.mem_Iic.mpr
    intro i
    have hi := hpt d hd i
    change d.2 i ≤ μ i
    omega
  have himageSum : (∑ d ∈ Dfin, term (idx d)) =
      ∑ ν ∈ Dfin.image idx, term ν := by
    symm
    exact Finset.sum_image hinj
  have hterm_nonneg (ν : AdditiveFastIndex S) : 0 ≤ term ν :=
    mul_nonneg (hβ _) (hδ _)
  have hsumIic : (∑ ν ∈ Dfin.image idx, term ν) ≤
      ∑ ν ∈ Finset.Iic μ, term ν :=
    Finset.sum_le_sum_of_subset_of_nonneg himage (fun ν _ _ => hterm_nonneg ν)
  have hterm_top : term μ = 0 := by
    have hsubμ : μ - μ = 0 := by
      ext i
      simp
    simp [term, hsubμ, hβ0]
  have hmem_top : μ ∈ Finset.Iic μ := Finset.mem_Iic.mpr le_rfl
  have hsum_erase := Finset.sum_erase_add (Finset.Iic μ) term hmem_top
  have hIicIio : ∑ ν ∈ Finset.Iic μ, term ν = ∑ ν ∈ Finset.Iio μ, term ν := by
    calc
      ∑ ν ∈ Finset.Iic μ, term ν =
          (∑ ν ∈ (Finset.Iic μ).erase μ, term ν) + term μ := hsum_erase.symm
      _ = ∑ ν ∈ Finset.Iio μ, term ν := by simp [hterm_top]
  change (P * Q).coeff m ≤ ∑ ν ∈ Finset.Iio μ, term ν
  rw [MvPolynomial.coeff_mul]
  calc
    (∑ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        (realFastPolynomial (additiveFastDegree μ) β).coeff d.1 *
          (realFastPolynomial (additiveFastDegree μ) δ).coeff d.2)
        ≤ ∑ d ∈ Dfin, term (idx d) := by
          exact hcoeffsum
    _ = ∑ ν ∈ Dfin.image idx, term ν := himageSum
    _ ≤ ∑ ν ∈ Finset.Iic μ, term ν := hsumIic
    _ = ∑ ν ∈ Finset.Iio μ, term ν := hIicIio

private theorem residual_coeff_mul_congr {σ : Type*} [DecidableEq σ]
    (P Q P' Q' : MvPolynomial σ ℝ) (m : σ →₀ ℕ)
    (hP : ∀ a, a ≤ m → P.coeff a = P'.coeff a)
    (hQ : ∀ a, a ≤ m → Q.coeff a = Q'.coeff a) :
    (P * Q).coeff m = (P' * Q').coeff m := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hadd : d.1 + d.2 = m := Finset.mem_antidiagonal.mp hd
  have hleft : d.1 ≤ m := Finsupp.le_def.mpr fun i => by
    have hi := congrArg (fun f : σ →₀ ℕ => f i) hadd
    simp only [Finsupp.add_apply] at hi
    omega
  have hright : d.2 ≤ m := Finsupp.le_def.mpr fun i => by
    have hi := congrArg (fun f : σ →₀ ℕ => f i) hadd
    simp only [Finsupp.add_apply] at hi
    omega
  rw [hP d.1 hleft, hQ d.2 hright]

private theorem residual_coeff_pow_congr {σ : Type*} [DecidableEq σ]
    (P P' : MvPolynomial σ ℝ) (m : σ →₀ ℕ)
    (hP : ∀ a, a ≤ m → P.coeff a = P'.coeff a) :
    ∀ k a, a ≤ m → (P ^ k).coeff a = (P' ^ k).coeff a := by
  intro k
  induction k with
  | zero =>
      intro a ha
      simp
  | succ k ih =>
      intro a ha
      rw [pow_succ, pow_succ]
      exact residual_coeff_mul_congr (P ^ k) P (P' ^ k) P' a
        (fun b hb => ih b (le_trans hb ha))
        (fun b hb => hP b (le_trans hb ha))

private theorem residual_coeff_prod_congr {σ ι : Type*} [DecidableEq σ]
    (s : Finset ι) (P P' : ι → MvPolynomial σ ℝ) (m : σ →₀ ℕ)
    (hP : ∀ i, i ∈ s → ∀ a, a ≤ m → (P i).coeff a = (P' i).coeff a) :
    (∏ i ∈ s, P i).coeff m = (∏ i ∈ s, P' i).coeff m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact residual_coeff_mul_congr (P i) (∏ j ∈ s, P j) (P' i)
        (∏ j ∈ s, P' j) m
        (fun a ha => hP i (Finset.mem_insert_self i s) a ha)
        (fun a ha => ih a (fun j hj b hb =>
          hP j (Finset.mem_insert_of_mem hj) b (le_trans hb ha)))

private theorem residual_coeff_eval₂Hom_eq_sum {σ τ : Type*}
    (G : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ) (m : τ →₀ ℕ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C G P).coeff m =
      ∑ u ∈ P.support, P.coeff u * (∏ i ∈ u.support, G i ^ u i).coeff m := by
  classical
  have h : MvPolynomial.eval₂Hom MvPolynomial.C G P =
      ∑ u ∈ P.support,
        MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.monomial u (P.coeff u)) := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    exact map_sum _ _ _
  rw [h, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [MvPolynomial.eval₂Hom_monomial, MvPolynomial.coeff_C_mul, Finsupp.prod]

private theorem residual_coeff_eval₂Hom_congr {σ τ : Type*} [DecidableEq τ]
    (G G' : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ) (m : τ →₀ ℕ)
    (hG : ∀ i a, a ≤ m → (G i).coeff a = (G' i).coeff a) :
    (MvPolynomial.eval₂Hom MvPolynomial.C G P).coeff m =
      (MvPolynomial.eval₂Hom MvPolynomial.C G' P).coeff m := by
  rw [residual_coeff_eval₂Hom_eq_sum, residual_coeff_eval₂Hom_eq_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hprod := residual_coeff_prod_congr u.support
    (fun i => G i ^ u i) (fun i => G' i ^ u i) m (by
      intro i hi a ha
      exact residual_coeff_pow_congr (G i) (G' i) m (hG i) (u i) a ha)
  change P.coeff u * (∏ i ∈ u.support, G i ^ u i).coeff m =
    P.coeff u * (∏ i ∈ u.support, G' i ^ u i).coeff m
  rw [hprod]

set_option maxHeartbeats 500000 in
private theorem residualCompositionLinear_congr_of_le {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (β β' δ : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S)
    (hβ : ∀ ν, ν ≤ μ → β ν = β' ν) :
    residualCompositionLinear S F β δ μ = residualCompositionLinear S F β' δ μ := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let D := MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F)
  let G : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else realFastPolynomial N β
  let G' : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else realFastPolynomial N β'
  have hG : ∀ i a, a ≤ m → (G i).coeff a = (G' i).coeff a := by
    intro i a ha
    by_cases hi : i.val < n
    · simp [G, G', hi]
    · rw [Fin.eq_last_of_not_lt hi]
      have hlast : ¬ (Fin.last n).val < n := by simp
      simp only [G, G', hlast, ↓reduceDIte]
      rw [residual_realFastPolynomial_coeff, residual_realFastPolynomial_coeff]
      have hdegree : (∑ j, a j) ≤ N := by
        have ha' : ∀ j, a j ≤ m j := Finsupp.le_def.mp ha
        calc
          ∑ j, a j ≤ ∑ j, m j := Finset.sum_le_sum fun j _ => ha' j
          _ = ∑ j, μ j := by simp [m, n, Finsupp.equivFunOnFinite]
          _ = N := by rfl
      rw [if_pos hdegree, if_pos hdegree]
      apply hβ
      intro j
      have hj := Finsupp.le_def.mp ha j
      simpa [m, Finsupp.equivFunOnFinite] using hj
  have hcomp : ∀ a, a ≤ m →
      (MvPolynomial.eval₂Hom MvPolynomial.C G D).coeff a =
        (MvPolynomial.eval₂Hom MvPolynomial.C G' D).coeff a := by
    intro a ha
    apply residual_coeff_eval₂Hom_congr
    intro i b hb
    have hbm : b ≤ m := Finsupp.le_def.mpr fun j =>
      (Finsupp.le_def.mp hb j).trans (Finsupp.le_def.mp ha j)
    exact hG i b hbm
  have hmul := residual_coeff_mul_congr
    (MvPolynomial.eval₂Hom MvPolynomial.C G D) (realFastPolynomial N δ)
    (MvPolynomial.eval₂Hom MvPolynomial.C G' D) (realFastPolynomial N δ) m hcomp
    (fun _ _ => rfl)
  change (MvPolynomial.eval₂Hom MvPolynomial.C G D * realFastPolynomial N δ).coeff m =
    (MvPolynomial.eval₂Hom MvPolynomial.C G' D * realFastPolynomial N δ).coeff m
  exact hmul

private lemma residual_barrier_field_majorant_nonneg {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    0 ≤ residualBarrierFieldMajorant T.geometry S W₀ α := by
  unfold residualBarrierFieldMajorant
  apply mul_nonneg
  · by_cases hpure : ∀ j : Fin (S.left.count + S.right.count),
        α (Fin.castAdd 1 j) = 0
    · simp [residualFieldMajorant, hpure]
    · simp only [residualFieldMajorant, hpure, ↓reduceIte]
      have hfast : 0 ≤ residualCauchyConstant S / S.profileRadius := by
        apply div_nonneg
        · unfold residualCauchyConstant
          positivity
        · exact S.profileRadius_positive.le
      have hstate : 0 ≤ residualCauchyConstant S / S.stateRadius := by
        apply div_nonneg
        · unfold residualCauchyConstant
          positivity
        · exact S.stateRadius_positive.le
      exact mul_nonneg
        (mul_nonneg S.field.bound_positive.le (pow_nonneg hfast _))
        (pow_nonneg hstate _)
  · exact Finset.prod_nonneg fun j _ =>
      pow_nonneg (residual_barrier_loss_nonneg T W₀ hW₀ j) _

private lemma residual_barrier_field_majorant_le_geometric {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
    residualBarrierFieldMajorant T.geometry S W₀ α ≤
      S.field.bound *
        ((residualCauchyConstant S / S.profileRadius) *
          (1 + ∑ j, residualBarrierLoss T.geometry S W₀ j)) ^
          (∑ j, α (Fin.castSucc j)) *
        (residualCauchyConstant S / S.stateRadius) ^
          α (Fin.last (S.left.count + S.right.count)) := by
  let L : ℝ := 1 + ∑ j, residualBarrierLoss T.geometry S W₀ j
  have hL : 0 ≤ L := by
    dsimp [L]
    have hsum : 0 ≤ ∑ j, residualBarrierLoss T.geometry S W₀ j :=
      Finset.sum_nonneg fun j _ => residual_barrier_loss_nonneg T W₀ hW₀ j
    linarith
  have hfast : 0 ≤ residualCauchyConstant S / S.profileRadius := by
    apply div_nonneg
    · unfold residualCauchyConstant
      positivity
    · exact S.profileRadius_positive.le
  have hstate : 0 ≤ residualCauchyConstant S / S.stateRadius := by
    apply div_nonneg
    · unfold residualCauchyConstant
      positivity
    · exact S.stateRadius_positive.le
  have hprod := residual_barrier_monomial_le T W₀ hW₀
    (fun j => α (Fin.castSucc j))
  by_cases hpure : ∀ j : Fin (S.left.count + S.right.count),
      α (Fin.castAdd 1 j) = 0
  · rw [residualBarrierFieldMajorant, residualFieldMajorant, if_pos hpure]
    have hL' : 0 ≤ 1 + ∑ j, residualBarrierLoss T.geometry S W₀ j := by
      simpa [L] using hL
    simpa only [zero_mul] using
      (mul_nonneg
        (mul_nonneg S.field.bound_positive.le
          (pow_nonneg (mul_nonneg hfast hL') _))
        (pow_nonneg hstate _))
  · have hprod' :
        (∏ j, residualBarrierLoss T.geometry S W₀ j ^ α (Fin.castSucc j)) ≤
          L ^ (∑ j, α (Fin.castSucc j)) := by
      simpa [L, additiveFastDegree] using hprod
    rw [residualBarrierFieldMajorant, residualFieldMajorant, if_neg hpure]
    calc
      S.field.bound * (residualCauchyConstant S / S.profileRadius) ^
          (∑ j, α (Fin.castSucc j)) *
          (residualCauchyConstant S / S.stateRadius) ^
            α (Fin.last (S.left.count + S.right.count)) *
          ∏ j, residualBarrierLoss T.geometry S W₀ j ^ α (Fin.castSucc j) ≤
        S.field.bound * (residualCauchyConstant S / S.profileRadius) ^
          (∑ j, α (Fin.castSucc j)) *
          (residualCauchyConstant S / S.stateRadius) ^
            α (Fin.last (S.left.count + S.right.count)) * L ^
              (∑ j, α (Fin.castSucc j)) := by
        have hcoeff : 0 ≤ S.field.bound *
            (residualCauchyConstant S / S.profileRadius) ^
              (∑ j, α (Fin.castSucc j)) *
            (residualCauchyConstant S / S.stateRadius) ^
              α (Fin.last (S.left.count + S.right.count)) :=
          mul_nonneg
            (mul_nonneg S.field.bound_positive.le (pow_nonneg hfast _))
            (pow_nonneg hstate _)
        exact mul_le_mul_of_nonneg_left hprod' hcoeff
      _ = S.field.bound *
          ((residualCauchyConstant S / S.profileRadius) * L) ^
            (∑ j, α (Fin.castSucc j)) *
          (residualCauchyConstant S / S.stateRadius) ^
            α (Fin.last (S.left.count + S.right.count)) := by
        rw [mul_pow]
        ring

private lemma residual_realFastPolynomial_coeff_nonneg {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℝ) (hc : ∀ ν, 0 ≤ c ν) (m : Fin n →₀ ℕ) :
    0 ≤ (realFastPolynomial N c).coeff m := by
  rw [residual_realFastPolynomial_coeff]
  split_ifs
  · exact hc _
  · exact le_rfl

private theorem residual_coeff_mul_nonneg {σ : Type*} [DecidableEq σ]
    (P Q : MvPolynomial σ ℝ) (hP : ∀ m, 0 ≤ P.coeff m) (hQ : ∀ m, 0 ≤ Q.coeff m)
    (m : σ →₀ ℕ) : 0 ≤ (P * Q).coeff m := by
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (hP p.1) (hQ p.2)

private theorem residual_coeff_pow_nonneg {σ : Type*} [DecidableEq σ]
    (P : MvPolynomial σ ℝ) (hP : ∀ m, 0 ≤ P.coeff m) :
    ∀ (k : ℕ) (m : σ →₀ ℕ), 0 ≤ (P ^ k).coeff m := by
  intro k
  induction k with
  | zero =>
      intro m
      rw [pow_zero, MvPolynomial.coeff_one]
      split_ifs <;> simp
  | succ k ih =>
      intro m
      rw [pow_succ]
      exact residual_coeff_mul_nonneg (P ^ k) P ih hP m

private theorem residual_coeff_prod_nonneg {σ ι : Type*} [DecidableEq σ]
    (s : Finset ι) (P : ι → MvPolynomial σ ℝ)
    (hP : ∀ i, i ∈ s → ∀ m, 0 ≤ (P i).coeff m) (m : σ →₀ ℕ) :
    0 ≤ (∏ i ∈ s, P i).coeff m := by
  classical
  revert m
  induction s using Finset.induction_on with
  | empty =>
      intro m
      rw [Finset.prod_empty, MvPolynomial.coeff_one]
      split_ifs <;> simp
  | @insert i s hi ih =>
      intro m
      rw [Finset.prod_insert hi]
      exact residual_coeff_mul_nonneg (P i) (∏ j ∈ s, P j)
        (hP i (Finset.mem_insert_self i s))
        (ih (fun j hj => hP j (Finset.mem_insert_of_mem hj))) m

private theorem residual_coeff_eval₂Hom_nonneg {σ τ : Type*} [DecidableEq τ]
    (G : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ)
    (hG : ∀ i m, 0 ≤ (G i).coeff m) (hP : ∀ m, 0 ≤ P.coeff m)
    (m : τ →₀ ℕ) :
    0 ≤ (MvPolynomial.eval₂Hom MvPolynomial.C G P).coeff m := by
  rw [residual_coeff_eval₂Hom_eq_sum]
  apply Finset.sum_nonneg
  intro u hu
  exact mul_nonneg (hP u)
    (residual_coeff_prod_nonneg u.support (fun i => G i ^ u i)
      (fun i _ => residual_coeff_pow_nonneg (G i) (hG i) (u i)) m)

private theorem residualCompositionLinear_nonneg {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (β δ : AdditiveFastIndex S → ℝ) (hF : ∀ α, 0 ≤ F α)
    (hβ : ∀ ν, 0 ≤ β ν) (hδ : ∀ ν, 0 ≤ δ ν) (μ : AdditiveFastIndex S) :
    0 ≤ residualCompositionLinear S F β δ μ := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let D := MvPolynomial.pderiv (Fin.last n) (realFastPolynomial N F)
  let G : Fin (n + 1) → MvPolynomial (Fin n) ℝ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else realFastPolynomial N β
  have hR : ∀ a, 0 ≤ (realFastPolynomial N F).coeff a :=
    fun a => residual_realFastPolynomial_coeff_nonneg N F hF a
  have hD : ∀ a, 0 ≤ D.coeff a := by
    intro a
    dsimp [D]
    rw [MvPolynomial.coeff_pderiv]
    exact mul_nonneg (hR _) (add_nonneg (Nat.cast_nonneg _) (by norm_num))
  have hT : ∀ a, 0 ≤ (realFastPolynomial N β).coeff a :=
    fun a => residual_realFastPolynomial_coeff_nonneg N β hβ a
  have hG : ∀ i a, 0 ≤ (G i).coeff a := by
    intro i a
    by_cases hi : i.val < n
    · simp only [G, dif_pos hi, MvPolynomial.coeff_X]
      split_ifs <;> simp
    · simpa [G, hi] using hT a
  have hE : ∀ a, 0 ≤ (MvPolynomial.eval₂Hom MvPolynomial.C G D).coeff a :=
    fun a => residual_coeff_eval₂Hom_nonneg G D hG hD a
  have hQ : ∀ a, 0 ≤ (realFastPolynomial N δ).coeff a :=
    fun a => residual_realFastPolynomial_coeff_nonneg N δ hδ a
  change 0 ≤
    (MvPolynomial.eval₂Hom MvPolynomial.C G D * realFastPolynomial N δ).coeff m
  exact residual_coeff_mul_nonneg _ _ hE hQ m

private theorem residualDriftMajorant_nonneg {S : AdditiveBSpec}
    (β βc : AdditiveFastIndex S → ℝ) (hβ : ∀ ν, 0 ≤ β ν)
    (hβc : ∀ ν, 0 ≤ βc ν) (μ : AdditiveFastIndex S) :
    0 ≤ residualDriftMajorant S β βc μ := by
  dsimp [residualDriftMajorant]
  exact residual_coeff_mul_nonneg _ _
    (fun a => residual_realFastPolynomial_coeff_nonneg _ β hβ a)
    (fun a => residual_realFastPolynomial_coeff_nonneg _ βc hβc a) _

open Classical in
private theorem residualDifferenceBound_eq {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (J cauchy B0 β βc β' : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S) :
    residualDifferenceBound S F J cauchy B0 β βc β' μ =
      let δ : AdditiveFastIndex S → ℝ := fun ν =>
        if h : ν < μ then (residualDifferenceBound S F J cauchy B0 β βc β' ν).1 else 0
      let δc : AdditiveFastIndex S → ℝ := fun ν =>
        if h : ν < μ then (residualDifferenceBound S F J cauchy B0 β βc β' ν).2 else 0
      (if additiveImbalance S μ ≠ 0 then
          J μ * (B0 μ + residualCompositionLinear S F β δ μ +
            (cauchy μ * residualDriftMajorant S δ βc μ +
              residualDriftMajorant S β' δc μ))
        else 0,
       if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
          residualCompositionLinear S F β δ μ else 0) := by
  classical
  rw [residualDifferenceBound, WellFounded.fix_eq]

private theorem residualDifferenceBound_nonneg {S : AdditiveBSpec}
    (F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ)
    (J cauchy B0 β βc β' : AdditiveFastIndex S → ℝ)
    (hF : ∀ α, 0 ≤ F α) (hJ : ∀ μ, 0 ≤ J μ) (hcauchy : ∀ μ, 0 ≤ cauchy μ)
    (hB0 : ∀ μ, 0 ≤ B0 μ) (hβ : ∀ μ, 0 ≤ β μ) (hβc : ∀ μ, 0 ≤ βc μ)
    (hβ' : ∀ μ, 0 ≤ β' μ) (μ : AdditiveFastIndex S) :
    0 ≤ (residualDifferenceBound S F J cauchy B0 β βc β' μ).1 ∧
      0 ≤ (residualDifferenceBound S F J cauchy B0 β βc β' μ).2 := by
  classical
  induction μ using (wellFounded_lt (α := AdditiveFastIndex S)).induction with
  | h μ ih =>
      let δ : AdditiveFastIndex S → ℝ := fun ν =>
        if h : ν < μ then (residualDifferenceBound S F J cauchy B0 β βc β' ν).1 else 0
      let δc : AdditiveFastIndex S → ℝ := fun ν =>
        if h : ν < μ then (residualDifferenceBound S F J cauchy B0 β βc β' ν).2 else 0
      have hδ : ∀ ν, 0 ≤ δ ν := by
        intro ν
        dsimp [δ]
        split_ifs with hν
        · exact (ih ν hν).1
        · exact le_rfl
      have hδc : ∀ ν, 0 ≤ δc ν := by
        intro ν
        dsimp [δc]
        split_ifs with hν
        · exact (ih ν hν).2
        · exact le_rfl
      have hcomp : 0 ≤ residualCompositionLinear S F β δ μ :=
        residualCompositionLinear_nonneg F β δ hF hβ hδ μ
      have hdrift₁ : 0 ≤ residualDriftMajorant S δ βc μ :=
        residualDriftMajorant_nonneg δ βc hδ hβc μ
      have hdrift₂ : 0 ≤ residualDriftMajorant S β' δc μ :=
        residualDriftMajorant_nonneg β' δc hβ' hδc μ
      rw [residualDifferenceBound_eq]
      dsimp only
      constructor
      · split_ifs with h
        · exact mul_nonneg (hJ μ)
            (add_nonneg (add_nonneg (hB0 μ) hcomp)
              (add_nonneg (mul_nonneg (hcauchy μ) hdrift₁) hdrift₂))
        · exact le_rfl
      · split_ifs with h
        · exact hcomp
        · exact le_rfl

private theorem residual_anchor_composition_kernel {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (r : AdditiveBTailRequest S)
    (hclosed : ∀ μ ν : AdditiveFastIndex S, ν ≤ μ →
      μ ∈ residualRequestBlock r → ν ∈ residualRequestBlock r) :
    ∃ a : AdditiveFastIndex S → ℝ,
      (∀ α, 0 ≤ a α) ∧ a 0 = 0 ∧
      (∃ ρa, 0 < ρa ∧ Summable (fun α => a α * ρa ^ additiveFastDegree α)) ∧
      ∀ μ ∈ residualRequestBlock r, ∀ δ : AdditiveFastIndex S → ℝ,
        (∀ ν, 0 ≤ δ ν) →
        residualCompositionLinear S (fun α => residualBarrierFieldMajorant T.geometry S W₀ α)
          (residualAnchorMajorant T W₀) δ μ ≤
          ∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν := by
  classical
  let β : AdditiveFastIndex S → ℝ := fun ν =>
    if ν ∈ residualRequestBlock r then residualAnchorMajorant T W₀ ν else 0
  have hβ : ∀ ν, 0 ≤ β ν := by
    intro ν
    dsimp [β]
    split_ifs with h
    · exact residual_anchor_majorant_nonneg T W₀ hW₀ ν
    · exact le_rfl
  have hβ0 : β 0 = 0 := by
    simp [β, residualAnchorMajorant]
  obtain ⟨ρ₀, hρ₀, hβsum⟩ := residual_anchor_block_majorant_summable T W₀ hW₀ r
  have hβsum' : Summable (fun ν => β ν * ρ₀ ^ additiveFastDegree ν) := by
    simpa [β] using hβsum
  let F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ :=
    fun α => residualBarrierFieldMajorant T.geometry S W₀ α
  let A : ℝ := (residualCauchyConstant S / S.profileRadius) *
    (1 + ∑ j, residualBarrierLoss T.geometry S W₀ j)
  let Cv : ℝ := residualCauchyConstant S / S.stateRadius
  have hF : ∀ α, 0 ≤ F α := by
    intro α
    exact residual_barrier_field_majorant_nonneg T W₀ hW₀ α
  have hpure : ∀ α, (∀ j, α (Fin.castSucc j) = 0) → F α = 0 := by
    intro α hα
    have hfast : ∀ j : Fin (S.left.count + S.right.count),
        α (Fin.castAdd 1 j) = 0 := by
      intro j
      have heq : Fin.castSucc j = Fin.castAdd 1 j := by
        apply Fin.ext
        rfl
      rw [← heq]
      exact hα j
    simp [F, residualBarrierFieldMajorant, residualFieldMajorant, hfast]
  have hFgeo : ∀ α, F α ≤ S.field.bound * A ^ (∑ j, α (Fin.castSucc j)) *
      Cv ^ α (Fin.last (S.left.count + S.right.count)) := by
    intro α
    simpa [F, A, Cv] using
      (residual_barrier_field_majorant_le_geometric T W₀ hW₀ α)
  obtain ⟨a, ha, ha0, ⟨ρa, hρa, hasum⟩, hconv⟩ :=
    residualCompositionLinear_le_convolution S F hF hpure S.field.bound A Cv hFgeo
      β hβ hβ0 hρ₀ hβsum'
  refine ⟨a, ha, ha0, ⟨ρa, hρa, hasum⟩, ?_⟩
  intro μ hμ δ hδ
  have hlocal : ∀ ν, ν ≤ μ → residualAnchorMajorant T W₀ ν = β ν := by
    intro ν hν
    have hνblock := hclosed μ ν hν hμ
    simp [β, hνblock]
  rw [residualCompositionLinear_congr_of_le F
    (residualAnchorMajorant T W₀) β δ μ hlocal]
  exact hconv β δ (fun ν => ⟨hβ ν, le_rfl⟩) hδ μ

private theorem residual_realFastPolynomial_coeff_congr_of_le {n : ℕ} (N : ℕ)
    (c c' : (Fin n → ℕ) → ℝ) (m : Fin n →₀ ℕ)
    (hcc' : ∀ ν, ν ≤ (fun i => m i) → c ν = c' ν) :
    (realFastPolynomial N c).coeff m = (realFastPolynomial N c').coeff m := by
  rw [residual_realFastPolynomial_coeff, residual_realFastPolynomial_coeff]
  split_ifs
  · congr 1
    exact hcc' (fun i => m i) le_rfl
  · rfl

private theorem residualDriftMajorant_congr_of_le {S : AdditiveBSpec}
    (β β' δ δ' : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S)
    (hβ : ∀ ν, ν ≤ μ → β ν = β' ν) (hδ : ∀ ν, ν ≤ μ → δ ν = δ' ν) :
    residualDriftMajorant S β δ μ = residualDriftMajorant S β' δ' μ := by
  classical
  let N := additiveFastDegree μ
  let m : Fin (S.left.count + S.right.count) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm μ
  apply residual_coeff_mul_congr (realFastPolynomial N β) (realFastPolynomial N δ)
    (realFastPolynomial N β') (realFastPolynomial N δ') m
  · intro a ha
    apply residual_realFastPolynomial_coeff_congr_of_le N β β' a
    intro ν hν
    apply hβ ν
    intro i
    calc
      ν i ≤ a i := hν i
      _ ≤ μ i := by
        have hi := Finsupp.le_def.mp ha i
        simpa [m, Finsupp.equivFunOnFinite] using hi
  · intro a ha
    apply residual_realFastPolynomial_coeff_congr_of_le N δ δ' a
    intro ν hν
    apply hδ ν
    intro i
    calc
      ν i ≤ a i := hν i
      _ ≤ μ i := by
        have hi := Finsupp.le_def.mp ha i
        simpa [m, Finsupp.equivFunOnFinite] using hi

private theorem residualDriftMajorant_comm {S : AdditiveBSpec}
    (β δ : AdditiveFastIndex S → ℝ) (μ : AdditiveFastIndex S) :
    residualDriftMajorant S β δ μ = residualDriftMajorant S δ β μ := by
  unfold residualDriftMajorant
  exact congrArg (fun P : MvPolynomial (Fin (S.left.count + S.right.count)) ℝ =>
    P.coeff (Finsupp.equivFunOnFinite.symm μ)) (mul_comm _ _)

private def residualRequestSide {S : AdditiveBSpec} : AdditiveBTailRequest S → Bool
  | .left _ => true
  | .right _ => false

private def residualRequestFixedDegree {S : AdditiveBSpec} : AdditiveBTailRequest S → ℕ
  | .left m => ∑ i, m i
  | .right n => ∑ j, n j

private lemma residual_reservoir_cauchy_le_on_request_block {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (r : AdditiveBTailRequest S)
    (μ : AdditiveFastIndex S) (hμ : μ ∈ residualRequestBlock r) :
    residualReservoirCauchy T (residualSideDegree (residualRequestSide r) μ) ≤
      (2 : ℝ) ^ (residualRequestFixedDegree r + 2) / T.stateRadius := by
  cases r with
  | left m =>
      have hdegree : residualSideDegree true μ ≤ ∑ i, m i := by
        change residualLeftPart μ ≤ m at hμ
        simp only [residualSideDegree, ↓reduceIte]
        exact Finset.sum_le_sum fun i _ => hμ i
      change residualReservoirCauchy T (residualSideDegree true μ) ≤
        (2 : ℝ) ^ ((∑ i, m i) + 2) / T.stateRadius
      unfold residualReservoirCauchy
      apply div_le_div_of_nonneg_right _ T.stateRadius_positive.le
      have hn : 2 ^ (residualSideDegree true μ + 2) ≤ 2 ^ ((∑ i, m i) + 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hdegree 2)
      exact_mod_cast hn
  | right n =>
      have hdegree : residualSideDegree false μ ≤ ∑ j, n j := by
        change residualRightPart μ ≤ n at hμ
        simp only [residualSideDegree, Bool.false_eq_true, ↓reduceIte]
        exact Finset.sum_le_sum fun j _ => hμ j
      change residualReservoirCauchy T (residualSideDegree false μ) ≤
        (2 : ℝ) ^ ((∑ j, n j) + 2) / T.stateRadius
      unfold residualReservoirCauchy
      apply div_le_div_of_nonneg_right _ T.stateRadius_positive.le
      have hn : 2 ^ (residualSideDegree false μ + 2) ≤ 2 ^ ((∑ j, n j) + 2) :=
        Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hdegree 2)
      exact_mod_cast hn

private def residualAnchorInitialMajorant {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (μ : AdditiveFastIndex S) : ℝ :=
  T.majorant (residualLeftPart μ) (residualRightPart μ) *
    ∏ j, residualBarrierLoss T.geometry S W₀ j ^ μ j

private lemma residual_anchor_initial_majorant_geometric_on_block {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (r : AdditiveBTailRequest S) :
    ∃ C₁ Λ₁ : ℝ, 0 ≤ C₁ ∧ 0 < Λ₁ ∧
      ∀ μ ∈ residualRequestBlock r,
        residualAnchorInitialMajorant T W₀ μ ≤ C₁ * Λ₁ ^ additiveFastDegree μ := by
  classical
  let β : AdditiveFastIndex S → ℝ := fun μ =>
    if μ ∈ residualRequestBlock r then residualAnchorMajorant T W₀ μ else 0
  obtain ⟨ρ, hρ, hsum⟩ := residual_anchor_block_majorant_summable T W₀ hW₀ r
  have hβ : ∀ μ, 0 ≤ β μ := by
    intro μ
    dsimp [β]
    split_ifs with h
    · exact residual_anchor_majorant_nonneg T W₀ hW₀ μ
    · exact le_rfl
  have hsum' : Summable (fun μ => β μ * ρ ^ additiveFastDegree μ) := by
    simpa [β] using hsum
  have hterm_nonneg (μ : AdditiveFastIndex S) :
      0 ≤ β μ * ρ ^ additiveFastDegree μ :=
    mul_nonneg (hβ μ) (pow_nonneg hρ.le _)
  let M : ℝ := ∑' μ, β μ * ρ ^ additiveFastDegree μ
  have hM : 0 ≤ M := by
    dsimp [M]
    exact tsum_nonneg hterm_nonneg
  have hterm_le (μ : AdditiveFastIndex S) :
      β μ * ρ ^ additiveFastDegree μ ≤ M := by
    have h := hsum'.sum_le_tsum ({μ} : Finset (AdditiveFastIndex S))
      (fun ν _ => hterm_nonneg ν)
    simpa [M] using h
  let C₁ : ℝ := M + T.majorant 0 0
  let Λ₁ : ℝ := max (1 / ρ) 1
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    exact add_nonneg hM (T.majorant_nonnegative 0 0)
  have hΛ₁ : 0 < Λ₁ := by
    dsimp [Λ₁]
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hInvρ : 1 / ρ ≤ Λ₁ := by
    dsimp [Λ₁]
    exact le_max_left _ _
  refine ⟨C₁, Λ₁, hC₁, hΛ₁, ?_⟩
  intro μ hμ
  by_cases hzero : μ = 0
  · subst μ
    have hbase : residualAnchorInitialMajorant T W₀ 0 = T.majorant 0 0 := by
      simp [residualAnchorInitialMajorant, residualLeftPart_zero, residualRightPart_zero]
    rw [hbase]
    simp only [additiveFastDegree, Pi.zero_apply, Finset.sum_const_zero, pow_zero, mul_one]
    dsimp [C₁]
    linarith [hM]
  · have hcoeff : residualAnchorInitialMajorant T W₀ μ = β μ := by
      simp [β, hμ, residualAnchorInitialMajorant, residualAnchorMajorant, hzero]
    have hprod : residualAnchorInitialMajorant T W₀ μ * ρ ^ additiveFastDegree μ ≤ M := by
      rw [hcoeff]
      exact hterm_le μ
    have hpowρ : 0 < ρ ^ additiveFastDegree μ := pow_pos hρ _
    have hdiv : residualAnchorInitialMajorant T W₀ μ ≤
        M / ρ ^ additiveFastDegree μ :=
      (le_div_iff₀ hpowρ).2 (by simpa [mul_comm] using hprod)
    have hpow : (1 / ρ) ^ additiveFastDegree μ ≤ Λ₁ ^ additiveFastDegree μ :=
      pow_le_pow_left₀ (by positivity) hInvρ _
    calc
      residualAnchorInitialMajorant T W₀ μ ≤ M / ρ ^ additiveFastDegree μ := hdiv
      _ = M * (1 / ρ) ^ additiveFastDegree μ := by
        rw [div_eq_mul_inv, one_div, ← inv_pow]
      _ ≤ M * Λ₁ ^ additiveFastDegree μ :=
        mul_le_mul_of_nonneg_left hpow hM
      _ ≤ C₁ * Λ₁ ^ additiveFastDegree μ := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hΛ₁.le _)
        dsimp [C₁]
        exact le_add_of_nonneg_right (T.majorant_nonnegative 0 0)

set_option maxHeartbeats 1000000 in
private theorem residual_anchor_total_kernel {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    (r : AdditiveBTailRequest S)
    (hclosed : ∀ μ ν : AdditiveFastIndex S, ν ≤ μ →
      μ ∈ residualRequestBlock r → ν ∈ residualRequestBlock r) :
    ∃ k : AdditiveFastIndex S → ℝ, (∀ α, 0 ≤ k α) ∧ k 0 = 0 ∧
      (∃ ρ, 0 < ρ ∧ Summable (fun α => k α * ρ ^ additiveFastDegree α)) ∧
      ∀ μ ∈ residualRequestBlock r, ∀ δ δc : AdditiveFastIndex S → ℝ,
        (∀ ν, 0 ≤ δ ν) → (∀ ν, 0 ≤ δc ν) →
        residualCompositionLinear S
            (fun α => residualBarrierFieldMajorant T.geometry S W₀ α)
            (residualAnchorMajorant T W₀) δ μ +
          residualReservoirCauchy T (residualSideDegree (residualRequestSide r) μ) *
            residualDriftMajorant S δ (residualAnchorMajorant T W₀) μ +
          residualDriftMajorant S (fun ν => (4 / T.stateRadius) *
            residualAnchorMajorant T W₀ ν) δc μ ≤
          ∑ ν ∈ Finset.Iio μ,
            k (μ - ν) * (δ ν + δc ν) := by
  classical
  let β : AdditiveFastIndex S → ℝ := fun ν =>
    if ν ∈ residualRequestBlock r then residualAnchorMajorant T W₀ ν else 0
  let D : ℝ := 4 / T.stateRadius
  let βc : AdditiveFastIndex S → ℝ := fun ν =>
    if ν ∈ residualRequestBlock r then D * residualAnchorMajorant T W₀ ν else 0
  let Cc : ℝ := (2 : ℝ) ^ (residualRequestFixedDegree r + 2) / T.stateRadius
  have hβ : ∀ ν, 0 ≤ β ν := by
    intro ν
    dsimp [β]
    split_ifs with h
    · exact residual_anchor_majorant_nonneg T W₀ hW₀ ν
    · exact le_rfl
  have hβ0 : β 0 = 0 := by simp [β, residualAnchorMajorant]
  have hD : 0 ≤ D := by
    dsimp [D]
    exact div_nonneg (by norm_num) T.stateRadius_positive.le
  have hβc : ∀ ν, 0 ≤ βc ν := by
    intro ν
    dsimp [βc]
    split_ifs with h
    · exact mul_nonneg hD (residual_anchor_majorant_nonneg T W₀ hW₀ ν)
    · exact le_rfl
  have hβc0 : βc 0 = 0 := by simp [βc, residualAnchorMajorant]
  have hmajorant0 : residualAnchorMajorant T W₀ 0 = 0 := by
    simp [residualAnchorMajorant]
  have hCc : 0 ≤ Cc := by
    dsimp [Cc]
    exact div_nonneg (pow_nonneg (by norm_num) _) T.stateRadius_positive.le
  obtain ⟨ρ₀, hρ₀, hβsum⟩ := residual_anchor_block_majorant_summable T W₀ hW₀ r
  have hβsum' : Summable (fun ν => β ν * ρ₀ ^ additiveFastDegree ν) := by
    simpa [β] using hβsum
  have hβcsum' : Summable (fun ν => βc ν * ρ₀ ^ additiveFastDegree ν) := by
    have hs := hβsum'.mul_left D
    simpa [βc, β, D, mul_assoc] using hs
  let F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ :=
    fun α => residualBarrierFieldMajorant T.geometry S W₀ α
  let A : ℝ := (residualCauchyConstant S / S.profileRadius) *
    (1 + ∑ j, residualBarrierLoss T.geometry S W₀ j)
  let Cv : ℝ := residualCauchyConstant S / S.stateRadius
  have hF : ∀ α, 0 ≤ F α := by
    intro α
    exact residual_barrier_field_majorant_nonneg T W₀ hW₀ α
  have hpure : ∀ α, (∀ j, α (Fin.castSucc j) = 0) → F α = 0 := by
    intro α hα
    have hfast : ∀ j : Fin (S.left.count + S.right.count),
        α (Fin.castAdd 1 j) = 0 := by
      intro j
      have heq : Fin.castSucc j = Fin.castAdd 1 j := by
        apply Fin.ext
        rfl
      rw [← heq]
      exact hα j
    simp [F, residualBarrierFieldMajorant, residualFieldMajorant, hfast]
  have hFgeo : ∀ α, F α ≤ S.field.bound * A ^ (∑ j, α (Fin.castSucc j)) *
      Cv ^ α (Fin.last (S.left.count + S.right.count)) := by
    intro α
    simpa [F, A, Cv] using
      (residual_barrier_field_majorant_le_geometric T W₀ hW₀ α)
  obtain ⟨a, ha, ha0, ⟨ρa, hρa, hasumA⟩, hcomp⟩ :=
    residualCompositionLinear_le_convolution S F hF hpure S.field.bound A Cv hFgeo
      β hβ hβ0 hρ₀ hβsum'
  let ρ : ℝ := min ρ₀ ρa
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min hρ₀ hρa
  have hβsumρ : Summable (fun α => β α * ρ ^ additiveFastDegree α) :=
    Summable.of_nonneg_of_le
      (fun α => mul_nonneg (hβ α) (pow_nonneg hρ.le _))
      (fun α => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hρ.le (min_le_left _ _) _) (hβ α)) hβsum'
  have hβcsumρ : Summable (fun α => βc α * ρ ^ additiveFastDegree α) :=
    Summable.of_nonneg_of_le
      (fun α => mul_nonneg (hβc α) (pow_nonneg hρ.le _))
      (fun α => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hρ.le (min_le_left _ _) _) (hβc α)) hβcsum'
  have hasumρ : Summable (fun α => a α * ρ ^ additiveFastDegree α) :=
    Summable.of_nonneg_of_le
      (fun α => mul_nonneg (ha α) (pow_nonneg hρ.le _))
      (fun α => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hρ.le (min_le_right _ _) _) (ha α)) hasumA
  let k : AdditiveFastIndex S → ℝ := fun α => a α + (Cc + 1) * β α + βc α
  have hk : ∀ α, 0 ≤ k α := by
    intro α
    dsimp [k]
    exact add_nonneg (add_nonneg (ha α) (mul_nonneg (by linarith) (hβ α))) (hβc α)
  have hk0 : k 0 = 0 := by simp [k, ha0, hβ0, hβc0]
  have hksum : Summable (fun α => k α * ρ ^ additiveFastDegree α) := by
    have hsum := (hasumρ.add (hβsumρ.mul_left (Cc + 1))).add hβcsumρ
    simpa [k, mul_add, add_mul, mul_assoc] using hsum
  refine ⟨k, hk, hk0, ⟨ρ, hρ, hksum⟩, ?_⟩
  intro μ hμ δ δc hδ hδc
  have hlocal : ∀ ν, ν ≤ μ → residualAnchorMajorant T W₀ ν = β ν := by
    intro ν hν
    have hνblock := hclosed μ ν hν hμ
    simp [β, hνblock]
  have hlocalc : ∀ ν, ν ≤ μ → (4 / T.stateRadius) *
      residualAnchorMajorant T W₀ ν = βc ν := by
    intro ν hν
    have hνblock := hclosed μ ν hν hμ
    simp [βc, D, hνblock]
  have hcomp' : residualCompositionLinear S F (residualAnchorMajorant T W₀) δ μ ≤
      ∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν :=
    (residualCompositionLinear_congr_of_le F (residualAnchorMajorant T W₀)
      β δ μ hlocal).trans_le (hcomp β δ (fun ν => ⟨hβ ν, le_rfl⟩) hδ μ)
  have hconvβ (η : AdditiveFastIndex S → ℝ) (hη : ∀ ν, 0 ≤ η ν) :
      residualDriftMajorant S β η μ ≤
        ∑ ν ∈ Finset.Iio μ, β (μ - ν) * η ν :=
    residual_drift_majorant_le_convolution β η μ hβ hη hβ0
  have hconvβc (η : AdditiveFastIndex S → ℝ) (hη : ∀ ν, 0 ≤ η ν) :
      residualDriftMajorant S βc η μ ≤
        ∑ ν ∈ Finset.Iio μ, βc (μ - ν) * η ν :=
    residual_drift_majorant_le_convolution βc η μ hβc hη hβc0
  have hconvδ : residualDriftMajorant S (residualAnchorMajorant T W₀) δ μ ≤
      ∑ ν ∈ Finset.Iio μ, β (μ - ν) * δ ν := by
    calc
      residualDriftMajorant S (residualAnchorMajorant T W₀) δ μ =
          residualDriftMajorant S β δ μ := by
            exact residualDriftMajorant_congr_of_le
              (residualAnchorMajorant T W₀) β δ δ μ
              (fun ν hν => hlocal ν hν) (fun _ _ => rfl)
      _ ≤ ∑ ν ∈ Finset.Iio μ, β (μ - ν) * δ ν := hconvβ δ hδ
  have hconvδc : residualDriftMajorant S (fun ν => (4 / T.stateRadius) *
      residualAnchorMajorant T W₀ ν) δc μ ≤
      ∑ ν ∈ Finset.Iio μ, βc (μ - ν) * δc ν := by
    calc
      residualDriftMajorant S (fun ν => (4 / T.stateRadius) *
          residualAnchorMajorant T W₀ ν) δc μ =
          residualDriftMajorant S βc δc μ := by
            exact residualDriftMajorant_congr_of_le
              (fun ν => (4 / T.stateRadius) * residualAnchorMajorant T W₀ ν)
              βc δc δc μ (fun ν hν => hlocalc ν hν) (fun _ _ => rfl)
      _ ≤ ∑ ν ∈ Finset.Iio μ, βc (μ - ν) * δc ν := hconvβc δc hδc
  have hdriftδ_nonneg : 0 ≤ residualDriftMajorant S (residualAnchorMajorant T W₀) δ μ :=
    residualDriftMajorant_nonneg (residualAnchorMajorant T W₀) δ
      (fun ν => residual_anchor_majorant_nonneg T W₀ hW₀ ν) hδ μ
  have hdriftδc_nonneg : 0 ≤ residualDriftMajorant S (residualAnchorMajorant T W₀) δc μ :=
    residualDriftMajorant_nonneg (residualAnchorMajorant T W₀) δc
      (fun ν => residual_anchor_majorant_nonneg T W₀ hW₀ ν) hδc μ
  have hcauchy : residualReservoirCauchy T (residualSideDegree (residualRequestSide r) μ) ≤ Cc := by
    exact residual_reservoir_cauchy_le_on_request_block T r μ hμ
  have hcauchy_nonneg : 0 ≤ residualReservoirCauchy T
      (residualSideDegree (residualRequestSide r) μ) :=
    by
      unfold residualReservoirCauchy
      exact div_nonneg (pow_nonneg (by norm_num) _) T.stateRadius_positive.le
  have hconvδ_nonneg : 0 ≤ ∑ ν ∈ Finset.Iio μ, β (μ - ν) * δ ν :=
    Finset.sum_nonneg fun ν hν => mul_nonneg (hβ _) (hδ _)
  have hconvδc_nonneg : 0 ≤ ∑ ν ∈ Finset.Iio μ, βc (μ - ν) * δc ν :=
    Finset.sum_nonneg fun ν hν => mul_nonneg (hβc _) (hδc _)
  have hprodδ :
      residualReservoirCauchy T (residualSideDegree (residualRequestSide r) μ) *
          residualDriftMajorant S δ (residualAnchorMajorant T W₀) μ ≤
        Cc * ∑ ν ∈ Finset.Iio μ, β (μ - ν) * δ ν := by
    rw [residualDriftMajorant_comm δ (residualAnchorMajorant T W₀) μ]
    exact mul_le_mul hcauchy hconvδ hdriftδ_nonneg hCc
  have hsum :
      (∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν) +
        Cc * (∑ ν ∈ Finset.Iio μ, β (μ - ν) * δ ν) +
        ∑ ν ∈ Finset.Iio μ, βc (μ - ν) * δc ν ≤
      ∑ ν ∈ Finset.Iio μ, k (μ - ν) * (δ ν + δc ν) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ν hν
    dsimp [k]
    have h₁ : 0 ≤ a (μ - ν) * δc ν := mul_nonneg (ha _) (hδc _)
    have h₂ : 0 ≤ β (μ - ν) * δ ν := mul_nonneg (hβ _) (hδ _)
    have h₃ : 0 ≤ Cc * (β (μ - ν) * δc ν) :=
      mul_nonneg hCc (mul_nonneg (hβ _) (hδc _))
    have h₄ : 0 ≤ βc (μ - ν) * δ ν := mul_nonneg (hβc _) (hδ _)
    have h₅ : 0 ≤ (Cc + 1) * (β (μ - ν) * δc ν) :=
      mul_nonneg (by linarith) (mul_nonneg (hβ _) (hδc _))
    nlinarith [h₁, h₂, h₃, h₄, h₅]
  calc
    residualCompositionLinear S F (residualAnchorMajorant T W₀) δ μ +
        residualReservoirCauchy T (residualSideDegree (residualRequestSide r) μ) *
          residualDriftMajorant S δ (residualAnchorMajorant T W₀) μ +
        residualDriftMajorant S (fun ν => (4 / T.stateRadius) *
          residualAnchorMajorant T W₀ ν) δc μ ≤
      (∑ ν ∈ Finset.Iio μ, a (μ - ν) * δ ν) +
        Cc * (∑ ν ∈ Finset.Iio μ, β (μ - ν) * δ ν) +
        ∑ ν ∈ Finset.Iio μ, βc (μ - ν) * δc ν := by
      exact add_le_add (add_le_add hcomp' hprodδ) hconvδc
    _ ≤ ∑ ν ∈ Finset.Iio μ, k (μ - ν) * (δ ν + δc ν) := hsum

private theorem residual_request_block_downward {S : AdditiveBSpec}
    (r : AdditiveBTailRequest S) :
    ∀ μ ν : AdditiveFastIndex S, ν ≤ μ → μ ∈ residualRequestBlock r →
      ν ∈ residualRequestBlock r := by
  intro μ ν hνμ hμ
  cases r with
  | left m =>
      change residualLeftPart μ ≤ m at hμ
      change residualLeftPart ν ≤ m
      intro i
      change ν (Fin.castAdd S.right.count i) ≤ m i
      exact ((Pi.le_def.mp hνμ) (Fin.castAdd S.right.count i)).trans (hμ i)
  | right n =>
      change residualRightPart μ ≤ n at hμ
      change residualRightPart ν ≤ n
      intro i
      change ν (Fin.natAdd S.left.count i) ≤ n i
      exact ((Pi.le_def.mp hνμ) (Fin.natAdd S.left.count i)).trans (hμ i)

private theorem residual_anchor_difference_bound_geometric_on_block {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (W₀ J₀ : ℝ)
    (hW₀ : 1 ≤ W₀) (hJ₀ : 0 ≤ J₀) (r : AdditiveBTailRequest S) :
    ∃ C Λ : ℝ, 0 < C ∧ 0 < Λ ∧
      ∀ μ ∈ residualRequestBlock r,
        (residualAnchorDifferenceBound T W₀ J₀ (residualRequestSide r) μ).1 +
          (residualAnchorDifferenceBound T W₀ J₀ (residualRequestSide r) μ).2 ≤
            C * Λ ^ additiveFastDegree μ := by
  classical
  let F : (Fin (S.left.count + S.right.count + 1) → ℕ) → ℝ :=
    fun α => residualBarrierFieldMajorant T.geometry S W₀ α
  let J : AdditiveFastIndex S → ℝ := fun _ => J₀
  let cauchy : AdditiveFastIndex S → ℝ := fun μ =>
    residualReservoirCauchy T (residualSideDegree (residualRequestSide r) μ)
  let B₀ : AdditiveFastIndex S → ℝ := residualAnchorInitialMajorant T W₀
  let β : AdditiveFastIndex S → ℝ := residualAnchorMajorant T W₀
  let βc : AdditiveFastIndex S → ℝ := residualAnchorMajorant T W₀
  let D : ℝ := 4 / T.stateRadius
  let β' : AdditiveFastIndex S → ℝ := fun ν => D * residualAnchorMajorant T W₀ ν
  let b : AdditiveFastIndex S → ℝ × ℝ :=
    residualDifferenceBound S F J cauchy B₀ β βc β'
  let B : Set (AdditiveFastIndex S) := residualRequestBlock r
  let δ : AdditiveFastIndex S → ℝ := fun μ =>
    if μ ∈ B then (b μ).1 + (b μ).2 else 0
  let φ : AdditiveFastIndex S → ℝ := fun μ => if μ ∈ B then B₀ μ else 0
  have hclosed : ∀ μ ν : AdditiveFastIndex S, ν ≤ μ → μ ∈ B → ν ∈ B := by
    simpa [B] using residual_request_block_downward r
  obtain ⟨k, hk, hk0, ⟨ρ, hρ, hksum⟩, hkernel⟩ :=
    residual_anchor_total_kernel T W₀ hW₀ r hclosed
  obtain ⟨C₁, Λ₁, hC₁, hΛ₁, hinitial⟩ :=
    residual_anchor_initial_majorant_geometric_on_block T W₀ hW₀ r
  have hB₀ : ∀ μ, 0 ≤ B₀ μ := by
    intro μ
    dsimp [B₀, residualAnchorInitialMajorant]
    exact mul_nonneg (T.majorant_nonnegative _ _)
      (Finset.prod_nonneg fun j _ =>
        pow_nonneg (residual_barrier_loss_nonneg T W₀ hW₀ j) _)
  have hβ : ∀ μ, 0 ≤ β μ := by
    intro μ
    exact residual_anchor_majorant_nonneg T W₀ hW₀ μ
  have hβc : ∀ μ, 0 ≤ βc μ := hβ
  have hβ' : ∀ μ, 0 ≤ β' μ := by
    intro μ
    dsimp [β', D]
    exact mul_nonneg (div_nonneg (by norm_num) T.stateRadius_positive.le) (hβ μ)
  have hF : ∀ α, 0 ≤ F α := by
    intro α
    exact residual_barrier_field_majorant_nonneg T W₀ hW₀ α
  have hJ : ∀ μ, 0 ≤ J μ := fun _ => hJ₀
  have hcauchy : ∀ μ, 0 ≤ cauchy μ := by
    intro μ
    dsimp [cauchy]
    unfold residualReservoirCauchy
    exact div_nonneg (pow_nonneg (by norm_num) _) T.stateRadius_positive.le
  have hδBound := residualDifferenceBound_nonneg F J cauchy B₀ β βc β'
    hF hJ hcauchy hB₀ hβ hβc hβ' 
  have hδ : ∀ μ, 0 ≤ δ μ := by
    intro μ
    dsimp [δ]
    split_ifs with hμ
    · exact add_nonneg (hδBound μ).1 (hδBound μ).2
    · exact le_rfl
  have hφgeom : ∀ μ, φ μ ≤ C₁ * Λ₁ ^ additiveFastDegree μ := by
    intro μ
    dsimp [φ]
    split_ifs with hμ
    · exact hinitial μ hμ
    · exact mul_nonneg hC₁ (pow_nonneg hΛ₁.le _)
  have hJ' : 0 ≤ J₀ + 1 := by linarith
  have hrec : ∀ μ, δ μ ≤ (J₀ + 1) *
      (φ μ + ∑ ν ∈ Finset.Iio μ, k (μ - ν) * δ ν) := by
    intro μ
    by_cases hμ : μ ∈ B
    · have hclosed' : ∀ ν, ν ∈ Finset.Iio μ → ν ∈ B := by
        intro ν hν
        exact hclosed μ ν (Finset.mem_Iio.mp hν).le hμ
      let d : AdditiveFastIndex S → ℝ := fun ν =>
        if h : ν < μ then (b ν).1 else 0
      let dc : AdditiveFastIndex S → ℝ := fun ν =>
        if h : ν < μ then (b ν).2 else 0
      have hd : ∀ ν, 0 ≤ d ν := by
        intro ν
        dsimp [d]
        split_ifs with hν
        · exact (hδBound ν).1
        · exact le_rfl
      have hdc : ∀ ν, 0 ≤ dc ν := by
        intro ν
        dsimp [dc]
        split_ifs with hν
        · exact (hδBound ν).2
        · exact le_rfl
      have hkernel' := hkernel μ hμ d dc hd hdc
      let K : ℝ := ∑ ν ∈ Finset.Iio μ, k (μ - ν) * δ ν
      have hK : 0 ≤ K := by
        dsimp [K]
        apply Finset.sum_nonneg
        intro ν hν
        exact mul_nonneg (hk _) (hδ _)
      have hsumEq :
          (∑ ν ∈ Finset.Iio μ, k (μ - ν) * (d ν + dc ν)) = K := by
        dsimp [K]
        apply Finset.sum_congr rfl
        intro ν hν
        have hνlt : ν < μ := Finset.mem_Iio.mp hν
        have hνB := hclosed' ν hν
        have hdν : d ν = (b ν).1 := by simp [d, hνlt]
        have hdcν : dc ν = (b ν).2 := by simp [dc, hνlt]
        have hδν : δ ν = (b ν).1 + (b ν).2 := by simp [δ, hνB]
        rw [hdν, hdcν, hδν]
      have hkernel'' :
          residualCompositionLinear S F β d μ +
            cauchy μ * residualDriftMajorant S d β μ +
            residualDriftMajorant S β' dc μ ≤
              ∑ ν ∈ Finset.Iio μ, k (μ - ν) * (d ν + dc ν) := by
        change residualCompositionLinear S F β d μ +
          cauchy μ * residualDriftMajorant S d β μ +
          residualDriftMajorant S β' dc μ ≤ _
        exact hkernel'
      have htotal :
          residualCompositionLinear S F β d μ +
            cauchy μ * residualDriftMajorant S d β μ +
            residualDriftMajorant S β' dc μ ≤ K := by
        rw [hsumEq] at hkernel''
        exact hkernel''
      have hcompNonneg : 0 ≤ residualCompositionLinear S F β d μ :=
        residualCompositionLinear_nonneg F β d hF hβ hd μ
      have hdrift₁Nonneg : 0 ≤ residualDriftMajorant S d β μ :=
        residualDriftMajorant_nonneg d β hd hβ μ
      have hdrift₂Nonneg : 0 ≤ residualDriftMajorant S β' dc μ :=
        residualDriftMajorant_nonneg β' dc hβ' hdc μ
      have htermsNonneg :
          0 ≤ cauchy μ * residualDriftMajorant S d β μ +
            residualDriftMajorant S β' dc μ :=
        add_nonneg (mul_nonneg (hcauchy μ) hdrift₁Nonneg) hdrift₂Nonneg
      have hcomp_le : residualCompositionLinear S F β d μ ≤ K := by
        have := add_le_add_right htotal 0
        nlinarith [htermsNonneg]
      have htotalNonneg :
          0 ≤ residualCompositionLinear S F β d μ +
            (cauchy μ * residualDriftMajorant S d β μ +
              residualDriftMajorant S β' dc μ) := by
        exact add_nonneg hcompNonneg htermsNonneg
      have hbunfold : b μ =
          (if additiveImbalance S μ ≠ 0 then
              J μ * (B₀ μ + residualCompositionLinear S F β d μ +
                (cauchy μ * residualDriftMajorant S d β μ +
                  residualDriftMajorant S β' dc μ)) else 0,
           if additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ then
              residualCompositionLinear S F β d μ else 0) := by
        change residualDifferenceBound S F J cauchy B₀ β βc β' μ = _
        rw [residualDifferenceBound_eq]
      have hfirst : (b μ).1 ≤ J₀ * (B₀ μ + K) := by
        rw [hbunfold]
        by_cases hi : additiveImbalance S μ ≠ 0
        · have hforce : B₀ μ + residualCompositionLinear S F β d μ +
              (cauchy μ * residualDriftMajorant S d β μ +
                residualDriftMajorant S β' dc μ) ≤ B₀ μ + K := by
            linarith [htotal]
          simpa [hi, J] using mul_le_mul_of_nonneg_left hforce hJ₀
        · simp [hi]
          exact mul_nonneg hJ₀ (add_nonneg (hB₀ μ) hK)
      have hsecond : (b μ).2 ≤ K := by
        rw [hbunfold]
        by_cases hbal : additiveImbalance S μ = 0 ∧ 0 < additiveLeftCharge S μ
        · simpa [hbal] using hcomp_le
        · simpa [hbal] using hK
      have hcomponent : (b μ).1 + (b μ).2 ≤ (J₀ + 1) * (B₀ μ + K) := by
        have hsum := add_le_add hfirst hsecond
        nlinarith [hB₀ μ]
      simpa [δ, φ, hμ, K, B₀] using hcomponent
    · have hRHS : 0 ≤ (J₀ + 1) *
          (φ μ + ∑ ν ∈ Finset.Iio μ, k (μ - ν) * δ ν) := by
        apply mul_nonneg hJ'
        apply add_nonneg
        · simp [φ, hμ]
        · apply Finset.sum_nonneg
          intro ν hν
          exact mul_nonneg (hk _) (hδ _)
      simpa [δ, hμ] using hRHS
  obtain ⟨C₁', Λ₁', hC₁', hΛ₁', hgeom⟩ :=
    linear_recursion_geometric k hk hk0 hρ hksum (J₀ + 1) C₁ Λ₁ hJ'
      hΛ₁ δ φ hφgeom hδ hrec
  refine ⟨C₁', Λ₁', hC₁', hΛ₁', ?_⟩
  intro μ hμ
  have hbound : (b μ).1 + (b μ).2 ≤ C₁' * Λ₁' ^ (∑ i, μ i) := by
    simpa only [δ, B, if_pos hμ] using hgeom μ
  change (b μ).1 + (b μ).2 ≤ C₁' * Λ₁' ^ (∑ i, μ i)
  exact hbound

private lemma residual_low_norm_lower_bound_local {G : AdditiveLateralGeometry}
    {upper : Bool} {q R : ℝ} (hq : G.threshold < q) {w : ℂ}
    (hw : w ∈ residualLowRegion G upper q R) : G.obstacle * q / 2 ≤ ‖w‖ := by
  have hqpos : 0 < q := by linarith [G.threshold_large.trans hq]
  have hobq : 0 < G.obstacle * q := mul_pos G.obstacle_positive hqpos
  have hpoly := hw.1
  change -G.factor * R < w.re ∧ w.re < G.factor * R ∧
    |w.im| < G.slope * (G.factor * R - |w.re|) ∧
    G.obstacle * q - G.tilt * |w.re| < (if upper then w.im else -w.im) at hpoly
  have hsign : (if upper then w.im else -w.im) ≤ |w.im| := by
    cases upper with
    | false => simpa using (neg_le_abs w.im)
    | true => exact le_abs_self _
  by_cases hre : G.obstacle * q / 2 ≤ |w.re|
  · exact hre.trans (Complex.abs_re_le_norm w)
  · have hre' : |w.re| < G.obstacle * q / 2 := lt_of_not_ge hre
    have htilt : G.tilt * |w.re| < G.obstacle * q / 16 := by
      calc
        G.tilt * |w.re| < G.tilt * (G.obstacle * q / 2) :=
          mul_lt_mul_of_pos_left hre' G.tilt_positive
        _ < G.obstacle * q / 16 := by
          have h := mul_lt_mul_of_pos_right G.tilt_small (by positivity :
            0 < G.obstacle * q / 2)
          nlinarith
    have him : G.obstacle * q / 2 < |w.im| := by
      have hobs := hpoly.2.2.2
      have hvert := lt_of_lt_of_le hobs hsign
      nlinarith
    exact le_trans (le_of_lt him) (Complex.abs_im_le_norm w)

private lemma residual_barrier_scale_le_loss_local {S : AdditiveBSpec}
    (G : AdditiveLateralGeometry) (W₀ : ℝ) (hW₀ : 1 ≤ W₀)
    {upper : Bool} {q R : ℝ} (hq : G.threshold < q)
    {w : ℂ} (hw : w ∈ residualLowRegion G upper q R)
    (j : Fin (S.left.count + S.right.count)) :
    residualBarrierScale S W₀ w j ≤ residualBarrierLoss G S W₀ j := by
  have hqone : 1 < q := lt_trans G.threshold_large hq
  have hnorm : G.obstacle / 2 < ‖w‖ := by
    have hqobs : G.obstacle / 2 < G.obstacle * q / 2 := by
      nlinarith [mul_lt_mul_of_pos_left hqone G.obstacle_positive]
    exact hqobs.trans_le (residual_low_norm_lower_bound_local hq hw)
  have hnormpos : 0 < ‖w‖ := by nlinarith [G.obstacle_positive]
  have hbase : 0 < max 1 (W₀ / ‖w‖) := by positivity
  have hbaseOne : 1 ≤ max 1 (W₀ / ‖w‖) := le_max_left _ _
  have hobs_lt_one : G.obstacle < 1 := by nlinarith [G.obstacle_small, G.tilt_small]
  have hlossBase : 1 ≤ 2 * W₀ / G.obstacle := by
    rw [le_div_iff₀ G.obstacle_positive]
    nlinarith [hW₀]
  have hratio : W₀ / ‖w‖ ≤ 2 * W₀ / G.obstacle := by
    apply (div_le_div_iff₀ hnormpos G.obstacle_positive).2
    have hm := mul_lt_mul_of_pos_left hnorm (by positivity : 0 < 2 * W₀)
    nlinarith
  have hbaseUpper : max 1 (W₀ / ‖w‖) ≤ 2 * W₀ / G.obstacle :=
    max_le hlossBase hratio
  have hp : residualPowerVector S j ≤ |residualPowerVector S j| := le_abs_self _
  have hpow1 := Real.rpow_le_rpow_of_exponent_le hbaseOne hp
  have hpow2 : Real.rpow (max 1 (W₀ / ‖w‖)) |residualPowerVector S j| ≤
      Real.rpow (2 * W₀ / G.obstacle) |residualPowerVector S j| :=
    Real.rpow_le_rpow hbase.le hbaseUpper (abs_nonneg _)
  calc
    residualBarrierScale S W₀ w j =
        Real.rpow (max 1 (W₀ / ‖w‖)) (residualPowerVector S j) := rfl
    _ ≤ Real.rpow (max 1 (W₀ / ‖w‖)) |residualPowerVector S j| := hpow1
    _ ≤ residualBarrierLoss G S W₀ j := by
      simpa [residualBarrierLoss] using hpow2

private lemma residual_polygon_anchor_subset_local (G : AdditiveLateralGeometry)
    {upper : Bool} {q R R' : ℝ} (hRR : R ≤ R') :
    additivePolygon G.factor G.slope G.obstacle G.tilt q R upper ⊆
      additivePolygon G.factor G.slope G.obstacle G.tilt q R' upper := by
  intro w hw
  rcases hw with ⟨hleft, hright, hslope, hobstacle⟩
  refine ⟨?_, ?_, ?_, hobstacle⟩
  · have hfac : 0 < G.factor := by linarith [G.factor_large]
    nlinarith [mul_le_mul_of_nonneg_left hRR hfac.le]
  · have hfac : 0 < G.factor := by linarith [G.factor_large]
    nlinarith [mul_le_mul_of_nonneg_left hRR hfac.le]
  · have hfac : 0 < G.factor := by linarith [G.factor_large]
    have hslope0 : 0 ≤ G.slope := by linarith [G.slope_large]
    have hwidth : G.factor * R - |w.re| ≤ G.factor * R' - |w.re| := by
      nlinarith [mul_le_mul_of_nonneg_left hRR hfac.le]
    have hscaled := mul_le_mul_of_nonneg_left hwidth hslope0
    linarith

private lemma residual_profile_box_anchor_subset_local (S : SlowProfileList) {p : ℕ}
    (center : ComplexSpace p) {ρ η R R' : ℝ} (hR : 0 < R) (hRR : R ≤ R') :
    radialProfileBox S center ρ η R' ⊆ radialProfileBox S center ρ η R := by
  intro a ha
  simp only [radialProfileBox, Set.mem_setOf_eq] at ha ⊢
  rcases ha with ⟨haProf, haPar⟩
  refine ⟨?_, haPar⟩
  apply lt_of_le_of_lt ?_ haProf
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  have hfac :
      ‖(if 0 < additiveSlowWeight S i then
        (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ ≤
      ‖(if 0 < additiveSlowWeight S i then
        (Real.rpow R' (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ := by
    by_cases hi : 0 < additiveSlowWeight S i
    · have hp : Real.rpow R (additiveSlowWeight S i : ℝ) ≤
          Real.rpow R' (additiveSlowWeight S i : ℝ) :=
        Real.rpow_le_rpow hR.le hRR (by exact_mod_cast hi.le)
      simpa [hi, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hR.le _),
        abs_of_nonneg (Real.rpow_nonneg (le_trans hR.le hRR) _)] using hp
    · simp [hi]
  calc
    ‖a (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ =
        ‖a (Fin.castAdd p i)‖ *
          ‖(if 0 < additiveSlowWeight S i then
            (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ := norm_mul _ _
    _ ≤ ‖a (Fin.castAdd p i)‖ *
          ‖(if 0 < additiveSlowWeight S i then
            (Real.rpow R' (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ :=
        mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
    _ = ‖a (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R' (additiveSlowWeight S i : ℝ) : ℂ) else 1)‖ := (norm_mul _ _).symm
    _ ≤ ‖fun j : Fin (S.count + 1) => a (Fin.castAdd p j) *
        (if 0 < additiveSlowWeight S j then
          (Real.rpow R' (additiveSlowWeight S j : ℝ) : ℂ) else 1)‖ :=
      norm_le_pi_norm (fun j : Fin (S.count + 1) => a (Fin.castAdd p j) *
        (if 0 < additiveSlowWeight S j then
          (Real.rpow R' (additiveSlowWeight S j : ℝ) : ℂ) else 1)) i

theorem residual_anchor_comparison {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (kind : Bool) (r : AdditiveBTailRequest S) :
    ∃ (c : ℝ) (M : (Fin r.dimension → ℕ) → ℝ), 0 < c ∧ (∀ ν, 0 ≤ M ν) ∧
      Summable (fun ν => M ν * (T.fastRadius / 2) ^ additiveFastDegree ν) ∧
      ∀ (upper : Bool) (q R R' : ℝ), T.geometry.threshold < q → 4 * q < R → R ≤ R' →
      ∀ z ∈ T.geometry.innerRoom upper q R, ∀ w ∈ residualLowRegion T.geometry upper q R,
      ∀ a ∈ radialProfileBox S.slow (complexify S.parameterCenter) T.profileRadius
        T.parameterRadius R',
      ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius / 4 → ∀ ν,
        ‖residualCoefficientOf T kind upper q R (r.index ν) ((z, w, a), u) -
            residualCoefficientOf T kind upper q R' (r.index ν) ((z, w, a), u)‖ ≤
          M ν * Real.exp (-(c * residualVertexDepth T.geometry R w)) := by
  classical
  obtain ⟨K, hK, hratio, hclosed, hcontains⟩ := residual_block_power_ratio r
  obtain ⟨W₀, J₀, hW₀, hJ₀, hanchor⟩ := residual_anchor_difference T K hK
  obtain ⟨C₀, Λ₀, hC₀, hΛ₀, hbound⟩ :=
    residual_anchor_difference_bound_geometric_on_block T W₀ J₀ hW₀ hJ₀.le r
  let L : ℝ := 1 + ∑ j, residualBarrierLoss T.geometry S W₀ j
  have hsumLoss : 0 ≤ ∑ j, residualBarrierLoss T.geometry S W₀ j :=
    Finset.sum_nonneg fun j _ => residual_barrier_loss_nonneg T W₀ hW₀ j
  have hL : 0 < L := by dsimp [L]; linarith
  let Λ : ℝ := Λ₀ * L
  have hΛ : 0 < Λ := mul_pos hΛ₀ hL
  let Ctail : ℝ := C₀ * Λ ^ residualRequestFixedDegree r
  have hCtail : 0 < Ctail := mul_pos hC₀ (pow_pos hΛ _)
  let A : (Fin r.dimension → ℕ) → ℝ := fun ν =>
    2 * T.majorant (residualLeftPart (r.index ν)) (residualRightPart (r.index ν))
  have hA : ∀ ν, 0 ≤ A ν := by
    intro ν
    dsimp [A]
    exact mul_nonneg (by norm_num) (T.majorant_nonnegative _ _)
  have hRequestDegree (ν : Fin r.dimension → ℕ) :
      additiveFastDegree (r.index ν) = residualRequestFixedDegree r + additiveFastDegree ν := by
    cases r with
    | left m =>
        change additiveFastDegree (Fin.append m ν) = additiveFastDegree m + additiveFastDegree ν
        exact residual_fast_degree_append m ν
    | right n =>
        change additiveFastDegree (Fin.append ν n) = additiveFastDegree n + additiveFastDegree ν
        calc
          additiveFastDegree (Fin.append ν n) = additiveFastDegree ν + additiveFastDegree n :=
            residual_fast_degree_append ν n
          _ = additiveFastDegree n + additiveFastDegree ν := Nat.add_comm _ _
  have hAsumFull : Summable (fun ν => A ν *
      T.fastRadius ^ additiveFastDegree (r.index ν)) := by
    have hbase := (residual_request_majorant_summable T r).mul_left (2 : ℝ)
    apply hbase.congr
    intro ν
    simp only [A]
    ring
  let R₀ : ℝ := T.fastRadius ^ residualRequestFixedDegree r
  have hR₀ : 0 < R₀ := pow_pos T.fastRadius_positive _
  have hAsum : Summable (fun ν => A ν * T.fastRadius ^ additiveFastDegree ν) := by
    have hscaled := hAsumFull.mul_left (R₀⁻¹)
    apply hscaled.congr
    intro ν
    calc
      R₀⁻¹ * (A ν * T.fastRadius ^ additiveFastDegree (r.index ν)) =
          R₀⁻¹ * (A ν * (T.fastRadius ^ residualRequestFixedDegree r *
            T.fastRadius ^ additiveFastDegree ν)) := by
              rw [hRequestDegree ν, pow_add]
      _ = (R₀⁻¹ * R₀) * (A ν * T.fastRadius ^ additiveFastDegree ν) := by
            simp only [R₀]
            ring
      _ = A ν * T.fastRadius ^ additiveFastDegree ν := by
            rw [inv_mul_cancel₀ hR₀.ne']
            ring
  obtain ⟨θ, hθ, hθle, hMsum, hinterp⟩ :=
    exists_interpolated_majorant A hA T.fastRadius_positive hAsum Ctail Λ (1 / 8 : ℝ)
      hCtail.le hΛ (by norm_num)
  let M : (Fin r.dimension → ℕ) → ℝ := fun ν =>
    Real.rpow (A ν) (1 - θ) *
      Real.rpow (Ctail * Λ ^ additiveFastDegree ν) θ
  have hMnonneg : ∀ ν, 0 ≤ M ν := by
    intro ν
    dsimp [M]
    exact mul_nonneg (Real.rpow_nonneg (hA ν) _) (Real.rpow_nonneg
      (mul_nonneg hCtail.le (pow_nonneg hΛ.le _)) _)
  let c : ℝ := θ / 8
  have hc : 0 < c := div_pos hθ (by norm_num)
  refine ⟨c, M, hc, hMnonneg, ?_, ?_⟩
  · simpa [M, additiveFastDegree] using hMsum
  · intro upper q R R' hq hR hRR z hz w hw a ha u hu ν
    let μ : AdditiveFastIndex S := r.index ν
    have hμblock : μ ∈ residualRequestBlock r := hcontains ν
    have hgeom := hbound μ hμblock
    have hdegree : additiveFastDegree μ = residualRequestFixedDegree r + ∑ i, ν i := by
      simpa [additiveFastDegree] using hRequestDegree ν
    have hindex : Fin.append (residualLeftPart μ) (residualRightPart μ) = μ := by
      ext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        rfl
      · rw [Fin.append_right]
        rfl
    have hRpos : 0 < R := by
      have hqpos : 0 < q := by linarith [T.geometry.threshold_large.trans hq]
      nlinarith
    have huState : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius := by
      have := T.stateRadius_positive
      nlinarith
    have hzR' : z ∈ T.geometry.innerRoom upper q R' := by
      rcases hz with ⟨hzpoly, hzlo, hzhi⟩
      exact ⟨residual_polygon_anchor_subset_local T.geometry hRR hzpoly, hzlo, hzhi⟩
    have hwR : w ∈ T.geometry.domain upper q R := Or.inl (Or.inl hw.1)
    have hwR' : w ∈ T.geometry.domain upper q R' :=
      Or.inl (Or.inl (residual_polygon_anchor_subset_local T.geometry hRR hw.1))
    have haR : a ∈ radialProfileBox S.slow (complexify S.parameterCenter)
        T.profileRadius T.parameterRadius R :=
      residual_profile_box_anchor_subset_local S.slow (complexify S.parameterCenter)
        hRpos hRR ha
    have hdomR : ((z, w, a), u) ∈ additiveBParameterDomain T.geometry S
        T.profileRadius T.parameterRadius T.stateRadius upper q R := ⟨hz, hwR, haR, huState⟩
    have hdomR' : ((z, w, a), u) ∈ additiveBParameterDomain T.geometry S
        T.profileRadius T.parameterRadius T.stateRadius upper q R' := ⟨hzR', hwR', ha, huState⟩
    have hmajR := T.majorizes upper q R (residualLeftPart μ) (residualRightPart μ)
      ((z, w, a), u) hq hR hdomR
    have hR' : 4 * q < R' := lt_of_lt_of_le hR hRR
    have hmajR' := T.majorizes upper q R' (residualLeftPart μ) (residualRightPart μ)
      ((z, w, a), u) hq hR' hdomR'
    have hcoeffR : ‖residualCoefficientOf T kind upper q R μ ((z, w, a), u)‖ ≤
        T.majorant (residualLeftPart μ) (residualRightPart μ) := by
      cases kind with
      | false =>
          have h : ‖T.driftCoefficient upper q R (Fin.append (residualLeftPart μ)
              (residualRightPart μ)) ((z, w, a), u)‖ ≤
              ‖T.transformCoefficient upper q R (Fin.append (residualLeftPart μ)
                (residualRightPart μ)) ((z, w, a), u)‖ +
              ‖T.driftCoefficient upper q R (Fin.append (residualLeftPart μ)
                (residualRightPart μ)) ((z, w, a), u)‖ :=
            le_add_of_nonneg_left (norm_nonneg
              (T.transformCoefficient upper q R (Fin.append (residualLeftPart μ)
                (residualRightPart μ)) ((z, w, a), u)))
          simpa [residualCoefficientOf, hindex] using h.trans hmajR
      | true =>
          have h : ‖T.transformCoefficient upper q R (Fin.append (residualLeftPart μ)
              (residualRightPart μ)) ((z, w, a), u)‖ ≤
              ‖T.transformCoefficient upper q R (Fin.append (residualLeftPart μ)
                (residualRightPart μ)) ((z, w, a), u)‖ +
              ‖T.driftCoefficient upper q R (Fin.append (residualLeftPart μ)
                (residualRightPart μ)) ((z, w, a), u)‖ :=
            le_add_of_nonneg_right (norm_nonneg
              (T.driftCoefficient upper q R (Fin.append (residualLeftPart μ)
                (residualRightPart μ)) ((z, w, a), u)))
          simpa [residualCoefficientOf, hindex] using h.trans hmajR
    have hcoeffR' : ‖residualCoefficientOf T kind upper q R' μ ((z, w, a), u)‖ ≤
        T.majorant (residualLeftPart μ) (residualRightPart μ) := by
      cases kind with
      | false =>
          have h : ‖T.driftCoefficient upper q R' (Fin.append (residualLeftPart μ)
              (residualRightPart μ)) ((z, w, a), u)‖ ≤
              ‖T.transformCoefficient upper q R' (Fin.append (residualLeftPart μ)
                (residualRightPart μ)) ((z, w, a), u)‖ +
              ‖T.driftCoefficient upper q R' (Fin.append (residualLeftPart μ)
                (residualRightPart μ)) ((z, w, a), u)‖ :=
            le_add_of_nonneg_left (norm_nonneg
              (T.transformCoefficient upper q R' (Fin.append (residualLeftPart μ)
                (residualRightPart μ)) ((z, w, a), u)))
          simpa [residualCoefficientOf, hindex] using h.trans hmajR'
      | true =>
          have h : ‖T.transformCoefficient upper q R' (Fin.append (residualLeftPart μ)
              (residualRightPart μ)) ((z, w, a), u)‖ ≤
              ‖T.transformCoefficient upper q R' (Fin.append (residualLeftPart μ)
                (residualRightPart μ)) ((z, w, a), u)‖ +
              ‖T.driftCoefficient upper q R' (Fin.append (residualLeftPart μ)
                (residualRightPart μ)) ((z, w, a), u)‖ :=
            le_add_of_nonneg_right (norm_nonneg
              (T.driftCoefficient upper q R' (Fin.append (residualLeftPart μ)
                (residualRightPart μ)) ((z, w, a), u)))
          simpa [residualCoefficientOf, hindex] using h.trans hmajR'
    let X : ℝ := ‖residualCoefficientOf T kind upper q R μ ((z, w, a), u) -
      residualCoefficientOf T kind upper q R' μ ((z, w, a), u)‖
    have hXnonneg : 0 ≤ X := norm_nonneg _
    have hXA : X ≤ A ν := by
      dsimp [X]
      calc
        _ ≤ ‖residualCoefficientOf T kind upper q R μ ((z, w, a), u)‖ +
            ‖residualCoefficientOf T kind upper q R' μ ((z, w, a), u)‖ := norm_sub_le _ _
        _ ≤ T.majorant (residualLeftPart μ) (residualRightPart μ) +
            T.majorant (residualLeftPart μ) (residualRightPart μ) := add_le_add hcoeffR hcoeffR'
        _ = A ν := by simp [A, μ]; ring
    have hreservoir : T.stateRadius / 4 ≤
        residualReservoir T (residualSideDegree (residualRequestSide r) μ) := by
      unfold residualReservoir
      have hp : 0 ≤ (1 / 2 : ℝ) ^ residualSideDegree (residualRequestSide r) μ :=
        pow_nonneg (by norm_num) _
      have hfactor : 1 ≤ 1 + (1 / 2 : ℝ) ^ residualSideDegree (residualRequestSide r) μ := by
        linarith
      calc
        T.stateRadius / 4 = T.stateRadius / 4 * 1 := by ring
        _ ≤ T.stateRadius / 4 * (1 + (1 / 2 : ℝ) ^
            residualSideDegree (residualRequestSide r) μ) :=
          mul_le_mul_of_nonneg_left hfactor
            (div_nonneg T.stateRadius_positive.le (by norm_num))
    have huReservoir : ‖u - (S.stateCenter : ℂ)‖ <
        residualReservoir T (residualSideDegree (residualRequestSide r) μ) :=
      lt_of_lt_of_le hu hreservoir
    have hanchorPoint := hanchor (residualRequestSide r) (residualRequestBlock r)
      hclosed hratio upper q R R' hq hR hRR z hz a ha μ hμblock w hw u huReservoir kind
    let b := residualAnchorDifferenceBound T W₀ J₀ (residualRequestSide r)
    let P : ℝ := ∏ j, residualBarrierScale S W₀ w j ^ μ j
    let E : ℝ := Real.exp (-(residualVertexDepth T.geometry R w / 8))
    have hdepth : 0 ≤ residualVertexDepth T.geometry R w := by
      have hpoly := hw.1
      change -T.geometry.factor * R < w.re ∧ w.re < T.geometry.factor * R ∧
        |w.im| < T.geometry.slope * (T.geometry.factor * R - |w.re|) ∧
        T.geometry.obstacle * q - T.geometry.tilt * |w.re| <
          (if upper then w.im else -w.im) at hpoly
      have hreal : |w.re| < T.geometry.factor * R :=
        abs_lt.mpr ⟨by nlinarith [hpoly.1], hpoly.2.1⟩
      dsimp [residualVertexDepth]
      linarith
    have hE : 0 < E := Real.exp_pos _
    have hFnonneg : ∀ α, 0 ≤ residualBarrierFieldMajorant T.geometry S W₀ α :=
      fun α => residual_barrier_field_majorant_nonneg T W₀ hW₀ α
    have hJnonneg : ∀ _ : AdditiveFastIndex S, 0 ≤ J₀ := fun _ => hJ₀.le
    have hcauchynonneg : ∀ μ : AdditiveFastIndex S, 0 ≤ residualReservoirCauchy T
        (residualSideDegree (residualRequestSide r) μ) := by
      intro μ
      unfold residualReservoirCauchy
      exact div_nonneg (pow_nonneg (by norm_num) _) T.stateRadius_positive.le
    have hB₀nonneg : ∀ μ : AdditiveFastIndex S, 0 ≤ residualAnchorInitialMajorant T W₀ μ := by
      intro μ
      unfold residualAnchorInitialMajorant
      exact mul_nonneg (T.majorant_nonnegative _ _)
        (Finset.prod_nonneg fun j _ => pow_nonneg (residual_barrier_loss_nonneg T W₀ hW₀ j) _)
    have hβnonneg : ∀ μ : AdditiveFastIndex S, 0 ≤ residualAnchorMajorant T W₀ μ :=
      residual_anchor_majorant_nonneg T W₀ hW₀
    have hβ'nonneg : ∀ μ : AdditiveFastIndex S,
        0 ≤ 4 / T.stateRadius * residualAnchorMajorant T W₀ μ := by
      intro μ
      exact mul_nonneg (div_nonneg (by norm_num) T.stateRadius_positive.le) (hβnonneg μ)
    have hbNonneg₀ := residualDifferenceBound_nonneg
      (residualBarrierFieldMajorant T.geometry S W₀) (fun _ => J₀)
      (fun μ => residualReservoirCauchy T (residualSideDegree (residualRequestSide r) μ))
      (residualAnchorInitialMajorant T W₀) (residualAnchorMajorant T W₀)
      (residualAnchorMajorant T W₀) (fun μ => 4 / T.stateRadius * residualAnchorMajorant T W₀ μ)
      hFnonneg hJnonneg hcauchynonneg hB₀nonneg hβnonneg hβnonneg hβ'nonneg μ
    have hbNonneg : 0 ≤ (b μ).1 ∧ 0 ≤ (b μ).2 := by
      change 0 ≤ (residualDifferenceBound S
        (residualBarrierFieldMajorant T.geometry S W₀) (fun _ => J₀)
        (fun μ => residualReservoirCauchy T (residualSideDegree (residualRequestSide r) μ))
        (residualAnchorInitialMajorant T W₀) (residualAnchorMajorant T W₀)
        (residualAnchorMajorant T W₀)
        (fun μ => 4 / T.stateRadius * residualAnchorMajorant T W₀ μ) μ).1 ∧
        0 ≤ (residualDifferenceBound S
        (residualBarrierFieldMajorant T.geometry S W₀) (fun _ => J₀)
        (fun μ => residualReservoirCauchy T (residualSideDegree (residualRequestSide r) μ))
        (residualAnchorInitialMajorant T W₀) (residualAnchorMajorant T W₀)
        (residualAnchorMajorant T W₀)
        (fun μ => 4 / T.stateRadius * residualAnchorMajorant T W₀ μ) μ).2
      exact hbNonneg₀
    have hcomponent : (if kind then (b μ).1 else (b μ).2) ≤ (b μ).1 + (b μ).2 := by
      cases kind with
      | false =>
          change (b μ).2 ≤ (b μ).1 + (b μ).2
          linarith [hbNonneg.1]
      | true =>
          change (b μ).1 ≤ (b μ).1 + (b μ).2
          linarith [hbNonneg.2]
    have hscale : ∀ j, residualBarrierScale S W₀ w j ≤ residualBarrierLoss T.geometry S W₀ j :=
      fun j => residual_barrier_scale_le_loss_local T.geometry W₀ hW₀ hq hw j
    have hscaleNonneg : ∀ j, 0 ≤ residualBarrierScale S W₀ w j := by
      intro j
      dsimp [residualBarrierScale]
      exact Real.rpow_nonneg (by positivity) _
    have hprod : P ≤ ∏ j, residualBarrierLoss T.geometry S W₀ j ^ μ j := by
      dsimp [P]
      apply Finset.prod_le_prod₀
      · intro j hj
        exact pow_nonneg (hscaleNonneg j) _
      · intro j hj
        exact pow_le_pow_left₀ (hscaleNonneg j) (hscale j) _
    have hprod' : P ≤ L ^ additiveFastDegree μ := by
      dsimp [L]
      exact hprod.trans (residual_barrier_monomial_le T W₀ hW₀ μ)
    have hcompNonneg : 0 ≤ (if kind then (b μ).1 else (b μ).2) := by
      cases kind <;> simp [hbNonneg]
    have hcompBound : (if kind then (b μ).1 else (b μ).2) * P ≤
        (C₀ * Λ₀ ^ additiveFastDegree μ) * L ^ additiveFastDegree μ := by
      calc
        _ ≤ (if kind then (b μ).1 else (b μ).2) * L ^ additiveFastDegree μ :=
          mul_le_mul_of_nonneg_left hprod' hcompNonneg
        _ ≤ (C₀ * Λ₀ ^ additiveFastDegree μ) * L ^ additiveFastDegree μ :=
          mul_le_mul_of_nonneg_right (hcomponent.trans hgeom) (pow_nonneg hL.le _)
    have hcompBound' : (if kind then (b μ).1 else (b μ).2) * P ≤
        C₀ * Λ ^ additiveFastDegree μ := by
      calc
        _ ≤ (C₀ * Λ₀ ^ additiveFastDegree μ) * L ^ additiveFastDegree μ := hcompBound
        _ = C₀ * Λ ^ additiveFastDegree μ := by
          simp only [Λ]
          rw [mul_pow]
          ring
    have hXgeoFull : X ≤ C₀ * Λ ^ additiveFastDegree μ * E := by
      have hpoint : X ≤ (if kind then (b μ).1 else (b μ).2) * P * E := by
        dsimp [X]
        simpa [b, P, E] using hanchorPoint
      calc
        _ ≤ ((if kind then (b μ).1 else (b μ).2) * P) * E := by simpa [mul_assoc] using hpoint
        _ ≤ (C₀ * Λ ^ additiveFastDegree μ) * E :=
          mul_le_mul_of_nonneg_right hcompBound' hE.le
    have hExp : -(residualVertexDepth T.geometry R w / 8) =
        -((1 / 8 : ℝ) * residualVertexDepth T.geometry R w) := by ring
    have hXgeo : X ≤ Ctail * Λ ^ (∑ i, ν i) *
        Real.exp (-((1 / 8 : ℝ) * residualVertexDepth T.geometry R w)) := by
      simp only [E] at hXgeoFull
      rw [hdegree, pow_add, hExp] at hXgeoFull
      calc
        X ≤ C₀ * (Λ ^ residualRequestFixedDegree r * Λ ^ (∑ i, ν i)) *
            Real.exp (-((1 / 8 : ℝ) * residualVertexDepth T.geometry R w)) := by
              simpa [E, mul_assoc] using hXgeoFull
        _ = _ := by simp only [Ctail]; ring
    have htail := hinterp ν (residualVertexDepth T.geometry R w) X
      hdepth hXnonneg hXA hXgeo
    have hcExponent : θ * (1 / 8 : ℝ) * residualVertexDepth T.geometry R w =
        c * residualVertexDepth T.geometry R w := by dsimp [c]; ring
    rw [hcExponent] at htail
    simpa [X, M, Ctail, Λ, additiveFastDegree] using htail

end Hilbert16.AdditiveB
