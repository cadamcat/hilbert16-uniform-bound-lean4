import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
/-!
# The leading-band source cost and the bin modulus

On the leading band the source cost of neighbouring cutoffs is `|Z_i| cos (arg Z_n)`, `i` and `n` the leading nodes of
the dominant and of the other clock. The row tie of the ratio node `k` gives `Z_i = Z_n Z_k e^{B_i - B_n - B_k}`, so the
cost is the bin modulus `|Z_k|` times a bounded background factor times `Re Z_n`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-! ## The fixed point of the triangular scale system

The scales solve the triangular system `Z_i = exp (∑_j c_{ij} Z_j + B_i)` at dependent nodes and
`Z_i = X_i` at free nodes; `m` steps of the step map reach the fixed point because a dependent node
uses only strictly later nodes. -/

/-- Free nodes of the triangular scale system take the given free coordinates. -/
private theorem flagScaleStep_free (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (L : Fin m → ℂ) (l : Fin k) :
    flagScaleStep F B X L (F.freeNode l) = X l := by
  have hmem : F.freeNode l ∈ Set.range F.freeNode := ⟨l, rfl⟩
  rw [flagScaleStep, dif_pos hmem]
  congr 1
  apply F.freeNode.injective
  exact Classical.choose_spec hmem

/-- The scale iterates are stable from node `m - d` on after `d` steps. -/
private theorem flagScaleStep_iterate_stable (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero => intro i _; omega
  | succ d ih =>
      intro i _
      let T := flagScaleStep F B X
      have ih' : ∀ j : Fin m, m - d ≤ j.val → (T^[d + 1] 0) j = (T^[d] 0) j := ih
      have hleft : (T^[d + 1 + 1] 0) i = flagScaleStep F B X (T^[d + 1] 0) i :=
        congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = flagScaleStep F B X (T^[d] 0) i :=
        congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dif_neg hfree]
        refine congrArg Complex.exp (congrArg (fun z : ℂ => z + B i) ?_)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · simp [F.triangular i j hji]
        · have hval : i.val < j.val := by
            simpa only [Fin.lt_def] using lt_of_not_ge hji
          rw [ih' j (by omega)]

/-- Dependent entries of the scale vector satisfy the exact triangular formula. -/
private theorem flagScaleVector_dependent (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 j = (flagScaleStep F B X)^[m] 0 j := fun j =>
    flagScaleStep_iterate_stable F B X m j (by simp)
  have hfixed : flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dif_neg hi] using hcoord.symm

/- Proof sketch. Source: `08-mixed.tex:118–127` (the row tie `f_i = f_n + f_k + b`), `:1185–1190` (the cost
`U = e^{Re f_i} cos (Im f_n) ≍ |Z_k| Re Z_n`). The three nodes are dependent (`g.leading_dependent 1`,
`g.leading_dependent 0`, `g.ratio_dependent`), so each flag scale is `exp (∑_l c_{·,l} Z_l + B_·)` (the fixed point of
`flagScaleStep` after `m` steps; copy `flagScaleVector_dependent`, e.g. OneRateLayers/Pending/LayerSourcesAssembly.lean:76),
with `B := (fastExtension D).background (complexOrdinaryPart x)` and `Z := flagScales (fastExtension D) x`.
`g.log_row_tie` (`c_i = c_n + c_k` as rows) gives `Z_i = Z_n * Z_k * exp (B_i - B_n - B_k)` (`Complex.exp_add`,
`Finset.sum_add_distrib`). Then `‖Z_i‖ = ‖Z_n‖ ‖Z_k‖ ‖exp (…)‖`, `‖Z_n‖ ≠ 0` (an exponential), and unfold
`mechanismCost` and `binModulus`: `‖Z_i‖ * (Re Z_n / ‖Z_n‖) = ‖Z_k‖ * ‖exp (…)‖ * Re Z_n` (`field_simp`). -/
/-- The leading-band source cost is the bin modulus times the background factor of the row tie times `Re Z_n`.
Source: `08-mixed.tex:118–127,1185–1190`. -/
theorem fastMechanismCost_lead_eq {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (x : ComplexSpace (n + k)) :
    mechanismCost (fastExtension D) (g.leadingNode 1) (some (g.leadingNode 0)) x =
      binModulus (fastExtension D) g.ratioNode x *
        ‖Complex.exp ((fastExtension D).background (complexOrdinaryPart x) (g.leadingNode 1) -
          (fastExtension D).background (complexOrdinaryPart x) (g.leadingNode 0) -
          (fastExtension D).background (complexOrdinaryPart x) g.ratioNode)‖ *
        (flagScales (fastExtension D) x (g.leadingNode 0)).re := by
  classical
  rw [mechanismCost, binModulus]
  set B : ComplexSpace m := (fastExtension D).background (complexOrdinaryPart x) with hB
  set Z : Fin m → ℂ := flagScales (fastExtension D) x with hZ
  have hdep : ∀ (i : Fin m), i ∉ Set.range F.freeNode →
      Z i = Complex.exp ((∑ j, (F.coefficient i j : ℂ) * Z j) + B i) := by
    intro i hi
    exact flagScaleVector_dependent F B (complexFreePart x) hi
  have hi := hdep (g.leadingNode 1) (g.leading_dependent 1)
  have hn := hdep (g.leadingNode 0) (g.leading_dependent 0)
  have hk := hdep g.ratioNode g.ratio_dependent
  have hrow : ∀ j : Fin m, (F.coefficient (g.leadingNode 1) j : ℂ) =
      (F.coefficient (g.leadingNode 0) j : ℂ) + (F.coefficient g.ratioNode j : ℂ) := by
    intro j
    have h := congrFun g.log_row_tie j
    simp only [Pi.add_apply] at h
    have h1 : otherMixedClock 1 = 0 := by decide
    rw [h1] at h
    rw [h]
    simp
  have hsum : (∑ j, (F.coefficient (g.leadingNode 1) j : ℂ) * Z j) =
      (∑ j, (F.coefficient (g.leadingNode 0) j : ℂ) * Z j) +
        (∑ j, (F.coefficient g.ratioNode j : ℂ) * Z j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hrow j, add_mul]
  have hZi : Z (g.leadingNode 1) = Z (g.leadingNode 0) * Z g.ratioNode *
      Complex.exp (B (g.leadingNode 1) - B (g.leadingNode 0) - B g.ratioNode) := by
    calc Z (g.leadingNode 1)
        = Complex.exp ((∑ j, (F.coefficient (g.leadingNode 1) j : ℂ) * Z j) +
            B (g.leadingNode 1)) := hi
      _ = Complex.exp (((∑ j, (F.coefficient (g.leadingNode 0) j : ℂ) * Z j) +
              B (g.leadingNode 0)) +
            ((∑ j, (F.coefficient g.ratioNode j : ℂ) * Z j) + B g.ratioNode) +
            (B (g.leadingNode 1) - B (g.leadingNode 0) - B g.ratioNode)) := by
          rw [hsum]
          congr 1
          ring
      _ = Complex.exp ((∑ j, (F.coefficient (g.leadingNode 0) j : ℂ) * Z j) +
              B (g.leadingNode 0)) *
            Complex.exp ((∑ j, (F.coefficient g.ratioNode j : ℂ) * Z j) + B g.ratioNode) *
            Complex.exp (B (g.leadingNode 1) - B (g.leadingNode 0) - B g.ratioNode) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
      _ = Z (g.leadingNode 0) * Z g.ratioNode *
            Complex.exp (B (g.leadingNode 1) - B (g.leadingNode 0) - B g.ratioNode) := by
          rw [← hn, ← hk]
  have hnorm0 : ‖Z (g.leadingNode 0)‖ ≠ 0 := by
    rw [hn, Complex.norm_exp]
    exact (Real.exp_pos _).ne'
  rw [hZi, norm_mul, norm_mul, ← mul_div_assoc, div_eq_iff hnorm0]
  ring

end Hilbert16.MixedLayers
