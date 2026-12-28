import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.FlagFreeLogExp
/-!
# The exponentials of the chart logarithms are the chart scales
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- At a free node the triangular logarithm system takes the given free logarithm. -/
private theorem flagLogStep_of_mem (B : ComplexSpace m) (lam : ComplexSpace k) (L : Fin m → ℂ)
    {i : Fin m} (h : i ∈ Set.range F.freeNode) :
    flagLogStep F B lam L i = lam (Classical.choose h) := by
  simp only [flagLogStep, dif_pos h]

/-- At a dependent node the triangular logarithm system takes the exact formula in the
exponentials of the later nodes. -/
private theorem flagLogStep_of_not_mem (B : ComplexSpace m) (lam : ComplexSpace k) (L : Fin m → ℂ)
    {i : Fin m} (h : i ∉ Set.range F.freeNode) :
    flagLogStep F B lam L i = ∑ j, (F.coefficient i j : ℂ) * Complex.exp (L j) + B i := by
  simp only [flagLogStep, dif_neg h]

/-- At a free node the triangular scale system takes the free coordinate. -/
private theorem flagScaleStep_of_mem (B : ComplexSpace m) (X : ComplexSpace k) (Z : Fin m → ℂ)
    {i : Fin m} (h : i ∈ Set.range F.freeNode) :
    flagScaleStep F B X Z i = X (Classical.choose h) := by
  simp only [flagScaleStep, dif_pos h]

/-- At a dependent node the triangular scale system takes the exponential of the exact
formula in the other scales. -/
private theorem flagScaleStep_of_not_mem (B : ComplexSpace m) (X : ComplexSpace k)
    (Z : Fin m → ℂ) {i : Fin m} (h : i ∉ Set.range F.freeNode) :
    flagScaleStep F B X Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i) := by
  simp only [flagScaleStep, dif_neg h]

/-- Iterates of the logarithm system are exponentiated to iterates of the scale system once a
node has settled. A node `i` is settled after `m - i` steps, because a dependent node reads only
nodes with larger index (`FlagSignature.triangular`). -/
private theorem exp_flagLogStep_iterate (B : ComplexSpace m) (lam : ComplexSpace k)
    (X : ComplexSpace k) (hlam : ∀ l : Fin k, Complex.exp (lam l) = X l) (s : ℕ) :
    ∀ i : Fin m, m ≤ i.val + s →
      Complex.exp ((flagLogStep F B lam)^[s] 0 i) = (flagScaleStep F B X)^[s] 0 i := by
  induction s with
  | zero =>
      intro i hi
      exfalso
      have := i.isLt
      omega
  | succ s ih =>
      intro i hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      by_cases hmem : i ∈ Set.range F.freeNode
      · rw [flagLogStep_of_mem B lam _ hmem, flagScaleStep_of_mem B X _ hmem]
        exact hlam _
      · rw [flagLogStep_of_not_mem B lam _ hmem, flagScaleStep_of_not_mem B X _ hmem]
        congr 2
        apply Finset.sum_congr rfl
        intro j _
        by_cases hlt : i < j
        · have hlt' : i.val < j.val := hlt
          rw [ih j (by omega)]
        · rw [F.triangular i j (not_lt.mp hlt)]
          simp

/- Proof sketch. `flagLogarithms E t x = flagLogVector F B (flagFreeLog t x)` with `B` the backgrounds at the
ordinary part, and `flagScales E x = flagScaleVector F B (complexFreePart x)` (FlagChartDefs.lean). The log
vector is triangular: free nodes take the free logarithms, dependent nodes `L_i = ∑_j c_ij exp L_j + B_i`
(`flagLogVector` definition). Show `fun i => exp (flagLogVector … i)` is a fixed point of `flagScaleStep F B X`
with `X = complexFreePart x` (free nodes: `exp_flagFreeLog` on `flagFreeLogDomain t`; dependent nodes:
`exp (∑ c_ij Z_j + B_i)` with `Z_j = exp L_j`), and that the iterate `(flagScaleStep F B X)^[m] 0` reaches every
fixed point (strict triangularity: node `i` reads only nodes `> i`; induction on `m - i`). -/
/-- On the domain of a determination, the exponentials of its chart logarithms are the single-valued chart
scales. -/
theorem exp_flagLogarithms (E : FlagChartExtension C) (t : FlagLift F) {x : ComplexSpace (n + k)}
    (hx : x ∈ flagLogDomain E t) (i : Fin m) :
    Complex.exp (flagLogarithms E t x i) = flagScales E x i := by
  have hfree : ∀ l : Fin k, Complex.exp (flagFreeLog t x l) = complexFreePart x l :=
    fun l => exp_flagFreeLog t hx.1 l
  unfold flagLogarithms flagLogVector flagScales flagScaleVector
  exact exp_flagLogStep_iterate (F := F) (E.background (complexOrdinaryPart x))
    (flagFreeLog t x) (complexFreePart x) hfree m i (Nat.le_add_left m i.val)

end Hilbert16.OneRateLayers
