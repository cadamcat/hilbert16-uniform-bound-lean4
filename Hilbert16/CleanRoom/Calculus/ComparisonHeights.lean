import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.InverseGraph
/-! # A common vanishing bound for the old angular heights -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Normalization of the last free logarithm gives a common height
modulus on the actual angular rooms, before selecting any trial targets.
Source: `02-flags.tex:288–301,389–404`, `04-calculus.tex:46–56,751–786,839–855`. -/
theorem comparisonHeightModulus (tests : ControlledPacketTests F b R ι) :
    ∃ H : VanishingModulus,
      ∀ i sign band z, z ∈ ((tests.test i).geometry.room sign band).domain → |z.im| ≤ H.value z.re := by
  let C := tests.commonBound ^ 2
  have C_nonnegative : 0 ≤ C := sq_nonneg _
  let H : VanishingModulus := {
    value := fun w => C * Real.exp (-w)
    nonnegative := fun w => mul_nonneg C_nonnegative (Real.exp_nonneg _)
    tends_zero := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  }
  refine ⟨H, fun i sign band z hz => ?_⟩
  let T := tests.test i
  let last := T.path.smallestNode
  have start : (T.geometry.room sign band).start < z.re := hz.1
  have pastPath : T.path.start < z.re :=
    (T.geometry.path_start.trans_eq (T.geometry.common_start sign band).symm).trans_lt start
  have pos := T.geometry.constant_positive
  have smallest : Real.exp z.re / T.geometry.constant ≤ T.path.rate last z.re := by
    have pay := (T.geometry.real_rate_bounds sign band last z.re start).1
    rw [T.path.smallest_log z.re pastPath] at pay
    exact pay
  have last_le : T.path.rate last z.re ≤ T.path.rate band z.re := by
    have atLast := T.path.smallest_last
    by_cases same : band = last
    · simp [same]
    · have lt : band < last := by
        have different : band.val ≠ last.val := fun eq => same (Fin.ext eq)
        have inRange := band.isLt
        omega
      exact (T.geometry.real_rate_order sign band band last z.re start lt).le
  have denom : 0 < Real.exp z.re / T.geometry.constant :=
    div_pos (Real.exp_pos _) pos
  calc
    |z.im| ≤ T.geometry.constant / T.path.rate band z.re :=
      T.geometry.angular_width sign band z hz
    _ ≤ T.geometry.constant / (Real.exp z.re / T.geometry.constant) :=
      div_le_div_of_nonneg_left pos.le denom (smallest.trans last_le)
    _ = T.geometry.constant ^ 2 * Real.exp (-z.re) := by
      rw [div_div_eq_mul_div, Real.exp_neg, div_eq_mul_inv, pow_two]
    _ ≤ H.value z.re := by
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ pos.le (tests.geometry_bound i) _) (Real.exp_nonneg _)

#print axioms comparisonHeightModulus

end Hilbert16.CleanRoom
