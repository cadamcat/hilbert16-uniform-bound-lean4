import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.AdditiveA.FormalParts
import Hilbert16.AdditiveA.Pending.PolyMajorant
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalStateSlope
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The formal slow graph of the damped additive model

Along the actual radial path the profiles obey `w ∂_w X_i = r_i X_i`, so on
functions of the formal arguments `Y = (X, η)` the derivative `∂_w` becomes
`h (D - h ∂_h)` with `h = 1 / w` and the weighted Euler operator
`D = ∑ r_i X_i ∂_{X_i}`. The formal graph `∑ a_j(Y) h ^ j` of the lateral
equation `v' = σ (1 + Z) v + g (X, v, η) / w` is therefore determined by
`a_0 = 0` and the triangular recursion
`σ (1 + Z) a_{j+1} = D a_j - j a_j - [h ^ j] g (X, ∑_{i ≤ j} a_i h ^ i, η)`,
which divides by the nonzero diagonal and differentiates only the previous
coefficient. The residual of a truncation along the actual path is the
formal residual evaluated at `h = 1 / w`; it vanishes to the order of the
truncation in `h`.
Source: `06-additive.tex:285–316,475–560`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Formal arguments: all slow profiles, including the clock correction, and
the ordinary parameters. -/
abbrev FormalPoint (S : AdditiveASpec) := ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)

/-- The field arguments of a formal point at state `v`; the clock correction
slot is not seen by the field. -/
def formalFieldArgs (S : AdditiveASpec) (Y : FormalPoint S) (v : ℂ) : FormalPoint S :=
  Fin.append (Fin.append (fun i => Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i)))
    (fun _ : Fin 1 => v)) (fun i => Y (Fin.natAdd (S.slow.count + 1) i))

/-- The field at a formal point. -/
def formalField (S : AdditiveASpec) (Y : FormalPoint S) (v : ℂ) : ℂ :=
  S.field.value (formalFieldArgs S Y v)

/-- The diagonal coefficient `σ (1 + Z)` at a formal point. -/
def formalDiagonal (S : AdditiveASpec) (Y : FormalPoint S) : ℂ :=
  (S.sign : ℂ) * (1 + Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)))

/-- The weighted Euler operator of the slow profiles. -/
def formalEuler (S : AdditiveASpec) (f : FormalPoint S → ℂ) (Y : FormalPoint S) : ℂ :=
  ∑ i : Fin (S.slow.count + 1), (additiveSlowWeight S.slow i : ℂ) *
    Y (Fin.castAdd S.ordinaryDimension i) *
      fderiv ℂ f Y (Pi.single (Fin.castAdd S.ordinaryDimension i) 1)

/-- The `j`-th Taylor coefficient at `h = 0` of the field along a formal
state polynomial. -/
def formalForcing (S : AdditiveASpec) (P : FormalPoint S → ℂ → ℂ) (j : ℕ)
    (Y : FormalPoint S) : ℂ :=
  iteratedDeriv j (fun h => formalField S Y (P Y h)) 0 / (j.factorial : ℂ)

/-- One step of the formal graph recursion: from the truncation `∑_{i ≤ j}`
and the coefficient `a_j` to the truncation `∑_{i ≤ j+1}` and `a_{j+1}`. -/
def formalGraphStep (S : AdditiveASpec) (j : ℕ)
    (st : (FormalPoint S → ℂ → ℂ) × (FormalPoint S → ℂ)) :
    (FormalPoint S → ℂ → ℂ) × (FormalPoint S → ℂ) :=
  let a : FormalPoint S → ℂ := fun Y => (formalDiagonal S Y)⁻¹ *
    (formalEuler S st.2 Y - (j : ℂ) * st.2 Y - formalForcing S st.1 j Y)
  (fun Y h => st.1 Y h + a Y * h ^ (j + 1), a)

/-- The truncation `∑_{i ≤ j} a_i h ^ i` and the coefficient `a_j`. -/
def formalGraphState (S : AdditiveASpec) :
    ℕ → (FormalPoint S → ℂ → ℂ) × (FormalPoint S → ℂ)
  | 0 => (fun _ _ => 0, fun _ => 0)
  | j + 1 => formalGraphStep S j (formalGraphState S j)

/-- The formal graph coefficient `a_j`. -/
def formalGraph (S : AdditiveASpec) (j : ℕ) : FormalPoint S → ℂ := (formalGraphState S j).2

/-- The formal graph truncation `∑_{i < J} a_i h ^ i`. -/
def formalGraphTrunc (S : AdditiveASpec) (J : ℕ) (Y : FormalPoint S) (h : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, formalGraph S j Y * h ^ j

/-- The residual of a truncation: `h (D - h ∂_h) P - σ (1 + Z) P - h g (P)`,
written with the Euler operator applied coefficientwise. Along the actual
radial path it is the defect of the lateral equation at `h = 1 / w`. -/
def formalGraphResidual (S : AdditiveASpec) (J : ℕ) (Y : FormalPoint S) (h : ℂ) : ℂ :=
  (∑ j ∈ Finset.range J, h ^ (j + 1) *
      (formalEuler S (formalGraph S j) Y - (j : ℂ) * formalGraph S j Y)) -
    formalDiagonal S Y * formalGraphTrunc S J Y h - h * formalField S Y (formalGraphTrunc S J Y h)

/-- The formal room: profiles of size below `ρ` and ordinary parameters within
`η` of the center. -/
def formalRoom (S : AdditiveASpec) (ρ η : ℝ) : Set (FormalPoint S) :=
  {Y | ‖fun i : Fin (S.slow.count + 1) => Y (Fin.castAdd S.ordinaryDimension i)‖ < ρ ∧
    ‖(fun i : Fin S.ordinaryDimension => Y (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < η}

/-- The state derivative of the field at a formal point. -/
def formalStateSlope (S : AdditiveASpec) (Y : FormalPoint S) (v : ℂ) : ℂ :=
  deriv (formalField S Y) v

/-- The formal slow coefficients of the state slope at the formal graph:
`s_j = [h ^ j] ∂_v g (Y, ∑_{i ≤ j} a_i h ^ i)`. -/
def formalSlope (S : AdditiveASpec) (j : ℕ) (Y : FormalPoint S) : ℂ :=
  iteratedDeriv j (fun h => formalStateSlope S Y ((formalGraphState S j).1 Y h)) 0 /
    (j.factorial : ℂ)

theorem formalSlope_zero (S : AdditiveASpec) (Y : FormalPoint S) :
    formalSlope S 0 Y = additiveAFormalStateSlope S Y := by
  simp only [formalSlope, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rfl

/-- The scaled majorant sequence of the formal graph: `m_0 = 0` and
`m_{k+1} = ε (m_k + ∑_{j ≤ k} B / s ^ j [X ^ k] (∑_{i ≤ k} m_i X ^ i) ^ j)`. -/
def gevreyMajorant (ε B s : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ε * (gevreyMajorant ε B s k + ∑ j ∈ Finset.range (k + 1), B / s ^ j *
      ((∑ i : Fin (k + 1), Polynomial.C (gevreyMajorant ε B s i) * Polynomial.X ^ (i : ℕ)) ^ j).coeff k)
decreasing_by all_goals (try simp_wf) <;> omega

end Hilbert16.AdditiveA
