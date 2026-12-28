import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.PowerAdmitCert
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
/-!
# Residual additive kernels: arguments, rooms and admitted boxes

The residual additive model `z' = G(X, E, H, z, η)`, prime `d/dw`, with
`G(X, 0, 0, z, η) = 0`, is traversed from the inner clock `q` to the outer
endpoint `p` solving `A(p) = Q`, `A(w) = w + δ q log (w / q)`, in normalized
time `w = q + t (p - q)`; its input lies in a small disk about the reference
state. A numerical room fixes a threshold above `2 (1 + M)`, with `M` the
total modulus of the fixed exponents, and an amplitude below the explicit
fraction `1 / (64 e^M (1 + |B / R_s|))` of the profile and state radii; both
depend only on the room data of the spec.
Source: 06-additive.tex:59-75,129-170.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The argument count of the residual additive kernel of a spec. -/
abbrev bDim (S : AdditiveBSpec) : ℕ :=
  1 + (1 + (1 + (S.slow.count + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))))

/-- The residual additive field at an argument point, normalized time `t` and
state `z`: `(p - q) G(slow(w), E(w), H(w), z, η)` with `w = q + t (p - q)` and
`p` the outer endpoint solving `w + δ q log (w / q) = Q`. -/
def addBFormula (S : AdditiveBSpec) (x : Space (bDim S)) (t z : ℝ) : ℝ :=
  let s := S.slow.count
  let e := S.left.count
  let h := S.right.count
  let o := S.ordinaryDimension
  let q := layClock s e h o x
  let Q := layOuter s e h o x
  let δ := layAction s e h o x
  let p := certOuterEndpoint s e h o x
  let w := q + t * (p - q)
  (p - q) * S.field.realValue (Fin.append (Fin.append (Fin.append
    (Fin.append (slowProfiles S.slow q Q w (laySlow s e h o x))
      (additiveLeftProfiles S.left S.leftPower q δ w (layLeft s e h o x)))
        (additiveRightProfiles S.right S.rightPower q Q δ w (layRight s e h o x)))
          (fun _ : Fin 1 => z)) (layParam s e h o x))

/-- The argument point with the input state replaced. -/
def withStateB (S : AdditiveBSpec) (x : Space (bDim S)) (y : ℝ) : Space (bDim S) :=
  (additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension).symm
    (layClock _ _ _ _ x, layOuter _ _ _ _ x, layAction _ _ _ _ x, laySlow _ _ _ _ x,
      layLeft _ _ _ _ x, layRight _ _ _ _ x, y, layParam _ _ _ _ x)

section Blocks

variable (S : AdditiveBSpec) (x : Space (bDim S))

/-- The inner clock `q` of an argument point. -/
abbrev addBInner : ℝ :=
  layClock S.slow.count S.left.count S.right.count S.ordinaryDimension x

/-- The outer clock `Q` of an argument point. -/
abbrev addBOuter : ℝ :=
  layOuter S.slow.count S.left.count S.right.count S.ordinaryDimension x

/-- The action parameter `δ` of an argument point. -/
abbrev addBDelta : ℝ :=
  layAction S.slow.count S.left.count S.right.count S.ordinaryDimension x

/-- The input state of an argument point. -/
abbrev addBState : ℝ :=
  layState S.slow.count S.left.count S.right.count S.ordinaryDimension x

/-- The slow amplitudes `χ` of an argument point. -/
abbrev addBChi : Space S.slow.count :=
  laySlow S.slow.count S.left.count S.right.count S.ordinaryDimension x

/-- The left fast amplitudes `e` of an argument point. -/
abbrev addBLeftAmp : Space S.left.count :=
  layLeft S.slow.count S.left.count S.right.count S.ordinaryDimension x

/-- The right fast amplitudes `d` of an argument point. -/
abbrev addBRightAmp : Space S.right.count :=
  layRight S.slow.count S.left.count S.right.count S.ordinaryDimension x

/-- The ordinary field parameters `η` of an argument point. -/
abbrev addBParam : Space S.ordinaryDimension :=
  layParam S.slow.count S.left.count S.right.count S.ordinaryDimension x

/-- The outer endpoint `p` of an argument point. -/
abbrev addBEnd : ℝ :=
  certOuterEndpoint S.slow.count S.left.count S.right.count S.ordinaryDimension x

/-- The action `w = q + t (p - q)` at normalized time `t`. -/
abbrev addBW (t : ℝ) : ℝ := addBInner S x + t * (addBEnd S x - addBInner S x)

/-- The slow profiles at normalized time `t`. -/
abbrev addBSlow (t : ℝ) : Space S.slow.count :=
  slowProfiles S.slow (addBInner S x) (addBOuter S x) (addBW S x t) (addBChi S x)

/-- The left fast profiles `E(w)` at normalized time `t`. -/
abbrev addBLeft (t : ℝ) : Space S.left.count :=
  additiveLeftProfiles S.left S.leftPower (addBInner S x) (addBDelta S x) (addBW S x t)
    (addBLeftAmp S x)

/-- The right fast profiles `H(w)` at normalized time `t`. -/
abbrev addBRight (t : ℝ) : Space S.right.count :=
  additiveRightProfiles S.right S.rightPower (addBInner S x) (addBOuter S x) (addBDelta S x)
    (addBW S x t) (addBRightAmp S x)

/-- The argument of the spec field at normalized time `t` and state `z`. -/
def addBArg (t z : ℝ) :
    Space (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append (addBSlow S x t) (addBLeft S x t))
    (addBRight S x t)) (fun _ : Fin 1 => z)) (addBParam S x)

theorem addBFormula_eq (t z : ℝ) :
    addBFormula S x t z =
      (addBEnd S x - addBInner S x) * S.field.realValue (addBArg S x t z) := rfl

end Blocks

/-- The total modulus `M` of the slow exponents and of the left and right
powers of a residual additive model. -/
def addBPowerMass (D : AdditiveBRoomData) : ℝ :=
  (∑ j, |(D.slow.exponent j : ℝ)|) + (∑ j, |(D.leftPower j : ℝ)|) +
    ∑ j, |(D.rightPower j : ℝ)|

theorem addBPowerMass_nonneg (D : AdditiveBRoomData) : 0 ≤ addBPowerMass D := by
  unfold addBPowerMass
  positivity

/-- The threshold bound `2 (1 + M)` of the inner clock. -/
def addBThr (D : AdditiveBRoomData) : ℝ := 2 * (1 + addBPowerMass D)

/-- The amplitude fraction `1 / (64 e^M (1 + |B / R_s|))`. -/
def addBBudget (D : AdditiveBRoomData) : ℝ :=
  1 / (64 * Real.exp (addBPowerMass D) * (1 + |D.boundRatio|))

theorem addBBudget_pos (D : AdditiveBRoomData) : 0 < addBBudget D := by
  unfold addBBudget
  positivity

/-- A numerical room of the residual additive kernel of a spec: a threshold
above the explicit bound, an amplitude below the explicit fraction of the
profile and state radii, an input radius within a quarter of the state
radius, and a parameter slack inside the parameter radius.
Source: 06-additive.tex:66-70,157-164. -/
structure AddBRoom (S : AdditiveBSpec) where
  thr : ℝ
  amp : ℝ
  inRad : ℝ
  pSlack : ℝ
  thr_large : max 1 (addBThr (additiveBRoomData S)) < thr
  amp_pos : 0 < amp
  amp_le : amp ≤ addBBudget (additiveBRoomData S) * min (min 1 S.profileRadius) S.stateRadius
  inRad_pos : 0 < inRad
  inRad_le : inRad ≤ S.stateRadius / 4
  pSlack_pos : 0 < pSlack
  pSlack_small : pSlack < S.parameterRadius

namespace AddBRoom

variable {S : AdditiveBSpec} (M : AddBRoom S)

/-- The admitted box of a room. -/
def domain : Set (Space (bDim S)) :=
  admitBox S.slow.count S.left.count S.right.count S.ordinaryDimension M.thr M.amp M.inRad
    M.pSlack S.stateCenter S.parameterCenter

theorem domain_open : IsOpen M.domain :=
  isOpen_admitBox _ _ _ _ _ _ _ _ _ _

/-- The kernel state domain: admitted points, positive actions, field
arguments in the field domain and states in the state disk. -/
def stateDomain : Set (Space (bDim S) × ℝ × ℝ) :=
  {u | u.1 ∈ M.domain ∧ 0 < addBW S u.1 u.2.1 ∧
    complexify (addBArg S u.1 u.2.1 u.2.2) ∈ S.field.domain ∧
    |u.2.2 - S.stateCenter| < S.stateRadius}

end AddBRoom

end Hilbert16.PowerAnnuli
