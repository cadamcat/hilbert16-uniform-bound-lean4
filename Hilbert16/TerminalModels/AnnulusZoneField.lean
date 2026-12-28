import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnnulusCellBin
import Hilbert16.TerminalModels.AnnulusMasterField
import Hilbert16.TerminalModels.AnnulusZoneChart
import Hilbert16.TerminalModels.AnnulusZoneTools
/-! # The simple-root factor of the resonance zone

The box factor of the resonance zone is the master field read in the box
layout `(o, c, Y, v)`: ordinary arguments `o` and pinned generators `c`,
pure-time profiles `Y`, and the rescaled weighted state `v`, with value
`σ v (1 - v^(m-1) F(o, (c + Y) v^s))`.
Source: 09-subdivision.tex:365–401,556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision

variable {k r : ℕ} {α : Type*}

def bO (y : Fin (k + r + r + 1) → α) : Fin k → α :=
  fun i => y (Fin.castAdd 1 (Fin.castAdd r (Fin.castAdd r i)))
def bC (y : Fin (k + r + r + 1) → α) : Fin r → α :=
  fun i => y (Fin.castAdd 1 (Fin.castAdd r (Fin.natAdd k i)))
def bY (y : Fin (k + r + r + 1) → α) : Fin r → α :=
  fun i => y (Fin.castAdd 1 (Fin.natAdd (k + r) i))
def bV (y : Fin (k + r + r + 1) → α) : α := y (Fin.natAdd (k + r + r) 0)

@[simp] theorem bO_mk (o : Fin k → α) (c Y : Fin r → α) (v : α) :
    bO (Fin.append (Fin.append (Fin.append o c) Y) (fun _ : Fin 1 => v)) = o := by
  funext i; simp [bO, Fin.append_left]
@[simp] theorem bC_mk (o : Fin k → α) (c Y : Fin r → α) (v : α) :
    bC (Fin.append (Fin.append (Fin.append o c) Y) (fun _ : Fin 1 => v)) = c := by
  funext i; simp [bC, Fin.append_left, Fin.append_right]
@[simp] theorem bY_mk (o : Fin k → α) (c Y : Fin r → α) (v : α) :
    bY (Fin.append (Fin.append (Fin.append o c) Y) (fun _ : Fin 1 => v)) = Y := by
  funext i; simp [bY, Fin.append_left, Fin.append_right]
@[simp] theorem bV_mk (o : Fin k → α) (c Y : Fin r → α) (v : α) :
    bV (Fin.append (Fin.append (Fin.append o c) Y) (fun _ : Fin 1 => v)) = v := by
  simp [bV, Fin.append_right]

/-- The box layout map into the master layout. -/
def boxL [One α] [Zero α] [Neg α] [Sub α] (σ : α) (y : Fin (k + r + r + 1) → α) :
    Fin (k + r + 2 + (4 + r)) → α :=
  Fin.append (mkOrd (bO y) (bC y) σ (-σ)) (mkGen 0 (bV y - 1) 0 0 (bY y))

theorem boxL_analytic (σ : ℂ) (y : ComplexSpace (k + r + r + 1)) :
    AnalyticAt ℂ (fun y : ComplexSpace (k + r + r + 1) => (boxL σ y : ComplexSpace _)) y := by
  refine AnalyticAt.pi fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simp only [boxL, mkOrd, Fin.append_left]; exact coord_analyticAt _ y
      | right j =>
        simp only [boxL, mkOrd, Fin.append_left, Fin.append_right]; exact coord_analyticAt _ y
    | right i =>
      simp only [boxL, mkOrd, Fin.append_left, Fin.append_right]
      fin_cases i <;> exact analyticAt_const
  | right i =>
    induction i using Fin.addCases with
    | left i =>
      simp only [boxL, mkGen, Fin.append_right, Fin.append_left]
      fin_cases i
      · exact analyticAt_const
      · exact (coord_analyticAt _ y).sub analyticAt_const
      · exact analyticAt_const
      · exact analyticAt_const
    | right j =>
      simp only [boxL, mkGen, Fin.append_right]; exact coord_analyticAt _ y

theorem boxL_complexify (σ : ℝ) (x : Space (k + r + r + 1)) :
    boxL (σ : ℂ) (complexify x) = complexify (boxL σ x) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simp [boxL, mkOrd, Fin.append_left, bO, complexify]
      | right j => simp [boxL, mkOrd, Fin.append_left, Fin.append_right, bC, complexify]
    | right i =>
      fin_cases i <;> simp [boxL, mkOrd, Fin.append_left, Fin.append_right, complexify]
  | right i =>
    induction i using Fin.addCases with
    | left i =>
      fin_cases i <;> simp [boxL, mkGen, Fin.append_left, Fin.append_right, bV, complexify]
    | right j => simp [boxL, mkGen, Fin.append_right, bY, complexify]

/-- The box field of the resonance zone. -/
def boxField (F0 : BoundedAnalyticField (k + r + 1)) (m : ℝ) (ea es : Fin r → ℝ) (σ : ℝ) :
    BoundedAnalyticField (k + r + r + 1) :=
  compMapField (masterField F0 ![0, 1, 0, m - 1] ea es) (boxL (σ : ℂ))
    (fun y => boxL_analytic (σ : ℂ) y) (boxL σ) (boxL_complexify σ)

theorem boxField_realValue (F0 : BoundedAnalyticField (k + r + 1)) (m : ℝ) (ea es : Fin r → ℝ)
    (σ : ℝ) (o : Space k) (c Y : Space r) (v : ℝ) (hv : |v - 1| < 1 / 2)
    (hdom : complexify (Fin.append (Fin.append o (fun j => (c j + Y j) * v ^ (es j)))
      (fun _ : Fin 1 => (0 : ℝ))) ∈ F0.domain) :
    (boxField F0 m ea es σ).realValue (Fin.append (Fin.append (Fin.append o c) Y)
      (fun _ : Fin 1 => v)) =
      σ * v * (1 - v ^ (m - 1) * F0.realValue (Fin.append (Fin.append o
        (fun j => (c j + Y j) * v ^ (es j))) (fun _ : Fin 1 => (0 : ℝ)))) := by
  rw [boxField, compMapField_realValue]
  have hlay : boxL σ (Fin.append (Fin.append (Fin.append o c) Y) (fun _ : Fin 1 => v)) =
      Fin.append (mkOrd o c σ (-σ)) (mkGen 0 (v - 1) 0 0 Y) := by
    simp only [boxL, bO_mk, bC_mk, bY_mk, bV_mk]
  rw [hlay]
  have harg : mRealArg ea es (Fin.append (mkOrd o c σ (-σ)) (mkGen 0 (v - 1) 0 0 Y)) =
      Fin.append (Fin.append o (fun j => (c j + Y j) * v ^ (es j))) (fun _ : Fin 1 => (0 : ℝ)) := by
    rw [mRealArg_mk]
    congr 2
    funext j
    simp
  rw [masterField_realValue F0 _ ea es _ (by simp) (by simpa using hv) (by rw [harg]; exact hdom)]
  unfold masterReal
  simp only [mT_mk, mW_mk, mAo_mk, mAg_mk, mGo_mk, mGg_mk, harg]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_zero, Real.rpow_zero,
    Real.rpow_one, add_sub_cancel]
  ring

end Hilbert16.TerminalModels
