import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.StepBundle
/-!
# Room-argument bundles of logarithmic passages

The room arguments of a logarithmic passage (`argsFrom`) are built from the
clock at both ends, the state at the start, the signed amplitude and the
profile coefficients. When the clocks and the state are signed system
coordinates plus constants, and the amplitude is a signed coordinate, these
arguments are finite expressions: affine exponentials for the profiles, and
one exponential operation for the bounded drift of the right amplitudes.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Dm c : ℕ} {Qc : Fin c → PrimitiveCall Dm}

/-- A signed coordinate plus a constant. -/
structure SForm (Dm : ℕ) where
  s : ℝ
  i : Fin Dm
  c : ℝ

namespace SForm

variable (f : SForm Dm)

def eval (z : Space Dm) : ℝ := f.s * z f.i + f.c

def expr : TerminalExpression Qc := .add (.mul (.constant f.s) (.coordinate f.i)) (.constant f.c)

@[simp] theorem expr_eval (z : Space Dm) : (f.expr (Qc := Qc)).eval z = f.eval z := rfl

theorem expr_reg (z : Space Dm) : (f.expr (Qc := Qc)).RegularAt z := ⟨⟨trivial, trivial⟩, trivial⟩

theorem expr_avoid {t : Fin Dm} (h : f.i ≠ t) : AvoidsCoord (f.expr (Qc := Qc)) t :=
  avoidsCoord_add (avoidsCoord_mul (avoidsCoord_constant _ _) (avoidsCoord_coordinate h))
    (avoidsCoord_constant _ _)

end SForm

/-- A single-support weight. -/
def supp1 (i : Fin Dm) (v : ℝ) : Space Dm := fun t => if t = i then v else 0

theorem supp1_sum (i : Fin Dm) (v : ℝ) (z : Space Dm) : ∑ t, supp1 i v t * z t = v * z i := by
  simp only [supp1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem supp1_avoid {i t : Fin Dm} (h : i ≠ t) (v : ℝ) : supp1 i v t = 0 := by
  simp [supp1, Ne.symm h]

variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k)

/-- The data of a logarithmic passage bundle. -/
structure ArgsData (Dm r k : ℕ) where
  θL : SForm Dm
  θR : SForm Dm
  vL : SForm Dm
  sA : ℝ
  iA : Fin Dm
  iχ : Fin r → Fin Dm
  iord : Fin k → Fin Dm

namespace ArgsData

variable (X : ArgsData Dm r k) (R : ℝ) (hR : 0 < R)

def A0e : TerminalExpression Qc := .mul (.constant X.sA) (.coordinate X.iA)

def lenE : TerminalExpression Qc := .add (X.θR.expr) (.mul (.constant (-1)) (X.θL.expr))

def driftE (l : Fin nR) : TerminalExpression Qc :=
  .mul (.constant (D.β (D.σ (.inr l)) : ℝ)) (.mul (X.A0e (Qc := Qc)) (X.lenE (Qc := Qc)))

def expL (l : Fin nL) : TerminalExpression Qc :=
  .affineExponential ((D.a (D.σ (.inl l)) : ℝ) * X.θL.c + (D.β (D.σ (.inl l)) : ℝ) * X.vL.c)
    (supp1 X.θL.i ((D.a (D.σ (.inl l)) : ℝ) * X.θL.s) +
      supp1 X.vL.i ((D.β (D.σ (.inl l)) : ℝ) * X.vL.s))

def expR (l : Fin nR) : TerminalExpression Qc :=
  .affineExponential ((D.a (D.σ (.inr l)) : ℝ) * X.θR.c + (D.β (D.σ (.inr l)) : ℝ) * X.vL.c)
    (supp1 X.θR.i ((D.a (D.σ (.inr l)) : ℝ) * X.θR.s) +
      supp1 X.vL.i ((D.β (D.σ (.inr l)) : ℝ) * X.vL.s))

def paramE (s : Fin (k + 1)) : TerminalExpression Qc :=
  Fin.lastCases (X.A0e (Qc := Qc)) (fun t => .coordinate (X.iord t)) s

/-- The room-argument bundle. -/
def bundle : StepBundle Qc D.spec where
  LE := X.lenE
  WE := .mul (.constant (D.κ : ℝ)) (.mul (X.A0e) (X.lenE))
  EE := fun l => .mul (.coordinate (X.iχ (D.σ (.inl l)))) (X.expL D l)
  HE := fun l => .mul (.coordinate (X.iχ (D.σ (.inr l))))
    (.mul (X.expR D l) (.analytic _ (expOp R hR) (fun _ => X.driftE D l)))
  IE := .constant 0
  PE := fun s => X.paramE s

theorem expL_eval (l : Fin nL) (z : Space Dm) : ((X.expL (Qc := Qc) D l)).eval z =
    Real.exp ((D.a (D.σ (.inl l)) : ℝ) * X.θL.eval z + (D.β (D.σ (.inl l)) : ℝ) * X.vL.eval z) := by
  simp only [expL, TerminalExpression.eval, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    supp1_sum, SForm.eval]
  congr 1
  ring

theorem expR_eval (l : Fin nR) (z : Space Dm) : ((X.expR (Qc := Qc) D l)).eval z =
    Real.exp ((D.a (D.σ (.inr l)) : ℝ) * X.θR.eval z + (D.β (D.σ (.inr l)) : ℝ) * X.vL.eval z) := by
  simp only [expR, TerminalExpression.eval, Pi.add_apply, add_mul, Finset.sum_add_distrib,
    supp1_sum, SForm.eval]
  congr 1
  ring

theorem paramE_eval (s : Fin (k + 1)) (z : Space Dm) : ((X.paramE (Qc := Qc) s)).eval z =
    Fin.snoc (α := fun _ => ℝ) (fun t => z (X.iord t)) (X.sA * z X.iA) s := by
  induction s using Fin.lastCases with
  | last => simp [paramE, A0e, TerminalExpression.eval]
  | cast t => simp [paramE, TerminalExpression.eval]

/-- The bundle values are the logarithmic passage arguments. -/
theorem bundleRoom_eq (z : Space Dm) :
    bundleRoom (X.bundle (Qc := Qc) D R hR) z =
      argsFrom D (fun t => z (X.iord t)) (X.sA * z X.iA) (fun c => z (X.iχ c))
        (X.θL.eval z) (X.vL.eval z) (X.θR.eval z) := by
  simp only [bundleRoom, mkMixed, argsFrom]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · simp [bundle, lenE, TerminalExpression.eval]
    ring
  · simp [bundle, lenE, A0e, TerminalExpression.eval]
    ring
  · funext l
    simp only [bundle, TerminalExpression.eval]
    rw [X.expL_eval D l z]
  · funext l
    simp only [bundle, TerminalExpression.eval, expOp_eval]
    rw [X.expR_eval D l z, ← Real.exp_add]
    simp only [driftE, lenE, A0e, TerminalExpression.eval, SForm.expr_eval]
    congr 2
    ring
  · rfl
  · funext s
    exact X.paramE_eval s z

theorem lenE_reg (z : Space Dm) : (X.lenE (Qc := Qc)).RegularAt z :=
  ⟨X.θR.expr_reg z, ⟨trivial, X.θL.expr_reg z⟩⟩

theorem driftE_reg (l : Fin nR) (z : Space Dm) : (X.driftE (Qc := Qc) D l).RegularAt z :=
  ⟨trivial, ⟨⟨trivial, trivial⟩, X.lenE_reg z⟩⟩

theorem cont_of_reg {E : TerminalExpression Qc} (h : ∀ z, E.RegularAt z) : Continuous E.eval := by
  have hL : LitOn Qc univ E.eval := ⟨E, fun z _ => ⟨h z, rfl⟩⟩
  exact continuousOn_univ.mp ((LitOn.analyticOn hL isOpen_univ).continuousOn)

/-- The tower data of the passage bundle. -/
def tower : TowerData Qc D.spec where
  G := X.bundle D R hR
  R := R
  hR := hR
  DR := fun l => X.driftE D l
  cLE := cont_of_reg (fun z => X.lenE_reg z)
  cWE := cont_of_reg (fun z => ⟨trivial, ⟨⟨trivial, trivial⟩, X.lenE_reg z⟩⟩)
  cEE := fun l => cont_of_reg (fun _ => ⟨trivial, trivial⟩)
  cHE := fun l => by
    have h1 : Continuous (fun z => ((X.expR (Qc := Qc) D l)).eval z) :=
      cont_of_reg (fun _ => trivial)
    have h2 : Continuous (fun z => ((X.driftE (Qc := Qc) D l)).eval z) :=
      cont_of_reg (fun z => X.driftE_reg D l z)
    have e : (fun z => ((X.bundle (Qc := Qc) D R hR).HE l).eval z) = fun z =>
        z (X.iχ (D.σ (.inr l))) * (((X.expR (Qc := Qc) D l)).eval z *
          Real.exp (((X.driftE (Qc := Qc) D l)).eval z)) := by
      funext z
      rfl
    show Continuous (fun z => ((X.bundle (Qc := Qc) D R hR).HE l).eval z)
    rw [e]
    exact (continuous_apply _).mul (h1.mul (Real.continuous_exp.comp h2))
  cPE := fun s => cont_of_reg (fun z => by
    show ((X.paramE (Qc := Qc) s)).RegularAt z
    induction s using Fin.lastCases with
    | last => simp only [paramE, Fin.lastCases_last]; exact ⟨trivial, trivial⟩
    | cast t => simp only [paramE, Fin.lastCases_castSucc]; trivial)
  cDR := fun l => cont_of_reg (fun z => X.driftE_reg D l z)
  reg := fun z hz => by
    refine ⟨X.lenE_reg z, ⟨trivial, ⟨⟨trivial, trivial⟩, X.lenE_reg z⟩⟩, fun l => ⟨trivial, trivial⟩,
      fun l => ⟨trivial, ⟨trivial, ⟨fun _ => X.driftE_reg D l z, ?_⟩⟩⟩, trivial, fun s => ?_⟩
    · rw [expOp_mem]
      simpa using hz l
    · show ((X.paramE (Qc := Qc) s)).RegularAt z
      induction s using Fin.lastCases with
      | last => simp only [paramE, Fin.lastCases_last]; exact ⟨trivial, trivial⟩
      | cast t => simp only [paramE, Fin.lastCases_castSucc]; trivial
  regDR := fun z l => X.driftE_reg D l z

end ArgsData

#print axioms ArgsData.bundleRoom_eq
#print axioms ArgsData.tower

end Hilbert16.TerminalAnnuli
