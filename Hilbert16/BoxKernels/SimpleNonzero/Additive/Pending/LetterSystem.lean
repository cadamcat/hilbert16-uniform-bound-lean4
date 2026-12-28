import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Spec
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.BoxKernels.SimpleZero.MixTerminal
import Hilbert16.BoxKernels.SimpleZero.Ops
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.BoxKernels.Ties.TieLetter
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.ShortTower
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

private abbrev addSysNA (N : TerminalBoxForm P ε) : ℕ :=
  addDim (N.profiles.count + 1) N.factor.ordinaryCount

namespace NzAddData

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0}
variable (G : NzAddData Fm hlam) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
  (i j : Fin L0.count)

private abbrev addSysDM : ℕ :=
  tgDim L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)

private def addSysArgIdx (q : Fin (addSysNA N)) : Fin (addSysDM (N := N) L0 i j) :=
  tgS2 L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
    (Fin.castAdd 1 q)

private def addSysCall (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    Fin 1 → PrimitiveCall (addSysDM (N := N) L0 i j) :=
  fun _ => ⟨addSysNA N, G.M.admitted lib,
    ⟨addSysArgIdx (N := N) L0 i j, fun q q' h => by
      simpa [addSysArgIdx, tgS2, Fin.ext_iff] using h⟩⟩

private def addSysEndT (e : Bool) : Fin 4 := if e then 0 else 2
private def addSysEndZ (e : Bool) : Fin 4 := if e then 1 else 3

private def addSysEndC (e : Bool) : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  if e then G.cL else G.cR

private def addSysEndρ (e : Bool) : ℝ := if e then G.ρL else G.ρR

private theorem addSysEndρ_pos (e : Bool) : 0 < G.addSysEndρ e := by
  unfold addSysEndρ
  cases e
  · exact G.ρR_pos
  · exact G.ρL_pos

private theorem addSysEndBall (e : Bool) :
    ball (G.addSysEndC e) (2 * G.addSysEndρ e) ⊆ Fm.dom := by
  unfold addSysEndC addSysEndρ
  cases e
  · exact G.ballR
  · exact G.ballL

private def addSysBaseOp (e : Bool) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn (fun w => G.σ * Fm.base w)
    (fun w hw => analyticAt_const.mul (Fm.base_analytic w hw))
    (G.addSysEndC e) (G.addSysEndρ e) (G.addSysEndρ_pos e) (G.addSysEndBall e)

private def addSysShiftOp (e : Bool) (c : ℝ) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn (fun w => Fm.shift w ^ c)
    (fun w hw => AnalyticAt.comp (g := fun x : ℝ => Real.rpow x c)
      (f := Fm.shift) (rpow_analyticAt_of_pos (Fm.shift_pos w hw) c)
      (Fm.shift_analytic w hw))
    (G.addSysEndC e) (G.addSysEndρ e) (G.addSysEndρ_pos e) (G.addSysEndBall e)

private def addSysRestOp (e : Bool) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn Fm.rest Fm.rest_analytic (G.addSysEndC e) (G.addSysEndρ e)
    (G.addSysEndρ_pos e) (G.addSysEndBall e)

private def addSysLogShiftOp (e : Bool) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn (fun w => Real.log (Fm.shift w))
    (fun w hw => (analyticAt_log (Fm.shift_pos w hw)).comp (Fm.shift_analytic w hw))
    (G.addSysEndC e) (G.addSysEndρ e) (G.addSysEndρ_pos e) (G.addSysEndBall e)

private def addSysLinOp (e : Bool) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn Fm.lin Fm.lin_analytic (G.addSysEndC e) (G.addSysEndρ e)
    (G.addSysEndρ_pos e) (G.addSysEndBall e)

private theorem addSys_pos_of_unit_ball {y : Space 1}
    (hy : y ∈ ball (fun _ : Fin 1 => (1 : ℝ)) 1) : 0 < y 0 := by
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)] at hy
  have h := hy 0
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h
  rw [abs_lt] at h
  linarith

private def addSysPowOp (c : ℝ) : BoundedAnalyticOperation 1 :=
  opOn (fun y => y 0 ^ c)
    (fun y hy => AnalyticAt.comp (g := fun t : ℝ => Real.rpow t c)
      (f := fun y : Space 1 => y 0)
      (rpow_analyticAt_of_pos (by change 0 < y 0 at hy; exact hy) c)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt y))
    (fun _ : Fin 1 => 1) (1 / 2) (by norm_num)
    (by
      intro y hy
      have hy' : y ∈ ball (fun _ : Fin 1 => (1 : ℝ)) 1 := by
        simpa using hy
      exact addSys_pos_of_unit_ball hy')

private def addSysArgE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (e : Bool) : Fin (N.factor.ordinaryCount + N.profiles.count + 1) →
      TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  Fin.append
    (Fin.append
      (fun l => .coordinate (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0
        (addSysNA N) (lpIdxO L0 _ _ l)))
      (fun jj => .mul (.coordinate (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxC L0 _ _ jj)))
        (.affineExponential 0
          (supp1 (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0
            (addSysNA N) (addSysEndT e)) (N.profiles.clockPower jj : ℝ)))))
    (fun _ : Fin 1 => .coordinate (tgTieI L0 i j
      (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N) (addSysEndZ e)))

private theorem addSysArgE_eval (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (e : Bool) (z : Space (addSysDM (N := N) L0 i j)) :
    (fun l => (addSysArgE G L0 i j lib e l).eval z) =
      zArgLg N (fun jj => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxC L0 _ _ jj)))
        (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxO L0 _ _ l)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0
          (addSysNA N) (addSysEndT e)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0
          (addSysNA N) (addSysEndZ e))) := by
  funext idx
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
    · simp only [addSysArgE, zArgLg, mkArg, Fin.append_left, TerminalExpression.eval]
    · simp only [addSysArgE, zArgLg, mkArg, Fin.append_left, Fin.append_right,
        TerminalExpression.eval, supp1_sum, zero_add]
  · simp only [addSysArgE, zArgLg, mkArg, Fin.append_right, TerminalExpression.eval]

private theorem addSysArgE_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (e : Bool) (z : Space (addSysDM (N := N) L0 i j)) (l) :
    (addSysArgE G L0 i j lib e l).RegularAt z := by
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
    · simp only [addSysArgE, Fin.append_left]; trivial
    · simp only [addSysArgE, Fin.append_left, Fin.append_right]; exact ⟨trivial, trivial⟩
  · simp only [addSysArgE, Fin.append_right]; trivial

private def addSysActE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (e : Bool) : TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  .mul (.mul (.coordinate (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
      0 (addSysNA N) (lpIdxB L0 _ _)))
    (.analytic _ (G.addSysBaseOp e) (addSysArgE G L0 i j lib e)))
    (.mul (.affineExponential 0 (supp1 (tgTieI L0 i j
      (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N) (addSysEndT e))
      (N.clockPower : ℝ)))
      (.analytic _ (G.addSysShiftOp e (N.clockPower : ℝ)) (addSysArgE G L0 i j lib e)))

private def addSysGamE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (e : Bool) : TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  .mul (.constant (G.σ * (N.clockPower : ℝ)⁻¹))
    (.mul (.coordinate (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxB L0 _ _)))
      (.mul (.affineExponential 0 (supp1 (tgTieI L0 i j
        (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N) (addSysEndT e))
        (N.clockPower : ℝ)))
        (.analytic _ (G.addSysRestOp e) (addSysArgE G L0 i j lib e))))

private def addSysYE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (e : Bool) (jj : Fin N.profiles.count) : TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  .mul (.mul (.coordinate (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
      0 (addSysNA N) (lpIdxC L0 _ _ jj)))
    (.affineExponential 0 (supp1 (tgTieI L0 i j
      (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N) (addSysEndT e))
      (N.profiles.clockPower jj : ℝ))))
    (.analytic _ (G.addSysShiftOp e (N.profiles.clockPower jj : ℝ))
      (addSysArgE G L0 i j lib e))

private def addSysLogShE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (e : Bool) : TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  .analytic _ (G.addSysLogShiftOp e) (addSysArgE G L0 i j lib e)

private def addSysInnerE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  addSysActE G L0 i j lib G.lowLeft

private def addSysOuterE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  .add (addSysActE G L0 i j lib (!G.lowLeft))
    (.mul (addSysGamE G L0 i j lib G.lowLeft)
      (.add
        (.mul (.constant (N.clockPower : ℝ))
          (.add (.coordinate (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
            0 (addSysNA N) (addSysEndT (!G.lowLeft))))
            (.mul (.constant (-1)) (.coordinate (tgTieI L0 i j
              (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
              (addSysEndT G.lowLeft))))))
        (.mul (.constant (N.clockPower : ℝ))
          (.add (addSysLogShE G L0 i j lib (!G.lowLeft))
            (.mul (.constant (-1)) (addSysLogShE G L0 i j lib G.lowLeft))))))

private def addSysDeltaE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  .mul (addSysGamE G L0 i j lib G.lowLeft) (.inv (addSysActE G L0 i j lib G.lowLeft))

private def addSysRatioE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  .mul (addSysOuterE G L0 i j lib) (.inv (addSysActE G L0 i j lib (!G.lowLeft)))

private def addSysAmpE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (jj : Fin N.profiles.count) : TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  if (N.profiles.clockPower jj / N.clockPower : ℚ) < 0 then
    addSysYE G L0 i j lib G.lowLeft jj
  else
    .mul (addSysYE G L0 i j lib (!G.lowLeft) jj)
      (.analytic _ (addSysPowOp (N.profiles.clockPower jj / N.clockPower : ℝ))
        (fun _ : Fin 1 => addSysRatioE G L0 i j lib))

private def addSysSlowAmpE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    Fin (N.profiles.count + 1) → TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  Fin.lastCases (addSysDeltaE G L0 i j lib) (addSysAmpE G L0 i j lib)

private def addSysKargE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    Fin (addSysNA N) → TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  Fin.append (fun _ : Fin 1 => addSysInnerE G L0 i j lib)
    (Fin.append (fun _ : Fin 1 => addSysOuterE G L0 i j lib)
      (Fin.append (fun _ : Fin 1 => addSysDeltaE G L0 i j lib)
        (Fin.append (addSysSlowAmpE G L0 i j lib)
          (Fin.append (fun _ : Fin 1 => .analytic _ (G.addSysLinOp G.fwd)
            (addSysArgE G L0 i j lib G.fwd))
            (fun l => .coordinate (tgP L0 i j
              (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
              (lpIdxO L0 _ _ l)))))))

private def addSysOutE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  .analytic _ (G.addSysLinOp (!G.fwd)) (addSysArgE G L0 i j lib (!G.fwd))

private theorem addSysActE_eval (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (e : Bool) (z : Space (addSysDM (N := N) L0 i j)) :
    (addSysActE G L0 i j lib e).eval z =
      nzAct Fm G.σ (z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxB L0 _ _)))
        (fun jj => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxC L0 _ _ jj)))
        (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxO L0 _ _ l)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT e)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (addSysEndZ e))) := by
  simp [addSysActE, addSysBaseOp, addSysShiftOp, addSysArgE_eval, opOn,
    TerminalExpression.eval, supp1_sum, zArgLg, mkArg, addSysEndC, addSysEndρ,
    addSysEndρ_pos, addSysEndBall, nzAct]

private theorem addSysGamE_eval (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (e : Bool) (z : Space (addSysDM (N := N) L0 i j)) :
    (addSysGamE G L0 i j lib e).eval z =
      nzGam Fm G.σ (z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxB L0 _ _)))
        (fun jj => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxC L0 _ _ jj)))
        (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxO L0 _ _ l)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT e)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ e))) := by
  simp [addSysGamE, addSysRestOp, addSysArgE_eval, opOn,
    TerminalExpression.eval, supp1_sum, zArgLg, mkArg, addSysEndC, addSysEndρ,
    addSysEndρ_pos, addSysEndBall, nzGam]
  have hl : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hlam
  field_simp
  <;> ring

private theorem addSysYE_eval (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (e : Bool) (jj : Fin N.profiles.count) (z : Space (addSysDM (N := N) L0 i j)) :
    (addSysYE G L0 i j lib e jj).eval z =
      nzY Fm (fun jj0 => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxC L0 _ _ jj0)))
        (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxO L0 _ _ l)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT e)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ e))) jj := by
  simp [addSysYE, addSysShiftOp, addSysArgE_eval, opOn,
    TerminalExpression.eval, supp1_sum, zArgLg, mkArg, addSysEndC, addSysEndρ,
    addSysEndρ_pos, addSysEndBall, nzY]

private theorem addSysLogShE_eval (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (e : Bool) (z : Space (addSysDM (N := N) L0 i j)) :
    (addSysLogShE G L0 i j lib e).eval z =
      nzLogSh Fm (fun jj => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxC L0 _ _ jj)))
        (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxO L0 _ _ l)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT e)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ e))) := by
  simp [addSysLogShE, addSysLogShiftOp, addSysArgE_eval, opOn,
    TerminalExpression.eval, supp1_sum, zArgLg, mkArg, addSysEndC, addSysEndρ,
    addSysEndρ_pos, addSysEndBall, nzLogSh]

private theorem addSysOuterE_eval (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (z : Space (addSysDM (N := N) L0 i j)) :
    (addSysOuterE G L0 i j lib).eval z =
      nzOuter Fm G.σ (z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxB L0 _ _)))
        (fun jj => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxC L0 _ _ jj)))
        (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxO L0 _ _ l)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT G.lowLeft)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ G.lowLeft)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT (!G.lowLeft))))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ (!G.lowLeft)))) := by
  simp only [addSysOuterE, TerminalExpression.eval, addSysActE_eval,
    addSysGamE_eval, addSysLogShE_eval]
  unfold nzOuter
  ring

private theorem addSysDeltaE_eval (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (z : Space (addSysDM (N := N) L0 i j)) :
    (addSysDeltaE G L0 i j lib).eval z =
      nzGam Fm G.σ (z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxB L0 _ _)))
        (fun jj => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxC L0 _ _ jj)))
        (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxO L0 _ _ l)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT G.lowLeft)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ G.lowLeft))) /
      (nzAct Fm G.σ (z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxB L0 _ _)))
        (fun jj => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxC L0 _ _ jj)))
        (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxO L0 _ _ l)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT G.lowLeft)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ G.lowLeft)))) := by
  simp [addSysDeltaE, addSysGamE_eval, addSysActE_eval,
    TerminalExpression.eval, nzGam, nzAct, div_eq_mul_inv]

private theorem addSysRatioE_eval (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (z : Space (addSysDM (N := N) L0 i j)) :
    (addSysRatioE G L0 i j lib).eval z =
      (addSysOuterE G L0 i j lib).eval z /
        (addSysActE G L0 i j lib (!G.lowLeft)).eval z := by
  simp [addSysRatioE, TerminalExpression.eval, div_eq_mul_inv]

private theorem addSysSlowAmpE_eval (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (z : Space (addSysDM (N := N) L0 i j)) :
    (fun jj => (addSysSlowAmpE G L0 i j lib jj).eval z) =
      nzAmp Fm G.σ (z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxB L0 _ _)))
        (fun jj => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxC L0 _ _ jj)))
        (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxO L0 _ _ l)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT G.lowLeft)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ G.lowLeft)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT (!G.lowLeft))))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ (!G.lowLeft)))) := by
  funext jj
  refine Fin.lastCases ?_ (fun j0 => ?_) jj
  · simp only [addSysSlowAmpE, Fin.lastCases_last, Fin.snoc_last, TerminalExpression.eval, nzAmp]
    exact (addSysDeltaE_eval G L0 i j lib z)
  · simp only [addSysSlowAmpE, Fin.lastCases_castSucc, Fin.snoc_castSucc, nzAmp]
    rw [addSysAmpE]
    split_ifs
    · exact addSysYE_eval G L0 i j lib G.lowLeft j0 z
    · change (addSysYE G L0 i j lib (!G.lowLeft) j0).eval z *
        (addSysPowOp (N.profiles.clockPower j0 / N.clockPower : ℝ)).value
          (fun _ : Fin 1 => (addSysRatioE G L0 i j lib).eval z) = _
      rw [addSysYE_eval, addSysRatioE_eval,
        addSysOuterE_eval, addSysActE_eval]
      simp [addSysPowOp, opOn, TerminalExpression.eval, div_eq_mul_inv]

private theorem addSysKargE_eval (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (z : Space (addSysDM (N := N) L0 i j)) :
    (fun q => (addSysKargE G L0 i j lib q).eval z) =
      nzKargs Fm G.σ (z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxB L0 _ _)))
        (fun jj => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxC L0 _ _ jj)))
        (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxO L0 _ _ l)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT G.lowLeft)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ G.lowLeft)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT (!G.lowLeft))))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ (!G.lowLeft))))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT G.fwd)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ G.fwd))) := by
  have hamp := addSysSlowAmpE_eval G L0 i j lib z
  unfold nzKargs addPoint
  rw [addEquiv_symm_apply]
  funext q
  refine Fin.addCases (fun q => ?_) (fun q => ?_) q
  · simp only [addSysKargE, Fin.append_left, TerminalExpression.eval]
    exact addSysActE_eval G L0 i j lib G.lowLeft z
  · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · simp only [addSysKargE, Fin.append_left, Fin.append_right, TerminalExpression.eval]
      exact addSysOuterE_eval G L0 i j lib z
    · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · simp only [addSysKargE, Fin.append_left, Fin.append_right, TerminalExpression.eval]
        exact addSysDeltaE_eval G L0 i j lib z
      · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
        · simp only [addSysKargE, Fin.append_left, Fin.append_right, TerminalExpression.eval]
          exact congrFun hamp q
        · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
          · simp only [addSysKargE, Fin.append_left, Fin.append_right, TerminalExpression.eval]
            rw [addSysArgE_eval]
            simp [zArgLg, addSysLinOp, opOn]
          · simp only [addSysKargE, Fin.append_right, TerminalExpression.eval]

private theorem addSysOutE_eval (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (z : Space (addSysDM (N := N) L0 i j)) :
    (addSysOutE G L0 i j lib).eval z =
      Fm.lin (zArgLg N (fun jj => z (tgP L0 i j
        (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N) (lpIdxC L0 _ _ jj)))
        (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxO L0 _ _ l)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT (!G.fwd))))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ (!G.fwd))))) := by
  simp [addSysOutE, addSysLinOp, addSysArgE_eval, opOn,
    TerminalExpression.eval, zArgLg, mkArg, addSysEndC, addSysEndρ,
    addSysEndρ_pos, addSysEndBall]

private def addSysQIdx : Fin (addSysNA N) := Fin.castAdd _ 0
private def addSysOuterIdx : Fin (addSysNA N) := Fin.natAdd 1 (Fin.castAdd _ 0)
private def addSysDeltaIdx : Fin (addSysNA N) := Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ 0))
private def addSysAmpIdx (jj : Fin (N.profiles.count + 1)) : Fin (addSysNA N) :=
  Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd (1 + N.factor.ordinaryCount) jj)))
private def addSysInputIdx : Fin (addSysNA N) :=
  Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1
    (Fin.natAdd (N.profiles.count + 1) (Fin.castAdd N.factor.ordinaryCount 0))))
private def addSysParamIdx (l : Fin N.factor.ordinaryCount) : Fin (addSysNA N) :=
  Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1
    (Fin.natAdd (N.profiles.count + 1) (Fin.natAdd 1 l))))

private def addSysSlot (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (q : Fin (addSysNA N)) : TerminalExpression
    (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) := .coordinate (addSysArgIdx (N := N) L0 i j q)

private def addSysRoomQ (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  addSysSlot G L0 i j lib addSysQIdx
private def addSysRoomOuter (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  addSysSlot G L0 i j lib addSysOuterIdx
private def addSysRoomDelta (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  addSysSlot G L0 i j lib addSysDeltaIdx
private def addSysRoomAmp (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (jj : Fin (N.profiles.count + 1)) :
    TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) := addSysSlot G L0 i j lib (addSysAmpIdx jj)
private def addSysRoomInput (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  addSysSlot G L0 i j lib addSysInputIdx
private def addSysRoomParam (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (l : Fin N.factor.ordinaryCount) :
    TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  addSysSlot G L0 i j lib (addSysParamIdx l)

private def addSysRoomM (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    AddMI (N.profiles.count + 1) N.factor.ordinaryCount →
    TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib)
  | .inl ii =>
      if ii = 0 then .add (addSysRoomQ G L0 i j lib) (.constant (-G.M.thr))
      else if ii = 1 then
        .add (addSysRoomOuter G L0 i j lib)
          (.mul (.constant (-4)) (addSysRoomQ G L0 i j lib))
      else if ii = 2 then
        .add (.constant G.M.amp) (.mul (.constant (-1)) (addSysRoomDelta G L0 i j lib))
      else if ii = 3 then
        .add (.constant G.M.amp) (addSysRoomDelta G L0 i j lib)
      else if ii = 4 then
        .add (.constant G.M.amp) (.mul (.constant (-1)) (addSysRoomInput G L0 i j lib))
      else .add (.constant G.M.amp) (addSysRoomInput G L0 i j lib)
  | .inr (.inl (jj, b)) =>
      .add (.constant G.M.amp)
        (.mul (.constant (if b then -1 else 1)) (addSysRoomAmp G L0 i j lib jj))
  | .inr (.inr (l, b)) =>
      .add (.constant G.M.pSlack)
        (.mul (.constant (if b then -1 else 1))
          (.add (addSysRoomParam G L0 i j lib l)
            (.constant (-(nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0).parameterCenter l))))

private theorem addSysAddInner_idx (x : APoint (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0)) :
    addInner x = x (addSysQIdx (N := N)) := by
  rfl

private theorem addSysAddOuter_idx (x : APoint (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0)) :
    addOuter x = x (addSysOuterIdx (N := N)) := by
  rfl

private theorem addSysAddDelta_idx (x : APoint (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0)) :
    addDelta x = x (addSysDeltaIdx (N := N)) := by
  rfl

private theorem addSysAddAmp_idx (x : APoint (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0))
    (jj : Fin (N.profiles.count + 1)) :
    addAmp x jj = x (addSysAmpIdx (N := N) jj) := by
  rfl

private theorem addSysAddInput_idx (x : APoint (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0)) :
    addInput x = x (addSysInputIdx (N := N)) := by
  rfl

private theorem addSysAddParam_idx (x : APoint (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0))
    (l : Fin N.factor.ordinaryCount) :
    addParam x l = x (addSysParamIdx (N := N) l) := by
  rfl

private theorem addSysRoomM_eval (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (z : Space (addSysDM (N := N) L0 i j))
    (ι : AddMI (N.profiles.count + 1) N.factor.ordinaryCount) :
    (addSysRoomM G L0 i j lib ι).eval z = G.M.margin ι (fun q =>
      z (addSysArgIdx (N := N) L0 i j q)) := by
  let x : APoint (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) :=
    fun q => z (addSysArgIdx (N := N) L0 i j q)
  change (addSysRoomM G L0 i j lib ι).eval z = G.M.margin ι x
  have hq : (addSysRoomQ G L0 i j lib).eval z = addInner x := by
    calc
      _ = z (addSysArgIdx (N := N) L0 i j (addSysQIdx (N := N))) := by
        simp [addSysRoomQ, addSysSlot, TerminalExpression.eval]
      _ = x (addSysQIdx (N := N)) := rfl
      _ = addInner x := (addSysAddInner_idx G x).symm
  have ho : (addSysRoomOuter G L0 i j lib).eval z = addOuter x := by
    calc
      _ = z (addSysArgIdx (N := N) L0 i j (addSysOuterIdx (N := N))) := by
        simp [addSysRoomOuter, addSysSlot, TerminalExpression.eval]
      _ = x (addSysOuterIdx (N := N)) := rfl
      _ = addOuter x := (addSysAddOuter_idx G x).symm
  have hd : (addSysRoomDelta G L0 i j lib).eval z = addDelta x := by
    calc
      _ = z (addSysArgIdx (N := N) L0 i j (addSysDeltaIdx (N := N))) := by
        simp [addSysRoomDelta, addSysSlot, TerminalExpression.eval]
      _ = x (addSysDeltaIdx (N := N)) := rfl
      _ = addDelta x := (addSysAddDelta_idx G x).symm
  have ha (jj : Fin (N.profiles.count + 1)) :
      (addSysRoomAmp G L0 i j lib jj).eval z = addAmp x jj := by
    calc
      _ = z (addSysArgIdx (N := N) L0 i j (addSysAmpIdx (N := N) jj)) := by
        simp [addSysRoomAmp, addSysSlot, TerminalExpression.eval]
      _ = x (addSysAmpIdx (N := N) jj) := rfl
      _ = addAmp x jj := (addSysAddAmp_idx G x jj).symm
  have hi : (addSysRoomInput G L0 i j lib).eval z = addInput x := by
    calc
      _ = z (addSysArgIdx (N := N) L0 i j (addSysInputIdx (N := N))) := by
        simp [addSysRoomInput, addSysSlot, TerminalExpression.eval]
      _ = x (addSysInputIdx (N := N)) := rfl
      _ = addInput x := (addSysAddInput_idx G x).symm
  have hp (l : Fin N.factor.ordinaryCount) :
      (addSysRoomParam G L0 i j lib l).eval z = addParam x l := by
    calc
      _ = z (addSysArgIdx (N := N) L0 i j (addSysParamIdx (N := N) l)) := by
        simp [addSysRoomParam, addSysSlot, TerminalExpression.eval]
      _ = x (addSysParamIdx (N := N) l) := rfl
      _ = addParam x l := (addSysAddParam_idx G x l).symm
  rcases ι with ii | (⟨jj, b⟩ | ⟨l, b⟩)
  · fin_cases ii <;>
      simp [addSysRoomM, AddRoom.margin, TerminalExpression.eval, hq, ho, hd, hi] <;> ring
  · cases b <;>
      simp [addSysRoomM, AddRoom.margin, TerminalExpression.eval, ha jj] <;> ring
  · cases b <;>
      simp [addSysRoomM, AddRoom.margin, TerminalExpression.eval, hp l] <;> ring

private def addSysPreExt (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    Set (Space (addSysDM (N := N) L0 i j)) :=
  {z | (fun l => (addSysArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.addSysEndC G.lowLeft) (G.addSysEndρ G.lowLeft) ∧
    (fun l => (addSysArgE G L0 i j lib (!G.lowLeft) l).eval z) ∈
      ball (G.addSysEndC (!G.lowLeft)) (G.addSysEndρ (!G.lowLeft)) ∧
    0 < z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
      0 (addSysNA N) (lpIdxB L0 _ _))}

private def addSysExt (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    Set (Space (addSysDM (N := N) L0 i j)) :=
  {z | z ∈ addSysPreExt G L0 i j lib ∧
    (fun _ : Fin 1 => (addSysRatioE G L0 i j lib).eval z) ∈
      ball (fun _ : Fin 1 => (1 : ℝ)) (1 / 2)}

private theorem addSysArg_cont (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (e : Bool) :
    Continuous (fun z : Space (addSysDM (N := N) L0 i j) =>
      fun l => (addSysArgE G L0 i j lib e l).eval z) := by
  apply continuous_pi
  intro l
  exact continuous_iff_continuousAt.mpr fun z =>
    (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (addSysArgE_reg G L0 i j lib e z l)).continuousAt

private theorem addSysPreExt_open (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    IsOpen (addSysPreExt G L0 i j lib) := by
  have hB : IsOpen {z : Space (addSysDM (N := N) L0 i j) | 0 <
      z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxB L0 _ _))} :=
    isOpen_lt continuous_const (continuous_apply _)
  exact (isOpen_ball.preimage (addSysArg_cont G L0 i j lib G.lowLeft)).inter
    ((isOpen_ball.preimage (addSysArg_cont G L0 i j lib (!G.lowLeft))).inter hB)

private theorem addSysAct_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (addSysArgE G L0 i j lib e l).eval z) ∈
      ball (G.addSysEndC e) (G.addSysEndρ e)) :
    (addSysActE G L0 i j lib e).RegularAt z := by
  have hA : ∀ l, (addSysArgE G L0 i j lib e l).RegularAt z :=
    fun l => addSysArgE_reg G L0 i j lib e z l
  have hbase : (fun l => (addSysArgE G L0 i j lib e l).eval z) ∈
      ball (addSysBaseOp G e).center (addSysBaseOp G e).radius := by
    simpa [addSysBaseOp, addSysEndC, addSysEndρ, opOn] using he
  have hshift : (fun l => (addSysArgE G L0 i j lib e l).eval z) ∈
      ball (addSysShiftOp G e (N.clockPower : ℝ)).center
        (addSysShiftOp G e (N.clockPower : ℝ)).radius := by
    simpa [addSysShiftOp, addSysEndC, addSysEndρ, opOn] using he
  simp only [addSysActE, TerminalExpression.RegularAt]
  exact ⟨⟨trivial, ⟨hA, hbase⟩⟩, ⟨trivial, ⟨hA, hshift⟩⟩⟩

private theorem addSysGam_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (addSysArgE G L0 i j lib e l).eval z) ∈
      ball (G.addSysEndC e) (G.addSysEndρ e)) :
    (addSysGamE G L0 i j lib e).RegularAt z := by
  have hA : ∀ l, (addSysArgE G L0 i j lib e l).RegularAt z :=
    fun l => addSysArgE_reg G L0 i j lib e z l
  have hrest : (fun l => (addSysArgE G L0 i j lib e l).eval z) ∈
      ball (addSysRestOp G e).center (addSysRestOp G e).radius := by
    simpa [addSysRestOp, addSysEndC, addSysEndρ, opOn] using he
  simp only [addSysGamE, TerminalExpression.RegularAt]
  exact ⟨trivial, ⟨trivial, ⟨trivial, ⟨hA, hrest⟩⟩⟩⟩

private theorem addSysYE_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)} {e : Bool} (jj : Fin N.profiles.count)
    (he : (fun l => (addSysArgE G L0 i j lib e l).eval z) ∈
      ball (G.addSysEndC e) (G.addSysEndρ e)) :
    (addSysYE G L0 i j lib e jj).RegularAt z := by
  have hA : ∀ l, (addSysArgE G L0 i j lib e l).RegularAt z :=
    fun l => addSysArgE_reg G L0 i j lib e z l
  have hshift : (fun l => (addSysArgE G L0 i j lib e l).eval z) ∈
      ball (addSysShiftOp G e (N.profiles.clockPower jj : ℝ)).center
        (addSysShiftOp G e (N.profiles.clockPower jj : ℝ)).radius := by
    simpa [addSysShiftOp, addSysEndC, addSysEndρ, opOn] using he
  simp only [addSysYE, TerminalExpression.RegularAt]
  exact ⟨⟨trivial, trivial⟩, ⟨hA, hshift⟩⟩

private theorem addSysLogSh_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (addSysArgE G L0 i j lib e l).eval z) ∈
      ball (G.addSysEndC e) (G.addSysEndρ e)) :
    (addSysLogShE G L0 i j lib e).RegularAt z := by
  have hA : ∀ l, (addSysArgE G L0 i j lib e l).RegularAt z :=
    fun l => addSysArgE_reg G L0 i j lib e z l
  have hlog : (fun l => (addSysArgE G L0 i j lib e l).eval z) ∈
      ball (addSysLogShiftOp G e).center (addSysLogShiftOp G e).radius := by
    simpa [addSysLogShiftOp, addSysEndC, addSysEndρ, opOn] using he
  simp only [addSysLogShE, TerminalExpression.RegularAt]
  exact ⟨hA, hlog⟩

private theorem addSysLin_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (addSysArgE G L0 i j lib e l).eval z) ∈
      ball (G.addSysEndC e) (G.addSysEndρ e)) :
    (TerminalExpression.analytic _ (addSysLinOp G e) (addSysArgE G L0 i j lib e)).RegularAt z := by
  have hA : ∀ l, (addSysArgE G L0 i j lib e l).RegularAt z :=
    fun l => addSysArgE_reg G L0 i j lib e z l
  have hlin : (fun l => (addSysArgE G L0 i j lib e l).eval z) ∈
      ball (addSysLinOp G e).center (addSysLinOp G e).radius := by
    simpa [addSysLinOp, addSysEndC, addSysEndρ, opOn] using he
  exact ⟨hA, hlin⟩

private theorem addSysAct_pos (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (addSysArgE G L0 i j lib e l).eval z) ∈
      ball (G.addSysEndC e) (G.addSysEndρ e))
    (hB : 0 < z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
      0 (addSysNA N) (lpIdxB L0 _ _))) :
    0 < (addSysActE G L0 i j lib e).eval z := by
  rw [addSysActE_eval]
  have he' : (fun l => (addSysArgE G L0 i j lib e l).eval z) ∈
      ball (G.addSysEndC e) (2 * G.addSysEndρ e) :=
    ball_subset_ball (by linarith [G.addSysEndρ_pos e]) he
  have harg : (fun l => (addSysArgE G L0 i j lib e l).eval z) =
      zArgLg N (fun jj => z (tgP L0 i j
        (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N) (lpIdxC L0 _ _ jj)))
        (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (lpIdxO L0 _ _ l)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndT e)))
        (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
          0 (addSysNA N) (addSysEndZ e))) := addSysArgE_eval G L0 i j lib e z
  have he'' : zArgLg N (fun jj => z (tgP L0 i j
      (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N) (lpIdxC L0 _ _ jj)))
      (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxO L0 _ _ l)))
      (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (addSysEndT e)))
      (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (addSysEndZ e))) ∈ ball (G.addSysEndC e) (2 * G.addSysEndρ e) := by
    rw [← harg]
    exact he'
  have hd := G.addSysEndBall e he''
  have hs : 0 < G.σ * Fm.base (zArgLg N (fun jj => z (tgP L0 i j
      (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N) (lpIdxC L0 _ _ jj)))
      (fun l => z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxO L0 _ _ l)))
      (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (addSysEndT e)))
      (z (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (addSysEndZ e)))) := by
    cases e
    · simpa [addSysEndC, addSysEndρ] using G.sign_R _ he''
    · simpa [addSysEndC, addSysEndρ] using G.sign_L _ he''
  have hshift := Fm.shift_pos _ hd
  exact mul_pos (mul_pos hB hs)
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hshift _))

private theorem addSysOuter_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)}
    (hl : (fun l => (addSysArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.addSysEndC G.lowLeft) (G.addSysEndρ G.lowLeft))
    (hh : (fun l => (addSysArgE G L0 i j lib (!G.lowLeft) l).eval z) ∈
      ball (G.addSysEndC (!G.lowLeft)) (G.addSysEndρ (!G.lowLeft))) :
    (addSysOuterE G L0 i j lib).RegularAt z := by
  have hlogL : (addSysLogShE G L0 i j lib G.lowLeft).RegularAt z := addSysLogSh_reg G L0 i j lib hl
  have hlogH : (addSysLogShE G L0 i j lib (!G.lowLeft)).RegularAt z := addSysLogSh_reg G L0 i j lib hh
  have hγ : (addSysGamE G L0 i j lib G.lowLeft).RegularAt z := addSysGam_reg G L0 i j lib hl
  have ha : (addSysActE G L0 i j lib (!G.lowLeft)).RegularAt z := addSysAct_reg G L0 i j lib hh
  simp only [addSysOuterE, TerminalExpression.RegularAt]
  refine ⟨ha, ⟨hγ, ?_⟩⟩
  refine ⟨?_, ?_⟩
  · exact ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
  · exact ⟨trivial, ⟨hlogH, ⟨trivial, hlogL⟩⟩⟩

private theorem addSysDelta_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)}
    (hl : (fun l => (addSysArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.addSysEndC G.lowLeft) (G.addSysEndρ G.lowLeft))
    (hB : 0 < z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
      0 (addSysNA N) (lpIdxB L0 _ _))) :
    (addSysDeltaE G L0 i j lib).RegularAt z := by
  have hγ := addSysGam_reg G L0 i j lib hl
  have ha := addSysAct_reg G L0 i j lib hl
  have hne := (addSysAct_pos G L0 i j lib hl hB).ne'
  simp only [addSysDeltaE, TerminalExpression.RegularAt]
  exact ⟨hγ, ⟨ha, hne⟩⟩

private theorem addSysRatio_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)}
    (hl : (fun l => (addSysArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.addSysEndC G.lowLeft) (G.addSysEndρ G.lowLeft))
    (hh : (fun l => (addSysArgE G L0 i j lib (!G.lowLeft) l).eval z) ∈
      ball (G.addSysEndC (!G.lowLeft)) (G.addSysEndρ (!G.lowLeft)))
    (hB : 0 < z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
      0 (addSysNA N) (lpIdxB L0 _ _))) :
    (addSysRatioE G L0 i j lib).RegularAt z := by
  have ho := addSysOuter_reg G L0 i j lib hl hh
  have ha := addSysAct_reg G L0 i j lib hh
  have hne := (addSysAct_pos G L0 i j lib hh hB).ne'
  simp only [addSysRatioE, TerminalExpression.RegularAt]
  exact ⟨ho, ⟨ha, hne⟩⟩

private theorem addSysAmp_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)} (jj : Fin N.profiles.count)
    (hl : (fun l => (addSysArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.addSysEndC G.lowLeft) (G.addSysEndρ G.lowLeft))
    (hh : (fun l => (addSysArgE G L0 i j lib (!G.lowLeft) l).eval z) ∈
      ball (G.addSysEndC (!G.lowLeft)) (G.addSysEndρ (!G.lowLeft)))
    (hB : 0 < z (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
      0 (addSysNA N) (lpIdxB L0 _ _)))
    (hr : (fun _ : Fin 1 => (addSysRatioE G L0 i j lib).eval z) ∈
      ball (fun _ : Fin 1 => (1 : ℝ)) (1 / 2)) :
    (addSysAmpE G L0 i j lib jj).RegularAt z := by
  have hpow : (fun _ : Fin 1 => (addSysRatioE G L0 i j lib).eval z) ∈
      ball (addSysPowOp (N.profiles.clockPower jj / N.clockPower : ℝ)).center
        (addSysPowOp (N.profiles.clockPower jj / N.clockPower : ℝ)).radius := by
    simpa [addSysPowOp, opOn] using hr
  simp only [addSysAmpE]
  split_ifs with hneg
  · exact addSysYE_reg G L0 i j lib jj (e := G.lowLeft) hl
  · exact ⟨addSysYE_reg G L0 i j lib jj (e := !G.lowLeft) hh,
      ⟨fun _ => addSysRatio_reg G L0 i j lib hl hh hB, hpow⟩⟩

private theorem addSysKargE_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)}
    (hz : z ∈ addSysExt G L0 i j lib) (q : Fin (addSysNA N)) :
    (addSysKargE G L0 i j lib q).RegularAt z := by
  have hl := hz.1.1
  have hh := hz.1.2.1
  have hB := hz.1.2.2
  have haL := addSysAct_reg G L0 i j lib hl
  have haH := addSysAct_reg G L0 i j lib hh
  have hOuter := addSysOuter_reg G L0 i j lib hl hh
  have hDelta := addSysDelta_reg G L0 i j lib hl hB
  have hAmp : ∀ jj, (addSysAmpE G L0 i j lib jj).RegularAt z :=
    fun jj => addSysAmp_reg G L0 i j lib jj hl hh hB hz.2
  have hfwd : (fun l => (addSysArgE G L0 i j lib G.fwd l).eval z) ∈
      ball (G.addSysEndC G.fwd) (G.addSysEndρ G.fwd) := by
    cases hL : G.lowLeft <;> cases hF : G.fwd
    · simpa [hL, hF, addSysEndC, addSysEndρ] using hl
    · simpa [hL, hF, addSysEndC, addSysEndρ] using hh
    · simpa [hL, hF, addSysEndC, addSysEndρ] using hh
    · simpa [hL, hF, addSysEndC, addSysEndρ] using hl
  have hInput := addSysLin_reg G L0 i j lib (e := G.fwd) hfwd
  refine Fin.addCases (fun m => ?_) (fun m => ?_) q
  · simp only [addSysKargE, Fin.append_left]; exact haL
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
    · simp only [addSysKargE, Fin.append_left, Fin.append_right]; exact hOuter
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · simp only [addSysKargE, Fin.append_left, Fin.append_right]; exact hDelta
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [addSysKargE, Fin.append_left, Fin.append_right]
          refine Fin.lastCases ?_ (fun jj => ?_) m
          · simp only [addSysSlowAmpE, Fin.lastCases_last]; exact hDelta
          · simp only [addSysSlowAmpE, Fin.lastCases_castSucc]; exact hAmp jj
        · refine Fin.addCases (fun m => ?_) (fun l => ?_) m
          · simp only [addSysKargE, Fin.append_left, Fin.append_right]
            exact hInput
          · simp only [addSysKargE, Fin.append_right]; trivial

private theorem addSysOutE_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)}
    (hz : z ∈ addSysExt G L0 i j lib) :
    (addSysOutE G L0 i j lib).RegularAt z := by
  have he : (fun l => (addSysArgE G L0 i j lib (!G.fwd) l).eval z) ∈
      ball (G.addSysEndC (!G.fwd)) (G.addSysEndρ (!G.fwd)) := by
    cases hL : G.lowLeft <;> cases hF : G.fwd
    · simpa [hL, hF, addSysEndC, addSysEndρ] using hz.1.2.1
    · simpa [hL, hF, addSysEndC, addSysEndρ] using hz.1.1
    · simpa [hL, hF, addSysEndC, addSysEndρ] using hz.1.1
    · simpa [hL, hF, addSysEndC, addSysEndρ] using hz.1.2.1
  exact addSysLin_reg G L0 i j lib (e := !G.fwd) he

private theorem addSysRatio_contOn (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    ContinuousOn (fun z => fun _ : Fin 1 => (addSysRatioE G L0 i j lib).eval z)
      (addSysPreExt G L0 i j lib) := by
  apply continuousOn_pi.mpr
  intro q
  intro z hz
  exact (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (addSysRatio_reg G L0 i j lib hz.1 hz.2.1 hz.2.2)).continuousAt.continuousWithinAt

private theorem addSysExt_open (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    IsOpen (addSysExt G L0 i j lib) := by
  have h := (addSysRatio_contOn G L0 i j lib).isOpen_inter_preimage
    (addSysPreExt_open G L0 i j lib) (isOpen_ball (x := fun _ : Fin 1 => (1 : ℝ))
      (ε := (1 / 2 : ℝ)))
  convert h using 1
  ext z
  simp only [addSysExt, mem_inter_iff, mem_ofPred_eq, mem_preimage]

private abbrev AddSysExtMI :=
  (Fin (N.factor.ordinaryCount + N.profiles.count + 1) × Bool) ⊕
    ((Fin (N.factor.ordinaryCount + N.profiles.count + 1) × Bool) ⊕
      (Fin 1 ⊕ (Fin 1 × Bool)))

private def addSysExtM (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    AddSysExtMI (N := N) → TerminalExpression (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib)
  | .inl ι => ballM (addSysArgE G L0 i j lib G.lowLeft)
      (G.addSysEndC G.lowLeft) (G.addSysEndρ G.lowLeft) ι
  | .inr (.inl ι) => ballM (addSysArgE G L0 i j lib (!G.lowLeft))
      (G.addSysEndC (!G.lowLeft)) (G.addSysEndρ (!G.lowLeft)) ι
  | .inr (.inr (.inl _)) =>
      .coordinate (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxB L0 _ _))
  | .inr (.inr (.inr ι)) =>
      ballM (fun _ : Fin 1 => addSysRatioE G L0 i j lib)
        (fun _ : Fin 1 => 1) (1 / 2) ι

private theorem addSysExtM_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)} (hz : z ∈ addSysExt G L0 i j lib)
    (ι : AddSysExtMI (N := N)) : (addSysExtM G L0 i j lib ι).RegularAt z := by
  rcases ι with ι | ι | ι | ι
  · exact ballM_reg _ _ _ z (fun l => addSysArgE_reg G L0 i j lib G.lowLeft z l) ι
  · exact ballM_reg _ _ _ z
      (fun l => addSysArgE_reg G L0 i j lib (!G.lowLeft) z l) ι
  · trivial
  · exact ballM_reg _ _ _ z (fun _ => addSysRatio_reg G L0 i j lib
      hz.1.1 hz.1.2.1 hz.1.2.2) ι

private theorem addSysExtM_pos (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    {z : Space (addSysDM (N := N) L0 i j)} (hz : z ∈ addSysExt G L0 i j lib)
    (ι : AddSysExtMI (N := N)) : 0 < (addSysExtM G L0 i j lib ι).eval z := by
  rcases ι with ι | ι | ι | ι
  · exact (ballM_iff _ _ (G.addSysEndρ_pos G.lowLeft) z).mpr hz.1.1 ι
  · exact (ballM_iff _ _ (G.addSysEndρ_pos (!G.lowLeft)) z).mpr hz.1.2.1 ι
  · exact hz.1.2.2
  · exact (ballM_iff _ _ (by norm_num : (0 : ℝ) < 1 / 2) z).mpr hz.2 ι

private theorem addSysExt_complete (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (zs : ℕ → Space (addSysDM (N := N) L0 i j)) (b : Space (addSysDM (N := N) L0 i j))
    (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι : AddSysExtMI (N := N), ∃ c : ℝ, 0 < c ∧ ∀ n,
      c ≤ (addSysExtM G L0 i j lib ι).eval (zs n)) : b ∈ addSysExt G L0 i j lib := by
  have hleft : (fun l => (addSysArgE G L0 i j lib G.lowLeft l).eval b) ∈
      ball (G.addSysEndC G.lowLeft) (G.addSysEndρ G.lowLeft) := by
    apply (ballM_iff _ _ (G.addSysEndρ_pos G.lowLeft) b).mp
    intro ι
    obtain ⟨c, hc, h⟩ := hm (.inl ι)
    exact pos_of_limit (ballM_contAt _ _ _ b
      (fun l => addSysArgE_reg G L0 i j lib G.lowLeft b l) ι) hlim
      ⟨c, hc, fun n => by simpa [addSysExtM] using h n⟩
  have hright : (fun l => (addSysArgE G L0 i j lib (!G.lowLeft) l).eval b) ∈
      ball (G.addSysEndC (!G.lowLeft)) (G.addSysEndρ (!G.lowLeft)) := by
    apply (ballM_iff _ _ (G.addSysEndρ_pos (!G.lowLeft)) b).mp
    intro ι
    obtain ⟨c, hc, h⟩ := hm (.inr (.inl ι))
    exact pos_of_limit (ballM_contAt _ _ _ b
      (fun l => addSysArgE_reg G L0 i j lib (!G.lowLeft) b l) ι) hlim
      ⟨c, hc, fun n => by simpa [addSysExtM] using h n⟩
  obtain ⟨cB, hcB, hB⟩ := hm (.inr (.inr (.inl 0)))
  have hBlim : 0 < b (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
      0 (addSysNA N) (lpIdxB L0 _ _)) :=
    pos_of_limit (continuous_apply _).continuousAt hlim
      ⟨cB, hcB, fun n => by simpa [addSysExtM, TerminalExpression.eval] using hB n⟩
  have hpre : b ∈ addSysPreExt G L0 i j lib := ⟨hleft, hright, hBlim⟩
  have hratio : (fun _ : Fin 1 => (addSysRatioE G L0 i j lib).eval b) ∈
      ball (fun _ : Fin 1 => (1 : ℝ)) (1 / 2) := by
    apply (ballM_iff _ _ (by norm_num : (0 : ℝ) < 1 / 2) b).mp
    intro ι
    obtain ⟨c, hc, h⟩ := hm (.inr (.inr (.inr ι)))
    exact pos_of_limit (ballM_contAt _ _ _ b
      (fun _ => addSysRatio_reg G L0 i j lib hleft hright hBlim) ι) hlim
      ⟨c, hc, fun n => by simpa [addSysExtM] using h n⟩
  exact ⟨hpre, hratio⟩

private def addSysAdm (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    Set (Space (addSysDM (N := N) L0 i j)) :=
  {z | ∀ ι : AddMI (N.profiles.count + 1) N.factor.ordinaryCount,
    0 < (addSysRoomM G L0 i j lib ι).eval z}

private theorem addSysRoomM_reg (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (z : Space (addSysDM (N := N) L0 i j))
    (ι : AddMI (N.profiles.count + 1) N.factor.ordinaryCount) :
    (addSysRoomM G L0 i j lib ι).RegularAt z := by
  rcases ι with ii | (⟨jj, b⟩ | ⟨l, b⟩)
  · fin_cases ii <;>
      simp [addSysRoomM, addSysRoomQ, addSysRoomOuter, addSysRoomDelta,
        addSysRoomAmp, addSysRoomInput, addSysRoomParam, addSysSlot,
        TerminalExpression.RegularAt]
  · simp [addSysRoomM, addSysRoomAmp, addSysSlot, TerminalExpression.RegularAt]
  · simp [addSysRoomM, addSysRoomParam, addSysSlot, TerminalExpression.RegularAt]

private theorem addSysRoomM_cont (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (ι : AddMI (N.profiles.count + 1) N.factor.ordinaryCount) :
    Continuous (fun z => (addSysRoomM G L0 i j lib ι).eval z) := by
  exact continuous_iff_continuousAt.mpr fun z =>
    (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (addSysRoomM_reg G L0 i j lib z ι)).continuousAt

private theorem addSysAdm_iff (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (z : Space (addSysDM (N := N) L0 i j)) :
    z ∈ addSysAdm G L0 i j lib ↔
      (fun q => z (addSysArgIdx (N := N) L0 i j q)) ∈ G.M.domain := by
  let x : APoint (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) :=
    fun q => z (addSysArgIdx (N := N) L0 i j q)
  change (∀ ι : AddMI (N.profiles.count + 1) N.factor.ordinaryCount,
    0 < (addSysRoomM G L0 i j lib ι).eval z) ↔ x ∈ G.M.domain
  have hM := G.M.mem_domain_iff x
  constructor
  · intro hz
    apply hM.mpr
    intro ι
    rw [← addSysRoomM_eval G L0 i j lib z ι]
    exact hz ι
  · intro hx
    have hm := hM.mp hx
    intro ι
    rw [addSysRoomM_eval G L0 i j lib z ι]
    exact hm ι

private theorem addSysAdm_open (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    IsOpen (addSysAdm G L0 i j lib) := by
  have hset : addSysAdm G L0 i j lib =
      ⋂ ι, {z | 0 < (addSysRoomM G L0 i j lib ι).eval z} := by
    ext z
    simp [addSysAdm]
  rw [hset]
  exact isOpen_iInter_of_finite fun ι =>
    isOpen_lt continuous_const (addSysRoomM_cont G L0 i j lib ι)

private theorem addSysAdm_complete (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (zs : ℕ → Space (addSysDM (N := N) L0 i j)) (b : Space (addSysDM (N := N) L0 i j))
    (hzs : ∀ n, zs n ∈ addSysAdm G L0 i j lib)
    (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι : AddMI (N.profiles.count + 1) N.factor.ordinaryCount,
      ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (addSysRoomM G L0 i j lib ι).eval (zs n)) :
    b ∈ addSysAdm G L0 i j lib := by
  rw [addSysAdm_iff]
  let x : APoint (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) :=
    fun q => b (addSysArgIdx (N := N) L0 i j q)
  change x ∈ G.M.domain
  have hM := G.M.mem_domain_iff x
  apply hM.mpr
  intro ι
  obtain ⟨c, hc, h⟩ := hm ι
  rw [← addSysRoomM_eval G L0 i j lib b ι]
  exact pos_of_limit (addSysRoomM_cont G L0 i j lib ι).continuousAt hlim ⟨c, hc, h⟩

private def addSysTP (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4) :
    Space (addSysDM (N := N) L0 i j) :=
  tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
    xp e
    (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
    (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
    (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
      (Fin.append xp e)) 0 0

private theorem addSysTP_ties (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4) :
    (addSysTP G L0 i j lib xp e)
      (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) 0) = Real.log (rdClockL L0 _ _ i (Fin.append xp e)) ∧
    (addSysTP G L0 i j lib xp e)
      (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) 1) = rdStateL L0 _ _ i (Fin.append xp e) ∧
    (addSysTP G L0 i j lib xp e)
      (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) 2) = Real.log (rdClockR L0 _ _ j (Fin.append xp e)) ∧
    (addSysTP G L0 i j lib xp e)
      (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) 3) = rdStateR L0 _ _ j (Fin.append xp e) := by
  simp only [addSysTP, tgPt_tie, boxTie_lgv]
  simp [stageInv]

private theorem addSysTP_params (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4) :
    (addSysTP G L0 i j lib xp e)
      (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        (lpIdxB L0 _ _)) = rdB L0 _ _ (Fin.append xp e) ∧
    (fun jj => (addSysTP G L0 i j lib xp e)
      (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        (lpIdxC L0 _ _ jj))) = rdC L0 _ _ (Fin.append xp e) ∧
    (fun l => (addSysTP G L0 i j lib xp e)
      (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        (lpIdxO L0 _ _ l))) = rdO L0 _ _ (Fin.append xp e) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [addSysTP, tgPt_p, rdB]
  · funext jj
    simp [addSysTP, tgPt_p, rdC]
  · funext l
    simp [addSysTP, tgPt_p, rdO]

private theorem addSysTP_end (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4)
    (b : Bool) :
    (addSysTP G L0 i j lib xp e)
      (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        (addSysEndT b)) = Real.log (if b then rdClockL L0 _ _ i (Fin.append xp e) else
          rdClockR L0 _ _ j (Fin.append xp e)) ∧
    (addSysTP G L0 i j lib xp e)
      (tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        (addSysEndZ b)) = (if b then rdStateL L0 _ _ i (Fin.append xp e) else
          rdStateR L0 _ _ j (Fin.append xp e)) := by
  obtain ⟨h0, h1, h2, h3⟩ := addSysTP_ties G L0 i j lib xp e
  cases b
  · exact ⟨h2, h3⟩
  · exact ⟨h0, h1⟩

private theorem addSysArg_actual (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4)
    (b : Bool) :
    (fun l => (addSysArgE G L0 i j lib b l).eval (addSysTP G L0 i j lib xp e)) =
      if b then argL L0 i (Fin.append xp e) else argR L0 j (Fin.append xp e) := by
  rw [addSysArgE_eval]
  obtain ⟨hT, hZ⟩ := addSysTP_end G L0 i j lib xp e b
  obtain ⟨-, hC, hO⟩ := addSysTP_params G L0 i j lib xp e
  rw [hT, hZ, hC, hO]
  cases b <;> rfl

private theorem addSysKargE_actual (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4) :
    (fun q => (addSysKargE G L0 i j lib q).eval (addSysTP G L0 i j lib xp e)) =
      G.kargs L0 i j (Fin.append xp e) := by
  rw [addSysKargE_eval]
  obtain ⟨hB, hC, hO⟩ := addSysTP_params G L0 i j lib xp e
  obtain ⟨hTl, hZl⟩ := addSysTP_end G L0 i j lib xp e G.lowLeft
  obtain ⟨hTh, hZh⟩ := addSysTP_end G L0 i j lib xp e (!G.lowLeft)
  obtain ⟨hTf, hZf⟩ := addSysTP_end G L0 i j lib xp e G.fwd
  unfold kargs
  rw [hB, hC, hO, hTl, hZl, hTh, hZh, hTf, hZf]
  cases G.lowLeft <;> cases G.fwd <;> rfl

private theorem addSysOutE_actual (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4) :
    (addSysOutE G L0 i j lib).eval (addSysTP G L0 i j lib xp e) =
      G.output L0 i j (Fin.append xp e) := by
  rw [addSysOutE_eval]
  obtain ⟨-, hC, hO⟩ := addSysTP_params G L0 i j lib xp e
  obtain ⟨hT, hZ⟩ := addSysTP_end G L0 i j lib xp e (!G.fwd)
  unfold output
  rw [hC, hO, hT, hZ]
  cases G.fwd <;> rfl

private theorem addSysRatioE_actual (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4) :
    (addSysRatioE G L0 i j lib).eval (addSysTP G L0 i j lib xp e) =
      G.outerVal L0 i j (Fin.append xp e) / G.actHi L0 i j (Fin.append xp e) := by
  rw [addSysRatioE_eval, addSysOuterE_eval, addSysActE_eval]
  obtain ⟨hB, hC, hO⟩ := addSysTP_params G L0 i j lib xp e
  obtain ⟨hTl, hZl⟩ := addSysTP_end G L0 i j lib xp e G.lowLeft
  obtain ⟨hTh, hZh⟩ := addSysTP_end G L0 i j lib xp e (!G.lowLeft)
  rw [hB, hC, hO, hTl, hZl, hTh, hZh]
  unfold outerVal actHi
  cases G.lowLeft <;> rfl

private theorem addSysRatioE_w_indep (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (addSysNA N + 1)) :
    (addSysRatioE G L0 i j lib).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        xp e bi bj lg v w') =
    (addSysRatioE G L0 i j lib).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        xp e bi bj lg v w) := by
  rw [addSysRatioE_eval, addSysRatioE_eval, addSysOuterE_eval, addSysOuterE_eval,
    addSysActE_eval, addSysActE_eval]
  simp [tgPt_p, tgPt_tie]

private theorem addSysKargE_w_indep (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (addSysNA N + 1)) (q : Fin (addSysNA N)) :
    (addSysKargE G L0 i j lib q).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        xp e bi bj lg v w') =
    (addSysKargE G L0 i j lib q).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        xp e bi bj lg v w) := by
  have h1 := congrFun (addSysKargE_eval G L0 i j lib
    (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
      xp e bi bj lg v w')) q
  have h2 := congrFun (addSysKargE_eval G L0 i j lib
    (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
      xp e bi bj lg v w)) q
  rw [h1, h2]
  simp [tgPt_p, tgPt_tie]

private theorem addSysOutE_w_indep (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (addSysNA N + 1)) :
    (addSysOutE G L0 i j lib).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        xp e bi bj lg v w') =
    (addSysOutE G L0 i j lib).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        xp e bi bj lg v w) := by
  rw [addSysOutE_eval, addSysOutE_eval]
  simp [tgPt_p, tgPt_tie]

private theorem addSysExt_inv (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (addSysNA N + 1))
    (h : tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
      xp e bi bj lg v w ∈ addSysExt G L0 i j lib) :
    tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
      xp e bi bj lg v w' ∈ addSysExt G L0 i j lib := by
  have hargL : (fun l => (addSysArgE G L0 i j lib G.lowLeft l).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        xp e bi bj lg v w')) = (fun l => (addSysArgE G L0 i j lib G.lowLeft l).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        xp e bi bj lg v w)) := by
    rw [addSysArgE_eval, addSysArgE_eval]
    simp [tgPt_p, tgPt_tie]
  have hargR : (fun l => (addSysArgE G L0 i j lib (!G.lowLeft) l).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        xp e bi bj lg v w')) = (fun l => (addSysArgE G L0 i j lib (!G.lowLeft) l).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        xp e bi bj lg v w)) := by
    rw [addSysArgE_eval, addSysArgE_eval]
    simp [tgPt_p, tgPt_tie]
  rcases h with ⟨hpre, hratio⟩
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [hargL] using hpre.1
    · simpa only [hargR] using hpre.2.1
    · simpa [tgPt_p] using hpre.2.2
  · rw [addSysRatioE_w_indep]
    exact hratio

private theorem addSysActual_ext (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4)
    (hx : Fin.append xp e ∈ G.base L0 i j) :
    addSysTP G L0 i j lib xp e ∈ addSysExt G L0 i j lib := by
  have hp : Fin.append xp e ∈ G.pre L0 i j := hx.1.1
  have hL : argL L0 i (Fin.append xp e) ∈ ball G.cL G.ρL := hp.2.1.1
  have hR : argR L0 j (Fin.append xp e) ∈ ball G.cR G.ρR := hp.2.2.1
  have hB : 0 < rdB L0 N.profiles.count N.factor.ordinaryCount (Fin.append xp e) := hp.2.2.2
  have harg : ∀ b, (fun l => (addSysArgE G L0 i j lib b l).eval
      (addSysTP G L0 i j lib xp e)) ∈ ball (G.addSysEndC b) (G.addSysEndρ b) := by
    intro b
    rw [addSysArg_actual]
    cases b
    · simpa [addSysEndC, addSysEndρ] using hR
    · simpa [addSysEndC, addSysEndρ] using hL
  have hcoord : 0 < (addSysTP G L0 i j lib xp e)
      (tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
        0 (addSysNA N) (lpIdxB L0 _ _)) := by
    simpa [addSysTP, tgPt_p, rdB] using hB
  have hratio : (fun _ : Fin 1 => (addSysRatioE G L0 i j lib).eval
      (addSysTP G L0 i j lib xp e)) ∈ ball (fun _ : Fin 1 => (1 : ℝ)) (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm,
      pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)]
    intro q
    fin_cases q
    have h := hx.1.2
    change |G.outerVal L0 i j (Fin.append xp e) /
      G.actHi L0 i j (Fin.append xp e) - 1| < 1 / 2 at h
    rw [← addSysRatioE_actual] at h
    simpa [Pi.sub_apply, Real.norm_eq_abs] using h
  refine ⟨?_, hratio⟩
  refine ⟨harg G.lowLeft, harg (!G.lowLeft), hcoord⟩

private def addSysPsiE (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    Fin (addSysNA N + 1) → TerminalExpression
      (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib) :=
  Fin.append (addSysKargE G L0 i j lib) (fun _ : Fin 1 => addSysOutE G L0 i j lib)

private def addSysGraphV (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4) :
    Space 0 :=
  fun q : Fin 0 => (q.elim0 : TerminalExpression
    (addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib)).eval
      (addSysTP G L0 i j lib xp e)

private def addSysGraphW (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4) :
    Space (addSysNA N + 1) :=
  fun q => (addSysPsiE G L0 i j lib q).eval
    (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
      xp e
      (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
        (Fin.append xp e)) (addSysGraphV G L0 i j lib xp e) 0)

private def addSysGraphPoint (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4) :
    Space (addSysDM (N := N) L0 i j) :=
  tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
    xp e
    (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
    (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
        (Fin.append xp e)) (addSysGraphV G L0 i j lib xp e) (addSysGraphW G L0 i j lib xp e)

private theorem addSysGraphBasePoint_eq (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4) :
    tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
      xp e
      (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
        (Fin.append xp e)) (addSysGraphV G L0 i j lib xp e) 0 =
    addSysTP G L0 i j lib xp e := by
  have hv : addSysGraphV G L0 i j lib xp e = (0 : Space 0) := Subsingleton.elim _ _
  rw [hv]
  rfl

private theorem addSysGraphPoint_eq (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4) :
    addSysGraphPoint G L0 i j lib xp e =
      tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        xp e
        (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
        (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
        (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
          (Fin.append xp e)) (addSysGraphV G L0 i j lib xp e)
        (addSysGraphW G L0 i j lib xp e) := rfl

private def addSysInput (lib : RetestablePrimitiveLibrary
    (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0) G.M.certificate)) :
    TGInput L0 i j (boxTie L0 i j true) 0 (addSysNA N)
      (lpι L0 N.profiles.count N.factor.ordinaryCount) (G.presentation L0 i j) := by
  let Qc : Fin 1 → PrimitiveCall (addSysDM (N := N) L0 i j) :=
    addSysCall (G := G) (L0 := L0) (i := i) (j := j) lib
  let ψE : Fin (addSysNA N + 1) → TerminalExpression Qc := addSysPsiE G L0 i j lib
  let T0 : TerminalExpression Qc :=
    .add (.coordinate (tgS2 L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
      0 (addSysNA N) (Fin.natAdd (addSysNA N) 0)))
      (.mul (.constant (-1)) (.primitive 0 []))
  refine {
    cc := 1
    Qc := Qc
    ExtB := univ
    ExtB_open := isOpen_univ
    Ext := addSysExt G L0 i j lib
    Ext_open := addSysExt_open G L0 i j lib
    Ext_sub := subset_univ _
    ψB := fun q => q.elim0
    ψE := ψE
    ψB_reg := fun _ _ q => q.elim0
    ψ_reg := fun z hz q => by
      refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · simp only [ψE, addSysPsiE, Fin.append_left]
        exact addSysKargE_reg G L0 i j lib hz q
      · simp only [ψE, addSysPsiE, Fin.append_right]
        exact addSysOutE_reg G L0 i j lib hz
    ψB_inv := fun _ _ _ _ _ _ _ _ _ q => q.elim0
    ψ_inv := fun xp e bi bj lg v w w' q => by
      refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · simp only [ψE, addSysPsiE, Fin.append_left]
        exact (addSysKargE_w_indep G L0 i j lib xp e bi bj lg v w w' q).symm
      · simp only [ψE, addSysPsiE, Fin.append_right]
        exact (addSysOutE_w_indep G L0 i j lib xp e bi bj lg v w w').symm
    ExtB_inv := fun _ _ _ _ _ _ _ _ _ _ => trivial
    Ext_inv := fun xp e bi bj lg v w w' h =>
      addSysExt_inv G L0 i j lib xp e bi bj lg v w w' h
    Adm := addSysAdm G L0 i j lib
    Adm_open := addSysAdm_open G L0 i j lib
    T0 := T0
    T0_reg := fun z hz hA => by
      refine ⟨trivial, ⟨trivial, ?_⟩⟩
      exact (addSysAdm_iff G L0 i j lib z).mp hA
    T0_eval := fun xp e bi bj lg v w _ _ => by
      simp only [T0, TerminalExpression.eval, tgPt_s2, independentJet]
      show _ + -1 * G.M.kernel.transfer (fun q =>
        tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
          xp e bi bj lg v w (addSysArgIdx (N := N) L0 i j q)) = _
      simp only [addSysArgIdx, tgPt_s2]
      rw [neg_one_mul, ← sub_eq_add_neg]
      rfl
    kernel_adm := fun xp e bi bj lg v w hA => by
      have h := (addSysAdm_iff G L0 i j lib _).mp hA
      simp only [addSysArgIdx, tgPt_s2] at h
      exact h
    mCount := Fintype.card (AddSysExtMI (N := N))
    m := fun q => addSysExtM G L0 i j lib ((Fintype.equivFin _).symm q)
    m_reg := fun z hz q => addSysExtM_reg G L0 i j lib hz _
    m_pos := fun z hz q => addSysExtM_pos G L0 i j lib hz _
    complete := fun zs b _ hlim hm => addSysExt_complete G L0 i j lib zs b hlim fun ι => by
      obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
      exact ⟨c, hc, fun n => by simpa using h n⟩
    aCount := Fintype.card (AddMI (N.profiles.count + 1) N.factor.ordinaryCount)
    am := fun q => addSysRoomM G L0 i j lib ((Fintype.equivFin _).symm q)
    am_reg := fun z _ q => addSysRoomM_reg G L0 i j lib z _
    am_pos := fun z hz q => hz _
    am_complete := fun zs b hzs hlim hm => addSysAdm_complete G L0 i j lib zs b hzs hlim
      (fun ι => by
        obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
        exact ⟨c, hc, fun n => by simpa using h n⟩)
    base_charts := fun x hx => by
      have hchart := hx.1.1.1.1
      change x ∈ chartSet L0 N.profiles.count N.factor.ordinaryCount i j at hchart
      rcases hchart with ⟨hL, hR⟩
      have hpos := hx.1.1.1.2
      refine ⟨hL, hR, fun t => ?_⟩
      fin_cases t
      · simp only [boxTie, stageRange]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, if_true, mem_Ioi]
        simpa [tgTie_val, rdClockL, tgBI] using hpos.1
      · simp [boxTie, stageRange]
      · simp only [boxTie, stageRange]
        simp only [Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          if_true, mem_Ioi]
        simpa [tgTie_val, rdClockR, tgBJ] using hpos.2
      · simp [boxTie, stageRange]
    act_ext := fun xp e hx => by
      change tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
        xp e (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
        (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
        (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
          (Fin.append xp e)) (addSysGraphV G L0 i j lib xp e) 0 ∈ addSysExt G L0 i j lib
      rw [addSysGraphBasePoint_eq]
      exact addSysActual_ext G L0 i j lib xp e hx
    act_adm := fun xp e hx => by
      rw [addSysAdm_iff]
      change (fun q => addSysGraphPoint G L0 i j lib xp e (addSysArgIdx (N := N) L0 i j q)) ∈ G.M.domain
      have hargs : (fun q => addSysGraphPoint G L0 i j lib xp e
        (addSysArgIdx (N := N) L0 i j q)) = G.kargs L0 i j (Fin.append xp e) := by
        funext q
        change (addSysGraphPoint G L0 i j lib xp e) (addSysArgIdx (N := N) L0 i j q) = _
        rw [addSysGraphPoint, addSysArgIdx, tgPt_s2]
        simp only [addSysGraphW, addSysPsiE, Fin.append_left]
        rw [addSysGraphBasePoint_eq]
        exact congrFun (addSysKargE_actual G L0 i j lib xp e) q
      rw [hargs]
      exact hx.2
    arg_id := fun xp e hx q => by
      simp only [ψE, addSysPsiE, Fin.append_left]
      change (addSysKargE G L0 i j lib q).eval
        (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
          xp e
          (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
            (Fin.append xp e)) (addSysGraphV G L0 i j lib xp e) 0) = _
      rw [addSysGraphBasePoint_eq]
      exact congrFun (addSysKargE_actual G L0 i j lib xp e) q
    out_id := fun xp e hx => by
      simp only [ψE, addSysPsiE, Fin.append_right]
      change (addSysOutE G L0 i j lib).eval
        (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (addSysNA N)
          xp e
          (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
            (Fin.append xp e)) (addSysGraphV G L0 i j lib xp e) 0) = _
      rw [addSysGraphBasePoint_eq]
      exact addSysOutE_actual G L0 i j lib xp e
  }

end NzAddData

/- Proof sketch (template: SimpleZero/MixSys.lean, MixInput.lean, MixTerminal.lean — the same
`tgSystem L0 i j (boxTie L0 i j true) 0 NA (lpι …) (input)` with `NA = addDim (n+1) k`, one call
`⟨NA, G.M.admitted lib, slots tgS2 … (Fin.castAdd 1 q)⟩`). Expressions, with `lg_e`, `z_e` the
logarithmic tie coordinates of end `e` (true = left), `B, C_j, O_l` the field-block coordinates and
`argE e` exactly as `MixData.argE`: operations on the ball of end `e` (`opOn` with centre/radius
`cL, ρL` or `cR, ρR`, double ball in `Fm.dom`) of `σ·base`, `shift^c` (c = λ, r_j), `log ∘ shift`,
`rest`, `lin`; `act_e = B·opσbase·(exp(λ lg_e)·opShift^λ)`, `γ_e = σ·B·exp(λ lg_e)·opRest·λ⁻¹`,
`Y_e,j = C_j·exp(r_j lg_e)·opShift^{r_j}`, `Q = act_h + γ_ℓ(λ(lg_h - lg_ℓ) + λ(opLog_h - opLog_ℓ))`
(ℓ = G.lowLeft end, h the other), `δ = γ_ℓ·(act_ℓ)⁻¹`, amplitudes `lastCases δ (if r_j/λ < 0 then
Y_ℓ,j else Y_h,j·opPow_{r_j/λ}(Q·(act_h)⁻¹))` with `opPow_c` = `y ↦ (y 0)^c` on the ball of
centre 1, radius 1/2; input `opLin(argE G.fwd)`, ordinary block coordinates; output
`opLin(argE !G.fwd)`; kernel row `out - primitive`. Their evaluations are `NzAddData.kargs`,
`output` (`nzKargs` unfolds literally; `div_eq_mul_inv`). Ext = both `argE` in their radius-ρ balls
∧ `0 < B` ∧ `|Q/act_h - 1| < 1/2` (margins `ballM` ×3 and the coordinate `B`; regularity of `inv`
from `σ·base > 0` on the balls and `B > 0`); Adm = all room margins `AddRoom.margin` as affine
expressions in the kernel slots (`AddRoom.mem_domain_iff`). Actual points: as `mxAct_*`
(`tgPt_tie`, `boxTie_lgv`, `tgPt_p`); `base_charts` and `act_ext` from `G.base ⊆ G.pre ∩ ratioSet`. -/
/-- Every damped additive letter with a library has a finite expression system. -/
theorem NzAddData.exists_system {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0}
    (G : NzAddData Fm hlam) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count)
    (lib : RetestablePrimitiveLibrary (.additiveA (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0)
      G.M.certificate)) :
    Nonempty (TerminalLetterSystem (G.presentation L0 i j)) := by
  exact ⟨tgSystem L0 i j (boxTie L0 i j true) 0 (addSysNA N)
    (lpι L0 N.profiles.count N.factor.ordinaryCount) (NzAddData.addSysInput G L0 i j lib)⟩

end Hilbert16.BoxKernels
