import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Pending.LetterSystem
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.BoxKernels.SimpleZero.MixTerminal
import Hilbert16.BoxKernels.SimpleZero.Ops
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.BoxKernels.StableRoom.Pending.WorkingRoom
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.BoxKernels.Ties.TieLetter
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LitSystem
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableKernel
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.TerminalModels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace NzStData

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0}
variable (G : NzStData Fm hlam) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
  (i j : Fin L0.count)
variable (lib : RetestablePrimitiveLibrary
  (.stable (nzStableSpec Fm hlam G.rev G.C) G.M.certificate))

private abbrev stDM : ℕ :=
  tgDim L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)

private def stAdmitted : AdmittedPrimitive (StDim N + 1 + 1) where
  kernel := G.M.kernel
  model := .stable (nzStableSpec Fm hlam G.rev G.C) G.M.certificate
  library := lib
  state_room := G.M.stateRoom
  working_room := G.M.workingRoom_bounds

private def stArgIdx (q : Fin (StDim N + 1 + 1)) : Fin (stDM (N := N) L0 i j) :=
  tgS2 L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
    (Fin.castAdd 1 q)

private def stOutIdx : Fin (stDM (N := N) L0 i j) :=
  tgS2 L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
    (Fin.natAdd (StDim N + 1 + 1) 0)

private def stQ : Fin 1 → PrimitiveCall (stDM (N := N) L0 i j) :=
  fun _ => ⟨StDim N + 1 + 1, stAdmitted G lib,
    ⟨stArgIdx (N := N) L0 i j, fun q q' h => by
      simpa [stArgIdx, tgS2, Fin.ext_iff] using h⟩⟩

private def stEndT (e : Bool) : Fin 4 := if e then 0 else 2
private def stEndZ (e : Bool) : Fin 4 := if e then 1 else 3

private def stIxP (s : Fin (lpDim L0 N.profiles.count N.factor.ordinaryCount)) :
    Fin (stDM (N := N) L0 i j) :=
  tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1) s

private def stIxB : Fin (stDM (N := N) L0 i j) :=
  stIxP L0 i j (lpIdxB L0 N.profiles.count N.factor.ordinaryCount)

private def stIxC (jj : Fin N.profiles.count) : Fin (stDM (N := N) L0 i j) :=
  stIxP L0 i j (lpIdxC L0 N.profiles.count N.factor.ordinaryCount jj)

private def stIxO (l : Fin N.factor.ordinaryCount) : Fin (stDM (N := N) L0 i j) :=
  stIxP L0 i j (lpIdxO L0 N.profiles.count N.factor.ordinaryCount l)

private def stIxTie (t : Fin 4) : Fin (stDM (N := N) L0 i j) :=
  tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1) t

private def stEndC (e : Bool) : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  if e then G.cL else G.cR

private def stEndρ (e : Bool) : ℝ := if e then G.ρL else G.ρR

private theorem stEndρ_pos (e : Bool) : 0 < G.stEndρ e := by
  unfold stEndρ
  cases e
  · exact G.ρR_pos
  · exact G.ρL_pos

private theorem stEndBall (e : Bool) :
    ball (G.stEndC e) (2 * G.stEndρ e) ⊆ Fm.dom := by
  unfold stEndC stEndρ
  cases e
  · exact G.ballR
  · exact G.ballL

private def stBaseOp (e : Bool) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn (fun w => G.σ * Fm.base w)
    (fun w hw => analyticAt_const.mul (Fm.base_analytic w hw))
    (G.stEndC e) (G.stEndρ e) (G.stEndρ_pos e) (G.stEndBall e)

private def stShiftOp (e : Bool) (c : ℝ) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn (fun w => Fm.shift w ^ c)
    (fun w hw => AnalyticAt.comp (g := fun x : ℝ => Real.rpow x c) (f := Fm.shift)
      (rpow_analyticAt_of_pos (Fm.shift_pos w hw) c) (Fm.shift_analytic w hw))
    (G.stEndC e) (G.stEndρ e) (G.stEndρ_pos e) (G.stEndBall e)

private def stRestOp (e : Bool) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn Fm.rest Fm.rest_analytic (G.stEndC e) (G.stEndρ e) (G.stEndρ_pos e) (G.stEndBall e)

private def stLogShiftOp (e : Bool) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn (fun w => Real.log (Fm.shift w))
    (fun w hw => (analyticAt_log (Fm.shift_pos w hw)).comp (Fm.shift_analytic w hw))
    (G.stEndC e) (G.stEndρ e) (G.stEndρ_pos e) (G.stEndBall e)

private def stLinOp (e : Bool) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn Fm.lin Fm.lin_analytic (G.stEndC e) (G.stEndρ e) (G.stEndρ_pos e) (G.stEndBall e)

private theorem st_pos_of_unit_ball {y : Space 1}
    (hy : y ∈ ball (fun _ : Fin 1 => (1 : ℝ)) 1) : 0 < y 0 := by
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)] at hy
  have h := hy 0
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h
  rw [abs_lt] at h
  linarith

private def stPowOp (c : ℝ) : BoundedAnalyticOperation 1 :=
  opOn (fun y => y 0 ^ c)
    (fun y hy => AnalyticAt.comp (g := fun t : ℝ => Real.rpow t c)
      (f := fun y : Space 1 => y 0)
      (rpow_analyticAt_of_pos (by change 0 < y 0 at hy; exact hy) c)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt y))
    (fun _ : Fin 1 => 1) (1 / 2) (by norm_num)
    (by
      intro y hy
      have hy' : y ∈ ball (fun _ : Fin 1 => (1 : ℝ)) 1 := by simpa using hy
      exact st_pos_of_unit_ball hy')

private def stArgE (e : Bool) : Fin (N.factor.ordinaryCount + N.profiles.count + 1) →
    TerminalExpression (stQ G L0 i j lib) :=
  Fin.append
    (Fin.append (fun l => .coordinate (stIxO L0 i j l))
      (fun jj => .mul (.coordinate (stIxC L0 i j jj))
        (.affineExponential 0 (supp1 (stIxTie L0 i j (stEndT e)) (N.profiles.clockPower jj : ℝ)))))
    (fun _ : Fin 1 => .coordinate (stIxTie L0 i j (stEndZ e)))

private theorem stArgE_eval (e : Bool) (z : Space (stDM (N := N) L0 i j)) :
    (fun l => (stArgE G L0 i j lib e l).eval z) =
      zArgLg N (fun jj => z (stIxC L0 i j jj)) (fun l => z (stIxO L0 i j l))
        (z (stIxTie L0 i j (stEndT e))) (z (stIxTie L0 i j (stEndZ e))) := by
  funext idx
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
    · simp only [stArgE, zArgLg, mkArg, Fin.append_left, TerminalExpression.eval, stIxO]
    · simp only [stArgE, zArgLg, mkArg, Fin.append_left, Fin.append_right,
        TerminalExpression.eval, supp1_sum, zero_add, stIxC, stIxTie]
  · simp only [stArgE, zArgLg, mkArg, Fin.append_right, TerminalExpression.eval, stIxTie]

private theorem stArgE_reg (e : Bool) (z : Space (stDM (N := N) L0 i j)) (l) :
    (stArgE G L0 i j lib e l).RegularAt z := by
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
    · simp only [stArgE, Fin.append_left]; trivial
    · simp only [stArgE, Fin.append_left, Fin.append_right]; exact ⟨trivial, trivial⟩
  · simp only [stArgE, Fin.append_right]; trivial

private def stActE (e : Bool) : TerminalExpression (stQ G L0 i j lib) :=
  .mul (.mul (.coordinate (stIxB L0 i j))
      (.analytic _ (G.stBaseOp e) (stArgE G L0 i j lib e)))
    (.mul (.affineExponential 0 (supp1 (stIxTie L0 i j (stEndT e)) (N.clockPower : ℝ)))
      (.analytic _ (G.stShiftOp e (N.clockPower : ℝ)) (stArgE G L0 i j lib e)))

private def stGamE (e : Bool) : TerminalExpression (stQ G L0 i j lib) :=
  .mul (.constant (G.σ * (N.clockPower : ℝ)⁻¹))
    (.mul (.coordinate (stIxB L0 i j))
      (.mul (.affineExponential 0 (supp1 (stIxTie L0 i j (stEndT e)) (N.clockPower : ℝ)))
        (.analytic _ (G.stRestOp e) (stArgE G L0 i j lib e))))

private def stYE (e : Bool) (jj : Fin N.profiles.count) :
    TerminalExpression (stQ G L0 i j lib) :=
  .mul (.mul (.coordinate (stIxC L0 i j jj))
      (.affineExponential 0 (supp1 (stIxTie L0 i j (stEndT e)) (N.profiles.clockPower jj : ℝ))))
    (.analytic _ (G.stShiftOp e (N.profiles.clockPower jj : ℝ)) (stArgE G L0 i j lib e))

private def stLogShE (e : Bool) : TerminalExpression (stQ G L0 i j lib) :=
  .analytic _ (G.stLogShiftOp e) (stArgE G L0 i j lib e)

private def stOuterE : TerminalExpression (stQ G L0 i j lib) :=
  .add (stActE G L0 i j lib (!G.lowLeft))
    (.mul (stGamE G L0 i j lib G.lowLeft)
      (.add
        (.mul (.constant (N.clockPower : ℝ))
          (.add (.coordinate (stIxTie L0 i j (stEndT (!G.lowLeft))))
            (.mul (.constant (-1)) (.coordinate (stIxTie L0 i j (stEndT G.lowLeft))))))
        (.mul (.constant (N.clockPower : ℝ))
          (.add (stLogShE G L0 i j lib (!G.lowLeft))
            (.mul (.constant (-1)) (stLogShE G L0 i j lib G.lowLeft))))))

private def stDeltaE : TerminalExpression (stQ G L0 i j lib) :=
  .mul (stGamE G L0 i j lib G.lowLeft) (.inv (stActE G L0 i j lib G.lowLeft))

private def stRatioE : TerminalExpression (stQ G L0 i j lib) :=
  .mul (stOuterE G L0 i j lib) (.inv (stActE G L0 i j lib (!G.lowLeft)))

private def stChiE (jj : Fin N.profiles.count) : TerminalExpression (stQ G L0 i j lib) :=
  if (N.profiles.clockPower jj / N.clockPower : ℚ) < 0 then
    stYE G L0 i j lib G.lowLeft jj
  else
    .mul (stYE G L0 i j lib (!G.lowLeft) jj)
      (.analytic _ (stPowOp (N.profiles.clockPower jj / N.clockPower : ℝ))
        (fun _ : Fin 1 => stRatioE G L0 i j lib))

private def stSlowAmpE : Fin (N.profiles.count + 1) → TerminalExpression (stQ G L0 i j lib) :=
  Fin.lastCases (stDeltaE G L0 i j lib) (stChiE G L0 i j lib)

private def stLinE (e : Bool) : TerminalExpression (stQ G L0 i j lib) :=
  .analytic _ (G.stLinOp e) (stArgE G L0 i j lib e)

private def stInputE : TerminalExpression (stQ G L0 i j lib) :=
  stLinE G L0 i j lib G.fwd

private def stOutE : TerminalExpression (stQ G L0 i j lib) :=
  stLinE G L0 i j lib (!G.fwd)

private def stSE : TerminalExpression (stQ G L0 i j lib) :=
  .add (stOuterE G L0 i j lib) (.mul (.constant (-1)) (stActE G L0 i j lib G.lowLeft))

private def stME : TerminalExpression (stQ G L0 i j lib) :=
  .mul (stSE G L0 i j lib) (.inv (stActE G L0 i j lib G.lowLeft))

private def stParamE (l : Fin N.factor.ordinaryCount) :
    TerminalExpression (stQ G L0 i j lib) :=
  .coordinate (stIxO L0 i j l)

private def stTailE : Fin 2 → TerminalExpression (stQ G L0 i j lib)
  | 0 => stDeltaE G L0 i j lib
  | 1 => stME G L0 i j lib

/-- Stable parameters `(ω, χ, δ, S / q)`. -/
private def stEtaE : Fin (StDim N) → TerminalExpression (stQ G L0 i j lib) :=
  Fin.append (Fin.append (stParamE G L0 i j lib) (stSlowAmpE G L0 i j lib)) (stTailE G L0 i j lib)

/-- Kernel slots `Fin.snoc (Fin.cons S η) v`. -/
private def stKargE : Fin (StDim N + 1 + 1) → TerminalExpression (stQ G L0 i j lib) :=
  Fin.snoc (Fin.cons (stSE G L0 i j lib) (stEtaE G L0 i j lib)) (stInputE G L0 i j lib)

private theorem stActE_eval (e : Bool) (z : Space (stDM (N := N) L0 i j)) :
    (stActE G L0 i j lib e).eval z =
      nzAct Fm G.σ (z (stIxB L0 i j)) (fun jj => z (stIxC L0 i j jj))
        (fun l => z (stIxO L0 i j l)) (z (stIxTie L0 i j (stEndT e)))
        (z (stIxTie L0 i j (stEndZ e))) := by
  simp [stActE, stBaseOp, stShiftOp, stArgE_eval, opOn, TerminalExpression.eval, supp1_sum,
    zArgLg, mkArg, stEndC, stEndρ, stEndρ_pos, stEndBall, nzAct, stIxB, stIxC, stIxO,
    stIxTie, stIxP]

private theorem stGamE_eval (e : Bool) (z : Space (stDM (N := N) L0 i j)) :
    (stGamE G L0 i j lib e).eval z =
      nzGam Fm G.σ (z (stIxB L0 i j)) (fun jj => z (stIxC L0 i j jj))
        (fun l => z (stIxO L0 i j l)) (z (stIxTie L0 i j (stEndT e)))
        (z (stIxTie L0 i j (stEndZ e))) := by
  simp [stGamE, stRestOp, stArgE_eval, opOn, TerminalExpression.eval, supp1_sum, zArgLg, mkArg,
    stEndC, stEndρ, stEndρ_pos, stEndBall, nzGam, stIxB, stIxC, stIxO, stIxTie, stIxP]
  have hl : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hlam
  field_simp
  <;> ring

private theorem stYE_eval (e : Bool) (jj : Fin N.profiles.count)
    (z : Space (stDM (N := N) L0 i j)) :
    (stYE G L0 i j lib e jj).eval z =
      nzY Fm (fun jj0 => z (stIxC L0 i j jj0)) (fun l => z (stIxO L0 i j l))
        (z (stIxTie L0 i j (stEndT e))) (z (stIxTie L0 i j (stEndZ e))) jj := by
  simp [stYE, stShiftOp, stArgE_eval, opOn, TerminalExpression.eval, supp1_sum, zArgLg, mkArg,
    stEndC, stEndρ, stEndρ_pos, stEndBall, nzY, stIxC, stIxO, stIxTie, stIxP]

private theorem stLogShE_eval (e : Bool) (z : Space (stDM (N := N) L0 i j)) :
    (stLogShE G L0 i j lib e).eval z =
      nzLogSh Fm (fun jj => z (stIxC L0 i j jj)) (fun l => z (stIxO L0 i j l))
        (z (stIxTie L0 i j (stEndT e))) (z (stIxTie L0 i j (stEndZ e))) := by
  simp [stLogShE, stLogShiftOp, stArgE_eval, opOn, TerminalExpression.eval, supp1_sum, zArgLg,
    mkArg, stEndC, stEndρ, stEndρ_pos, stEndBall, nzLogSh, stIxC, stIxO, stIxTie, stIxP]

private theorem stOuterE_eval (z : Space (stDM (N := N) L0 i j)) :
    (stOuterE G L0 i j lib).eval z =
      nzOuter Fm G.σ (z (stIxB L0 i j)) (fun jj => z (stIxC L0 i j jj))
        (fun l => z (stIxO L0 i j l))
        (z (stIxTie L0 i j (stEndT G.lowLeft))) (z (stIxTie L0 i j (stEndZ G.lowLeft)))
        (z (stIxTie L0 i j (stEndT (!G.lowLeft))))
        (z (stIxTie L0 i j (stEndZ (!G.lowLeft)))) := by
  simp only [stOuterE, TerminalExpression.eval, stActE_eval, stGamE_eval, stLogShE_eval]
  unfold nzOuter
  ring

private theorem stDeltaE_eval (z : Space (stDM (N := N) L0 i j)) :
    (stDeltaE G L0 i j lib).eval z =
      nzGam Fm G.σ (z (stIxB L0 i j)) (fun jj => z (stIxC L0 i j jj))
        (fun l => z (stIxO L0 i j l))
        (z (stIxTie L0 i j (stEndT G.lowLeft))) (z (stIxTie L0 i j (stEndZ G.lowLeft))) /
      nzAct Fm G.σ (z (stIxB L0 i j)) (fun jj => z (stIxC L0 i j jj))
        (fun l => z (stIxO L0 i j l))
        (z (stIxTie L0 i j (stEndT G.lowLeft))) (z (stIxTie L0 i j (stEndZ G.lowLeft))) := by
  simp [stDeltaE, stGamE_eval, stActE_eval, TerminalExpression.eval, div_eq_mul_inv]

private theorem stRatioE_eval (z : Space (stDM (N := N) L0 i j)) :
    (stRatioE G L0 i j lib).eval z =
      (stOuterE G L0 i j lib).eval z / (stActE G L0 i j lib (!G.lowLeft)).eval z := by
  simp [stRatioE, TerminalExpression.eval, div_eq_mul_inv]

private theorem stSlowAmpE_eval (z : Space (stDM (N := N) L0 i j)) :
    (fun jj => (stSlowAmpE G L0 i j lib jj).eval z) =
      nzAmp Fm G.σ (z (stIxB L0 i j)) (fun jj => z (stIxC L0 i j jj))
        (fun l => z (stIxO L0 i j l))
        (z (stIxTie L0 i j (stEndT G.lowLeft))) (z (stIxTie L0 i j (stEndZ G.lowLeft)))
        (z (stIxTie L0 i j (stEndT (!G.lowLeft))))
        (z (stIxTie L0 i j (stEndZ (!G.lowLeft)))) := by
  funext jj
  refine Fin.lastCases ?_ (fun j0 => ?_) jj
  · simp only [stSlowAmpE, Fin.lastCases_last, Fin.snoc_last, TerminalExpression.eval, nzAmp]
    exact stDeltaE_eval G L0 i j lib z
  · simp only [stSlowAmpE, Fin.lastCases_castSucc, Fin.snoc_castSucc, nzAmp]
    rw [stChiE]
    split_ifs
    · exact stYE_eval G L0 i j lib G.lowLeft j0 z
    · change (stYE G L0 i j lib (!G.lowLeft) j0).eval z *
          (stPowOp (N.profiles.clockPower j0 / N.clockPower : ℝ)).value
            (fun _ : Fin 1 => (stRatioE G L0 i j lib).eval z) = _
      rw [stYE_eval, stRatioE_eval, stOuterE_eval, stActE_eval]
      simp [stPowOp, opOn, TerminalExpression.eval, div_eq_mul_inv]

private theorem stLinE_eval (e : Bool) (z : Space (stDM (N := N) L0 i j)) :
    (stLinE G L0 i j lib e).eval z =
      Fm.lin (zArgLg N (fun jj => z (stIxC L0 i j jj)) (fun l => z (stIxO L0 i j l))
        (z (stIxTie L0 i j (stEndT e))) (z (stIxTie L0 i j (stEndZ e)))) := by
  simp [stLinE, stLinOp, stArgE_eval, opOn, TerminalExpression.eval, zArgLg, mkArg, stEndC,
    stEndρ, stEndρ_pos, stEndBall, stIxC, stIxO, stIxTie, stIxP]

private theorem stSE_eval (z : Space (stDM (N := N) L0 i j)) :
    (stSE G L0 i j lib).eval z =
      (stOuterE G L0 i j lib).eval z - (stActE G L0 i j lib G.lowLeft).eval z := by
  simp [stSE, TerminalExpression.eval, sub_eq_add_neg]

private theorem stME_eval (z : Space (stDM (N := N) L0 i j)) :
    (stME G L0 i j lib).eval z =
      ((stOuterE G L0 i j lib).eval z - (stActE G L0 i j lib G.lowLeft).eval z) /
        (stActE G L0 i j lib G.lowLeft).eval z := by
  simp [stME, stSE_eval, TerminalExpression.eval, div_eq_mul_inv]

private theorem st_stPoint_eq {m : ℕ} (q v : ℝ) (η : Space m) :
    stPoint q v η = Fin.snoc (Fin.cons q η) v := by
  apply (stableLayout m).injective
  rw [stPoint_layout]
  have happly (x : Space (m + 1 + 1)) :
      stableLayout m x = (Fin.init x 0, x (Fin.last _), Fin.tail (Fin.init x)) := by
    rfl
  rw [happly]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Fin.init_snoc]
  · simp
  · simp [Fin.init_snoc, Fin.tail_cons]

private theorem stKargE_eval (z : Space (stDM (N := N) L0 i j)) :
    (fun q => (stKargE G L0 i j lib q).eval z) =
      stKargs Fm G.σ (z (stIxB L0 i j)) (fun jj => z (stIxC L0 i j jj))
        (fun l => z (stIxO L0 i j l))
        (z (stIxTie L0 i j (stEndT G.lowLeft))) (z (stIxTie L0 i j (stEndZ G.lowLeft)))
        (z (stIxTie L0 i j (stEndT (!G.lowLeft))))
        (z (stIxTie L0 i j (stEndZ (!G.lowLeft))))
        (z (stIxTie L0 i j (stEndT G.fwd))) (z (stIxTie L0 i j (stEndZ G.fwd))) := by
  set Bz := z (stIxB L0 i j)
  set Cz := fun jj => z (stIxC L0 i j jj)
  set Oz := fun l => z (stIxO L0 i j l)
  set lgl := z (stIxTie L0 i j (stEndT G.lowLeft))
  set zl := z (stIxTie L0 i j (stEndZ G.lowLeft))
  set lgh := z (stIxTie L0 i j (stEndT (!G.lowLeft)))
  set zh := z (stIxTie L0 i j (stEndZ (!G.lowLeft)))
  set lgf := z (stIxTie L0 i j (stEndT G.fwd))
  set zf := z (stIxTie L0 i j (stEndZ G.fwd))
  have hActL := stActE_eval G L0 i j lib G.lowLeft z
  have hActH := stActE_eval G L0 i j lib (!G.lowLeft) z
  have hOut := stOuterE_eval G L0 i j lib z
  have hDel := stDeltaE_eval G L0 i j lib z
  have hAmp := stSlowAmpE_eval G L0 i j lib z
  have hIn := stLinE_eval G L0 i j lib G.fwd z
  have hSE := stSE_eval G L0 i j lib z
  have hME := stME_eval G L0 i j lib z
  rw [stKargs, stOfAdd, nzKargs, st_stPoint_eq]
  obtain ⟨hq, hQ, hδ, hχ, hv, hω⟩ := addPoint_blocks
    (nzAct Fm G.σ Bz Cz Oz lgl zl) (nzOuter Fm G.σ Bz Cz Oz lgl zl lgh zh)
    (nzGam Fm G.σ Bz Cz Oz lgl zl / nzAct Fm G.σ Bz Cz Oz lgl zl)
    (nzAmp Fm G.σ Bz Cz Oz lgl zl lgh zh) (Fm.lin (zArgLg N Cz Oz lgf zf)) Oz
  simp only [hq, hQ, hδ, hχ, hv, hω]
  rw [div_eq_mul_inv]
  funext q
  refine Fin.lastCases ?_ (fun q => ?_) q
  · simp only [stKargE, Fin.snoc_last, stInputE]
    exact hIn
  · refine Fin.cases ?_ (fun q => ?_) q
    · simp only [stKargE, Fin.snoc_castSucc, Fin.cons_zero]
      rw [hSE, hOut, hActL]
    · simp only [stKargE, Fin.snoc_castSucc, Fin.cons_succ]
      refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · refine Fin.addCases (fun l => ?_) (fun jj => ?_) q
        · simp only [stEtaE, Fin.append_left, stParamE, TerminalExpression.eval, slowActionParameter]
          rfl
        · simp only [stEtaE, Fin.append_left, Fin.append_right, slowActionParameter]
          exact congrFun hAmp jj
      · fin_cases q
        · simp only [stEtaE, Fin.append_right, stTailE, slowActionParameter]
          exact hDel
        · simp only [stEtaE, Fin.append_right, stTailE, slowActionParameter]
          rw [hME, hOut, hActL, div_eq_mul_inv]
          simp [Matrix.cons_val_one, Matrix.cons_val_zero]

private theorem stOutE_eval (z : Space (stDM (N := N) L0 i j)) :
    (stOutE G L0 i j lib).eval z =
      Fm.lin (zArgLg N (fun jj => z (stIxC L0 i j jj)) (fun l => z (stIxO L0 i j l))
        (z (stIxTie L0 i j (stEndT (!G.fwd)))) (z (stIxTie L0 i j (stEndZ (!G.fwd))))) := by
  simp [stOutE, stLinE_eval]

private theorem stAct_reg {z : Space (stDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (stArgE G L0 i j lib e l).eval z) ∈ ball (G.stEndC e) (G.stEndρ e)) :
    (stActE G L0 i j lib e).RegularAt z := by
  have hA : ∀ l, (stArgE G L0 i j lib e l).RegularAt z := fun l => stArgE_reg G L0 i j lib e z l
  have hbase : (fun l => (stArgE G L0 i j lib e l).eval z) ∈
      ball (stBaseOp G e).center (stBaseOp G e).radius := by
    simpa [stBaseOp, opOn] using he
  have hshift : (fun l => (stArgE G L0 i j lib e l).eval z) ∈
      ball (stShiftOp G e (N.clockPower : ℝ)).center (stShiftOp G e (N.clockPower : ℝ)).radius := by
    simpa [stShiftOp, opOn] using he
  simp only [stActE, TerminalExpression.RegularAt]
  exact ⟨⟨trivial, ⟨hA, hbase⟩⟩, ⟨trivial, ⟨hA, hshift⟩⟩⟩

private theorem stGam_reg {z : Space (stDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (stArgE G L0 i j lib e l).eval z) ∈ ball (G.stEndC e) (G.stEndρ e)) :
    (stGamE G L0 i j lib e).RegularAt z := by
  have hA : ∀ l, (stArgE G L0 i j lib e l).RegularAt z := fun l => stArgE_reg G L0 i j lib e z l
  have hrest : (fun l => (stArgE G L0 i j lib e l).eval z) ∈
      ball (stRestOp G e).center (stRestOp G e).radius := by
    simpa [stRestOp, opOn] using he
  simp only [stGamE, TerminalExpression.RegularAt]
  exact ⟨trivial, ⟨trivial, ⟨trivial, ⟨hA, hrest⟩⟩⟩⟩

private theorem stYE_reg {z : Space (stDM (N := N) L0 i j)} {e : Bool}
    (jj : Fin N.profiles.count)
    (he : (fun l => (stArgE G L0 i j lib e l).eval z) ∈ ball (G.stEndC e) (G.stEndρ e)) :
    (stYE G L0 i j lib e jj).RegularAt z := by
  have hA : ∀ l, (stArgE G L0 i j lib e l).RegularAt z := fun l => stArgE_reg G L0 i j lib e z l
  have hshift : (fun l => (stArgE G L0 i j lib e l).eval z) ∈
      ball (stShiftOp G e (N.profiles.clockPower jj : ℝ)).center
        (stShiftOp G e (N.profiles.clockPower jj : ℝ)).radius := by
    simpa [stShiftOp, opOn] using he
  simp only [stYE, TerminalExpression.RegularAt]
  exact ⟨⟨trivial, trivial⟩, ⟨hA, hshift⟩⟩

private theorem stLogSh_reg {z : Space (stDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (stArgE G L0 i j lib e l).eval z) ∈ ball (G.stEndC e) (G.stEndρ e)) :
    (stLogShE G L0 i j lib e).RegularAt z := by
  have hA : ∀ l, (stArgE G L0 i j lib e l).RegularAt z := fun l => stArgE_reg G L0 i j lib e z l
  have hlog : (fun l => (stArgE G L0 i j lib e l).eval z) ∈
      ball (stLogShiftOp G e).center (stLogShiftOp G e).radius := by
    simpa [stLogShiftOp, opOn] using he
  simp only [stLogShE, TerminalExpression.RegularAt]
  exact ⟨hA, hlog⟩

private theorem stLin_reg {z : Space (stDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (stArgE G L0 i j lib e l).eval z) ∈ ball (G.stEndC e) (G.stEndρ e)) :
    (stLinE G L0 i j lib e).RegularAt z := by
  have hA : ∀ l, (stArgE G L0 i j lib e l).RegularAt z := fun l => stArgE_reg G L0 i j lib e z l
  have hlin : (fun l => (stArgE G L0 i j lib e l).eval z) ∈
      ball (stLinOp G e).center (stLinOp G e).radius := by
    simpa [stLinOp, opOn] using he
  simp only [stLinE, TerminalExpression.RegularAt]
  exact ⟨hA, hlin⟩

private theorem stAct_pos {z : Space (stDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (stArgE G L0 i j lib e l).eval z) ∈ ball (G.stEndC e) (G.stEndρ e))
    (hB : 0 < z (stIxB L0 i j)) : 0 < (stActE G L0 i j lib e).eval z := by
  rw [stActE_eval]
  have he' : (fun l => (stArgE G L0 i j lib e l).eval z) ∈ ball (G.stEndC e) (2 * G.stEndρ e) :=
    ball_subset_ball (by linarith [G.stEndρ_pos e]) he
  have harg := stArgE_eval G L0 i j lib e z
  have he'' : zArgLg N (fun jj => z (stIxC L0 i j jj)) (fun l => z (stIxO L0 i j l))
      (z (stIxTie L0 i j (stEndT e))) (z (stIxTie L0 i j (stEndZ e))) ∈
      ball (G.stEndC e) (2 * G.stEndρ e) := by
    rw [← harg]
    exact he'
  have hd := G.stEndBall e he''
  have hs : 0 < G.σ * Fm.base (zArgLg N (fun jj => z (stIxC L0 i j jj))
      (fun l => z (stIxO L0 i j l)) (z (stIxTie L0 i j (stEndT e)))
      (z (stIxTie L0 i j (stEndZ e)))) := by
    cases e
    · simpa [stEndC, stEndρ] using G.sign_R _ he''
    · simpa [stEndC, stEndρ] using G.sign_L _ he''
  have hshift := Fm.shift_pos _ hd
  exact mul_pos (mul_pos hB hs) (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hshift _))

private theorem stOuter_reg {z : Space (stDM (N := N) L0 i j)}
    (hl : (fun l => (stArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.stEndC G.lowLeft) (G.stEndρ G.lowLeft))
    (hh : (fun l => (stArgE G L0 i j lib (!G.lowLeft) l).eval z) ∈
      ball (G.stEndC (!G.lowLeft)) (G.stEndρ (!G.lowLeft))) :
    (stOuterE G L0 i j lib).RegularAt z := by
  have hlogL := stLogSh_reg G L0 i j lib (e := G.lowLeft) hl
  have hlogH := stLogSh_reg G L0 i j lib (e := !G.lowLeft) hh
  have hγ := stGam_reg G L0 i j lib (e := G.lowLeft) hl
  have ha := stAct_reg G L0 i j lib (e := !G.lowLeft) hh
  simp only [stOuterE, TerminalExpression.RegularAt]
  exact ⟨ha, ⟨hγ, ⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, ⟨trivial, ⟨hlogH, ⟨trivial, hlogL⟩⟩⟩⟩⟩⟩

private theorem stDelta_reg {z : Space (stDM (N := N) L0 i j)}
    (hl : (fun l => (stArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.stEndC G.lowLeft) (G.stEndρ G.lowLeft))
    (hB : 0 < z (stIxB L0 i j)) : (stDeltaE G L0 i j lib).RegularAt z := by
  have hγ := stGam_reg G L0 i j lib (e := G.lowLeft) hl
  have ha := stAct_reg G L0 i j lib (e := G.lowLeft) hl
  have hne := (stAct_pos G L0 i j lib (e := G.lowLeft) hl hB).ne'
  simp only [stDeltaE, TerminalExpression.RegularAt]
  exact ⟨hγ, ⟨ha, hne⟩⟩

private theorem stRatio_reg {z : Space (stDM (N := N) L0 i j)}
    (hl : (fun l => (stArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.stEndC G.lowLeft) (G.stEndρ G.lowLeft))
    (hh : (fun l => (stArgE G L0 i j lib (!G.lowLeft) l).eval z) ∈
      ball (G.stEndC (!G.lowLeft)) (G.stEndρ (!G.lowLeft)))
    (hB : 0 < z (stIxB L0 i j)) : (stRatioE G L0 i j lib).RegularAt z := by
  have ho := stOuter_reg G L0 i j lib hl hh
  have ha := stAct_reg G L0 i j lib (e := !G.lowLeft) hh
  have hne := (stAct_pos G L0 i j lib (e := !G.lowLeft) hh hB).ne'
  simp only [stRatioE, TerminalExpression.RegularAt]
  exact ⟨ho, ⟨ha, hne⟩⟩

private theorem stSE_reg {z : Space (stDM (N := N) L0 i j)}
    (hl : (fun l => (stArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.stEndC G.lowLeft) (G.stEndρ G.lowLeft))
    (hh : (fun l => (stArgE G L0 i j lib (!G.lowLeft) l).eval z) ∈
      ball (G.stEndC (!G.lowLeft)) (G.stEndρ (!G.lowLeft))) :
    (stSE G L0 i j lib).RegularAt z := by
  simp only [stSE, TerminalExpression.RegularAt]
  exact ⟨stOuter_reg G L0 i j lib hl hh, ⟨trivial, stAct_reg G L0 i j lib (e := G.lowLeft) hl⟩⟩

private theorem stME_reg {z : Space (stDM (N := N) L0 i j)}
    (hl : (fun l => (stArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.stEndC G.lowLeft) (G.stEndρ G.lowLeft))
    (hh : (fun l => (stArgE G L0 i j lib (!G.lowLeft) l).eval z) ∈
      ball (G.stEndC (!G.lowLeft)) (G.stEndρ (!G.lowLeft)))
    (hB : 0 < z (stIxB L0 i j)) : (stME G L0 i j lib).RegularAt z := by
  have hS := stSE_reg G L0 i j lib hl hh
  have ha := stAct_reg G L0 i j lib (e := G.lowLeft) hl
  have hne := (stAct_pos G L0 i j lib (e := G.lowLeft) hl hB).ne'
  simp only [stME, TerminalExpression.RegularAt]
  exact ⟨hS, ⟨ha, hne⟩⟩

private theorem stChi_reg {z : Space (stDM (N := N) L0 i j)} (jj : Fin N.profiles.count)
    (hl : (fun l => (stArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.stEndC G.lowLeft) (G.stEndρ G.lowLeft))
    (hh : (fun l => (stArgE G L0 i j lib (!G.lowLeft) l).eval z) ∈
      ball (G.stEndC (!G.lowLeft)) (G.stEndρ (!G.lowLeft)))
    (hB : 0 < z (stIxB L0 i j))
    (hr : (fun _ : Fin 1 => (stRatioE G L0 i j lib).eval z) ∈ ball (fun _ : Fin 1 => (1 : ℝ)) (1 / 2)) :
    (stChiE G L0 i j lib jj).RegularAt z := by
  have hpow : (fun _ : Fin 1 => (stRatioE G L0 i j lib).eval z) ∈
      ball (stPowOp (N.profiles.clockPower jj / N.clockPower : ℝ)).center
        (stPowOp (N.profiles.clockPower jj / N.clockPower : ℝ)).radius := by
    simpa [stPowOp, opOn] using hr
  simp only [stChiE]
  split_ifs with hneg
  · exact stYE_reg G L0 i j lib jj (e := G.lowLeft) hl
  · exact ⟨stYE_reg G L0 i j lib jj (e := !G.lowLeft) hh,
      ⟨fun _ => stRatio_reg G L0 i j lib hl hh hB, hpow⟩⟩

private theorem stFwdBall {z : Space (stDM (N := N) L0 i j)}
    (hl : (fun l => (stArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.stEndC G.lowLeft) (G.stEndρ G.lowLeft))
    (hh : (fun l => (stArgE G L0 i j lib (!G.lowLeft) l).eval z) ∈
      ball (G.stEndC (!G.lowLeft)) (G.stEndρ (!G.lowLeft))) :
    (fun l => (stArgE G L0 i j lib G.fwd l).eval z) ∈ ball (G.stEndC G.fwd) (G.stEndρ G.fwd) := by
  cases hL : G.lowLeft <;> cases hF : G.fwd
  · simpa [hL, hF, stEndC, stEndρ] using hl
  · simpa [hL, hF, stEndC, stEndρ] using hh
  · simpa [hL, hF, stEndC, stEndρ] using hh
  · simpa [hL, hF, stEndC, stEndρ] using hl

private theorem stBackBall {z : Space (stDM (N := N) L0 i j)}
    (hl : (fun l => (stArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.stEndC G.lowLeft) (G.stEndρ G.lowLeft))
    (hh : (fun l => (stArgE G L0 i j lib (!G.lowLeft) l).eval z) ∈
      ball (G.stEndC (!G.lowLeft)) (G.stEndρ (!G.lowLeft))) :
    (fun l => (stArgE G L0 i j lib (!G.fwd) l).eval z) ∈
      ball (G.stEndC (!G.fwd)) (G.stEndρ (!G.fwd)) := by
  cases hL : G.lowLeft <;> cases hF : G.fwd
  · simpa [hL, hF, stEndC, stEndρ] using hh
  · simpa [hL, hF, stEndC, stEndρ] using hl
  · simpa [hL, hF, stEndC, stEndρ] using hl
  · simpa [hL, hF, stEndC, stEndρ] using hh

private def stPre : Set (Space (stDM (N := N) L0 i j)) :=
  {z | (fun l => (stArgE G L0 i j lib G.lowLeft l).eval z) ∈
      ball (G.stEndC G.lowLeft) (G.stEndρ G.lowLeft) ∧
    (fun l => (stArgE G L0 i j lib (!G.lowLeft) l).eval z) ∈
      ball (G.stEndC (!G.lowLeft)) (G.stEndρ (!G.lowLeft)) ∧
    0 < z (stIxB L0 i j)}

private def stExt : Set (Space (stDM (N := N) L0 i j)) :=
  {z | z ∈ stPre G L0 i j lib ∧
    (fun _ : Fin 1 => (stRatioE G L0 i j lib).eval z) ∈ ball (fun _ : Fin 1 => (1 : ℝ)) (1 / 2) ∧
    0 < (stActE G L0 i j lib (!G.lowLeft)).eval z - (stActE G L0 i j lib G.lowLeft).eval z}

private def stGapE : TerminalExpression (stQ G L0 i j lib) :=
  .add (stActE G L0 i j lib (!G.lowLeft)) (.mul (.constant (-1)) (stActE G L0 i j lib G.lowLeft))

private theorem stGapE_eval (z : Space (stDM (N := N) L0 i j)) :
    (stGapE G L0 i j lib).eval z =
      (stActE G L0 i j lib (!G.lowLeft)).eval z - (stActE G L0 i j lib G.lowLeft).eval z := by
  simp [stGapE, TerminalExpression.eval, sub_eq_add_neg]

private theorem stArg_cont (e : Bool) :
    Continuous (fun z : Space (stDM (N := N) L0 i j) =>
      fun l => (stArgE G L0 i j lib e l).eval z) := by
  apply continuous_pi
  intro l
  exact continuous_iff_continuousAt.mpr fun z =>
    (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (stArgE_reg G L0 i j lib e z l)).continuousAt

private theorem stPre_open : IsOpen (stPre G L0 i j lib) := by
  have hB : IsOpen {z : Space (stDM (N := N) L0 i j) | 0 < z (stIxB L0 i j)} :=
    isOpen_lt continuous_const (continuous_apply _)
  exact (isOpen_ball.preimage (stArg_cont G L0 i j lib G.lowLeft)).inter
    ((isOpen_ball.preimage (stArg_cont G L0 i j lib (!G.lowLeft))).inter hB)

private theorem stRatio_contOn :
    ContinuousOn (fun z => fun _ : Fin 1 => (stRatioE G L0 i j lib).eval z) (stPre G L0 i j lib) := by
  apply continuousOn_pi.mpr
  intro q z hz
  exact (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (stRatio_reg G L0 i j lib hz.1 hz.2.1 hz.2.2)).continuousAt.continuousWithinAt

private theorem stGap_contOn :
    ContinuousOn (fun z => (stGapE G L0 i j lib).eval z) (stPre G L0 i j lib) := by
  intro z hz
  exact (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (by
      simp only [stGapE, TerminalExpression.RegularAt]
      exact ⟨stAct_reg G L0 i j lib (e := !G.lowLeft) hz.2.1,
        ⟨trivial, stAct_reg G L0 i j lib (e := G.lowLeft) hz.1⟩⟩)).continuousAt.continuousWithinAt

private theorem stExt_open : IsOpen (stExt G L0 i j lib) := by
  have h1 := (stRatio_contOn G L0 i j lib).isOpen_inter_preimage (stPre_open G L0 i j lib)
    (isOpen_ball (x := fun _ : Fin 1 => (1 : ℝ)) (ε := (1 / 2 : ℝ)))
  have h2 := (stGap_contOn G L0 i j lib).isOpen_inter_preimage (stPre_open G L0 i j lib)
    (isOpen_Ioi (a := (0 : ℝ)))
  convert (h1.inter h2) using 1
  ext z
  simp only [stExt, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ioi, stGapE_eval]
  tauto

private abbrev StExtIx :=
  (Fin (N.factor.ordinaryCount + N.profiles.count + 1) × Bool) ⊕
    ((Fin (N.factor.ordinaryCount + N.profiles.count + 1) × Bool) ⊕
      (Fin 1 ⊕ ((Fin 1 × Bool) ⊕ Fin 1)))

private def stExtM : StExtIx (N := N) → TerminalExpression (stQ G L0 i j lib)
  | .inl ι => ballM (stArgE G L0 i j lib G.lowLeft) (G.stEndC G.lowLeft) (G.stEndρ G.lowLeft) ι
  | .inr (.inl ι) =>
      ballM (stArgE G L0 i j lib (!G.lowLeft)) (G.stEndC (!G.lowLeft)) (G.stEndρ (!G.lowLeft)) ι
  | .inr (.inr (.inl _)) => .coordinate (stIxB L0 i j)
  | .inr (.inr (.inr (.inl ι))) =>
      ballM (fun _ : Fin 1 => stRatioE G L0 i j lib) (fun _ : Fin 1 => 1) (1 / 2) ι
  | .inr (.inr (.inr (.inr _))) => stGapE G L0 i j lib

private theorem stExtM_reg {z : Space (stDM (N := N) L0 i j)} (hz : z ∈ stExt G L0 i j lib)
    (ι : StExtIx (N := N)) : (stExtM G L0 i j lib ι).RegularAt z := by
  rcases ι with ι | ι | ι | ι | k
  · exact ballM_reg _ _ _ z (fun l => stArgE_reg G L0 i j lib G.lowLeft z l) ι
  · exact ballM_reg _ _ _ z (fun l => stArgE_reg G L0 i j lib (!G.lowLeft) z l) ι
  · trivial
  · exact ballM_reg _ _ _ z (fun _ => stRatio_reg G L0 i j lib hz.1.1 hz.1.2.1 hz.1.2.2) ι
  · simp only [stExtM, stGapE, TerminalExpression.RegularAt]
    exact ⟨stAct_reg G L0 i j lib (e := !G.lowLeft) hz.1.2.1,
      ⟨trivial, stAct_reg G L0 i j lib (e := G.lowLeft) hz.1.1⟩⟩

private theorem stExtM_pos {z : Space (stDM (N := N) L0 i j)} (hz : z ∈ stExt G L0 i j lib)
    (ι : StExtIx (N := N)) : 0 < (stExtM G L0 i j lib ι).eval z := by
  rcases ι with ι | ι | ι | ι | k
  · exact (ballM_iff _ _ (G.stEndρ_pos G.lowLeft) z).mpr hz.1.1 ι
  · exact (ballM_iff _ _ (G.stEndρ_pos (!G.lowLeft)) z).mpr hz.1.2.1 ι
  · exact hz.1.2.2
  · exact (ballM_iff _ _ (by norm_num : (0 : ℝ) < 1 / 2) z).mpr hz.2.1 ι
  · simpa only [stExtM, stGapE_eval] using hz.2.2

private theorem stExt_complete (zs : ℕ → Space (stDM (N := N) L0 i j))
    (b : Space (stDM (N := N) L0 i j)) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι : StExtIx (N := N), ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (stExtM G L0 i j lib ι).eval (zs n)) :
    b ∈ stExt G L0 i j lib := by
  have hleft : (fun l => (stArgE G L0 i j lib G.lowLeft l).eval b) ∈
      ball (G.stEndC G.lowLeft) (G.stEndρ G.lowLeft) := by
    apply (ballM_iff _ _ (G.stEndρ_pos G.lowLeft) b).mp
    intro ι
    obtain ⟨c, hc, h⟩ := hm (.inl ι)
    exact pos_of_limit (ballM_contAt _ _ _ b (fun l => stArgE_reg G L0 i j lib G.lowLeft b l) ι) hlim
      ⟨c, hc, fun n => by simpa [stExtM] using h n⟩
  have hright : (fun l => (stArgE G L0 i j lib (!G.lowLeft) l).eval b) ∈
      ball (G.stEndC (!G.lowLeft)) (G.stEndρ (!G.lowLeft)) := by
    apply (ballM_iff _ _ (G.stEndρ_pos (!G.lowLeft)) b).mp
    intro ι
    obtain ⟨c, hc, h⟩ := hm (.inr (.inl ι))
    exact pos_of_limit (ballM_contAt _ _ _ b (fun l => stArgE_reg G L0 i j lib (!G.lowLeft) b l) ι)
      hlim ⟨c, hc, fun n => by simpa [stExtM] using h n⟩
  obtain ⟨cB, hcB, hB⟩ := hm (.inr (.inr (.inl 0)))
  have hBlim : 0 < b (stIxB L0 i j) :=
    pos_of_limit (continuous_apply _).continuousAt hlim
      ⟨cB, hcB, fun n => by simpa [stExtM, TerminalExpression.eval] using hB n⟩
  have hpre : b ∈ stPre G L0 i j lib := ⟨hleft, hright, hBlim⟩
  have hratio : (fun _ : Fin 1 => (stRatioE G L0 i j lib).eval b) ∈
      ball (fun _ : Fin 1 => (1 : ℝ)) (1 / 2) := by
    apply (ballM_iff _ _ (by norm_num : (0 : ℝ) < 1 / 2) b).mp
    intro ι
    obtain ⟨c, hc, h⟩ := hm (.inr (.inr (.inr (.inl ι))))
    exact pos_of_limit (ballM_contAt _ _ _ b
      (fun _ => stRatio_reg G L0 i j lib hleft hright hBlim) ι) hlim
      ⟨c, hc, fun n => by simpa [stExtM] using h n⟩
  have hgap : 0 < (stGapE G L0 i j lib).eval b := by
    obtain ⟨c, hc, h⟩ := hm (.inr (.inr (.inr (.inr 0))))
    exact pos_of_limit (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (by
        simp only [stGapE, TerminalExpression.RegularAt]
        exact ⟨stAct_reg G L0 i j lib (e := !G.lowLeft) hright,
          ⟨trivial, stAct_reg G L0 i j lib (e := G.lowLeft) hleft⟩⟩)).continuousAt hlim
      ⟨c, hc, fun n => by simpa only [stExtM] using h n⟩
  refine ⟨hpre, hratio, ?_⟩
  simpa [stGapE_eval] using hgap

private def stSlot (q : Fin (StDim N + 1 + 1)) : TerminalExpression (stQ G L0 i j lib) :=
  .coordinate (stArgIdx (N := N) L0 i j q)

private def stThrE : TerminalExpression (stQ G L0 i j lib) :=
  .add (stSlot G L0 i j lib 0) (.constant (-G.M.thr))

private def stAmpSqE : TerminalExpression (stQ G L0 i j lib) :=
  .add (.constant (G.M.amp ^ 2))
    (.mul (.constant (-1))
      (.mul (stSlot G L0 i j lib (Fin.last (StDim N + 1)))
        (stSlot G L0 i j lib (Fin.last (StDim N + 1)))))

private def stSlackE (jj : Fin (StDim N)) : TerminalExpression (stQ G L0 i j lib) :=
  let diff : TerminalExpression (stQ G L0 i j lib) :=
    .add (stSlot G L0 i j lib jj.succ.castSucc)
      (.constant (-(nzStableSpec Fm hlam G.rev G.C).parameterCenter jj))
  .add (.constant (G.M.slack ^ 2)) (.mul (.constant (-1)) (.mul diff diff))

/-- Margins `S - thr`, `amp² - v²` and `slack² - (η_j - c_j)²`. -/
private def stAdmM : Fin (2 + StDim N) → TerminalExpression (stQ G L0 i j lib) :=
  Fin.append ![stThrE G L0 i j lib, stAmpSqE G L0 i j lib] (stSlackE G L0 i j lib)

private theorem stThrE_eval (z : Space (stDM (N := N) L0 i j)) :
    (stThrE G L0 i j lib).eval z = z (stArgIdx (N := N) L0 i j 0) - G.M.thr := by
  simp [stThrE, stSlot, TerminalExpression.eval, sub_eq_add_neg]

private theorem stAmpSqE_eval (z : Space (stDM (N := N) L0 i j)) :
    (stAmpSqE G L0 i j lib).eval z =
      G.M.amp ^ 2 - z (stArgIdx (N := N) L0 i j (Fin.last (StDim N + 1))) ^ 2 := by
  simp [stAmpSqE, stSlot, TerminalExpression.eval, pow_two, sub_eq_add_neg]

private theorem stSlackE_eval (z : Space (stDM (N := N) L0 i j)) (jj : Fin (StDim N)) :
    (stSlackE G L0 i j lib jj).eval z =
      G.M.slack ^ 2 - (z (stArgIdx (N := N) L0 i j jj.succ.castSucc) -
        (nzStableSpec Fm hlam G.rev G.C).parameterCenter jj) ^ 2 := by
  simp [stSlackE, stSlot, TerminalExpression.eval, pow_two, sub_eq_add_neg]

private theorem stAdmM_eval (z : Space (stDM (N := N) L0 i j)) (ι : Fin (2 + StDim N)) :
    (stAdmM G L0 i j lib ι).eval z =
      G.M.margins (fun q => z (stArgIdx (N := N) L0 i j q)) ι := by
  set x : Space (StDim N + 1 + 1) := fun q => z (stArgIdx (N := N) L0 i j q)
  refine Fin.addCases (fun ii => ?_) (fun jj => ?_) ι
  · fin_cases ii
    · simp [stAdmM, Fin.append_left, Matrix.cons_val_zero, stThrE_eval, StRoom.margins, Fin.init,
        sub_eq_add_neg, nzStableSpec, x]
      apply congr_arg (fun t => z (stArgIdx (N := N) L0 i j t))
      exact (Fin.castSucc_zero (n := (nzStableSpec Fm hlam G.rev G.C).ordinaryDimension + 1)).symm
    · simp [stAdmM, Fin.append_left, Matrix.cons_val_one, stAmpSqE_eval, StRoom.margins, pow_two,
        sub_eq_add_neg, nzStableSpec, x]
  · simp [stAdmM, Fin.append_right, stSlackE_eval, StRoom.margins, Fin.tail, Fin.init, pow_two,
      sub_eq_add_neg, nzStableSpec, x]

private theorem stAdmM_reg (z : Space (stDM (N := N) L0 i j)) (ι : Fin (2 + StDim N)) :
    (stAdmM G L0 i j lib ι).RegularAt z := by
  refine Fin.addCases (fun ii => ?_) (fun jj => ?_) ι
  · fin_cases ii
    · simp [stAdmM, stThrE, stSlot, TerminalExpression.RegularAt]
    · simp [stAdmM, stAmpSqE, stSlot, TerminalExpression.RegularAt]
  · simp [stAdmM, stSlackE, stSlot, TerminalExpression.RegularAt]

private def stAdm : Set (Space (stDM (N := N) L0 i j)) :=
  {z | (fun q => z (stArgIdx (N := N) L0 i j q)) ∈ G.M.domain}

private theorem stAdm_iff (z : Space (stDM (N := N) L0 i j)) :
    z ∈ stAdm G L0 i j ↔ (fun q => z (stArgIdx (N := N) L0 i j q)) ∈ G.M.domain := by
  simp [stAdm]

private theorem stAdmM_iff (z : Space (stDM (N := N) L0 i j)) :
    (∀ ι, 0 < (stAdmM G L0 i j lib ι).eval z) ↔ z ∈ stAdm G L0 i j := by
  rw [stAdm_iff]
  constructor
  · intro h
    refine (G.M.domain_iff_margins (fun q => z (stArgIdx (N := N) L0 i j q))).mpr ?_
    intro ι
    simpa [stAdmM_eval G L0 i j lib z ι] using h ι
  · intro h ι
    have hmem := (G.M.domain_iff_margins (fun q => z (stArgIdx (N := N) L0 i j q))).mp h
    simpa [stAdmM_eval G L0 i j lib z ι] using hmem ι

private theorem stAdm_open : IsOpen (stAdm G L0 i j) := by
  have hc : Continuous (fun z : Space (stDM (N := N) L0 i j) =>
      fun q => z (stArgIdx (N := N) L0 i j q)) := by
    apply continuous_pi
    intro q
    exact continuous_apply _
  exact G.M.domain_open.preimage hc

private theorem stAdm_complete (zs : ℕ → Space (stDM (N := N) L0 i j))
    (b : Space (stDM (N := N) L0 i j)) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι : Fin (2 + StDim N), ∃ c : ℝ, 0 < c ∧ ∀ n,
      c ≤ (stAdmM G L0 i j lib ι).eval (zs n)) : b ∈ stAdm G L0 i j := by
  rw [stAdm_iff]
  apply G.M.positive_margin_complete (fun n => fun q => zs n (stArgIdx (N := N) L0 i j q))
    (fun q => b (stArgIdx (N := N) L0 i j q))
  · rw [tendsto_pi_nhds]
    intro q
    exact ((continuous_apply (stArgIdx (N := N) L0 i j q)).continuousAt.tendsto.comp hlim)
  · intro ι
    obtain ⟨c, hc, h⟩ := hm ι
    refine ⟨c, hc, fun n => ?_⟩
    have hn := h n
    rwa [stAdmM_eval G L0 i j lib (zs n) ι] at hn

private theorem stKargE_reg {z : Space (stDM (N := N) L0 i j)} (hz : z ∈ stExt G L0 i j lib)
    (q : Fin (StDim N + 1 + 1)) : (stKargE G L0 i j lib q).RegularAt z := by
  have hl := hz.1.1
  have hh := hz.1.2.1
  have hB := hz.1.2.2
  have hr := hz.2.1
  have hAmp : ∀ jj, (stChiE G L0 i j lib jj).RegularAt z :=
    fun jj => stChi_reg G L0 i j lib jj hl hh hB hr
  have hDelta := stDelta_reg G L0 i j lib hl hB
  have hfwd := stFwdBall G L0 i j lib hl hh
  refine Fin.lastCases ?_ (fun q => ?_) q
  · simp only [stKargE, Fin.snoc_last, stInputE]
    exact stLin_reg G L0 i j lib (e := G.fwd) hfwd
  · refine Fin.cases ?_ (fun q => ?_) q
    · simp only [stKargE, Fin.snoc_castSucc, Fin.cons_zero]
      exact stSE_reg G L0 i j lib hl hh
    · simp only [stKargE, Fin.snoc_castSucc, Fin.cons_succ]
      refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · refine Fin.addCases (fun l => ?_) (fun jj => ?_) q
        · simp only [stEtaE, Fin.append_left, stParamE, TerminalExpression.RegularAt]
        · simp only [stEtaE, Fin.append_left, Fin.append_right, stSlowAmpE]
          refine Fin.lastCases ?_ (fun j0 => ?_) jj
          · simp only [Fin.lastCases_last]; exact hDelta
          · simp only [Fin.lastCases_castSucc]; exact hAmp j0
      · fin_cases q
        · simp only [stEtaE, Fin.append_right, stTailE]
          exact hDelta
        · simp only [stEtaE, Fin.append_right, stTailE]
          exact stME_reg G L0 i j lib hl hh hB

private theorem stOutE_reg {z : Space (stDM (N := N) L0 i j)} (hz : z ∈ stExt G L0 i j lib) :
    (stOutE G L0 i j lib).RegularAt z := by
  simp only [stOutE]
  exact stLin_reg G L0 i j lib (e := !G.fwd) (stBackBall G L0 i j lib hz.1.1 hz.1.2.1)

private def stTP (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4) :
    Space (stDM (N := N) L0 i j) :=
  tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
    xp e
    (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
    (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
    (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
      (Fin.append xp e)) 0 0

private theorem stTP_ties (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    (stTP L0 i j xp e) (stIxTie L0 i j 0) = Real.log (rdClockL L0 _ _ i (Fin.append xp e)) ∧
    (stTP L0 i j xp e) (stIxTie L0 i j 1) = rdStateL L0 _ _ i (Fin.append xp e) ∧
    (stTP L0 i j xp e) (stIxTie L0 i j 2) = Real.log (rdClockR L0 _ _ j (Fin.append xp e)) ∧
    (stTP L0 i j xp e) (stIxTie L0 i j 3) = rdStateR L0 _ _ j (Fin.append xp e) := by
  simp only [stTP, stIxTie, tgPt_tie, boxTie_lgv]
  simp [stageInv]

private theorem stTP_params (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    (stTP L0 i j xp e) (stIxB L0 i j) = rdB L0 _ _ (Fin.append xp e) ∧
    (fun jj => (stTP L0 i j xp e) (stIxC L0 i j jj)) = rdC L0 _ _ (Fin.append xp e) ∧
    (fun l => (stTP L0 i j xp e) (stIxO L0 i j l)) = rdO L0 _ _ (Fin.append xp e) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [stTP, stIxB, stIxP, tgPt_p, rdB]
  · funext jj
    simp [stTP, stIxC, stIxP, tgPt_p, rdC]
  · funext l
    simp [stTP, stIxO, stIxP, tgPt_p, rdO]

private theorem stTP_end (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (b : Bool) :
    (stTP L0 i j xp e) (stIxTie L0 i j (stEndT b)) =
      Real.log (if b then rdClockL L0 _ _ i (Fin.append xp e) else
        rdClockR L0 _ _ j (Fin.append xp e)) ∧
    (stTP L0 i j xp e) (stIxTie L0 i j (stEndZ b)) =
      (if b then rdStateL L0 _ _ i (Fin.append xp e) else
        rdStateR L0 _ _ j (Fin.append xp e)) := by
  obtain ⟨h0, h1, h2, h3⟩ := stTP_ties L0 i j xp e
  cases b
  · simpa [stEndT, stEndZ] using And.intro h2 h3
  · simpa [stEndT, stEndZ] using And.intro h0 h1

private theorem stArg_actual (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (b : Bool) :
    (fun l => (stArgE G L0 i j lib b l).eval (stTP L0 i j xp e)) =
      if b then NzAddData.argL L0 i (Fin.append xp e) else
        NzAddData.argR L0 j (Fin.append xp e) := by
  rw [stArgE_eval]
  obtain ⟨hT, hZ⟩ := stTP_end L0 i j xp e b
  obtain ⟨-, hC, hO⟩ := stTP_params L0 i j xp e
  rw [hT, hZ, hC, hO]
  cases b <;> rfl

private theorem stKargE_actual (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    (fun q => (stKargE G L0 i j lib q).eval (stTP L0 i j xp e)) =
      G.kargs L0 i j (Fin.append xp e) := by
  rw [stKargE_eval]
  obtain ⟨hB, hC, hO⟩ := stTP_params L0 i j xp e
  obtain ⟨hTl, hZl⟩ := stTP_end L0 i j xp e G.lowLeft
  obtain ⟨hTh, hZh⟩ := stTP_end L0 i j xp e (!G.lowLeft)
  obtain ⟨hTf, hZf⟩ := stTP_end L0 i j xp e G.fwd
  unfold kargs
  rw [hB, hC, hO, hTl, hZl, hTh, hZh, hTf, hZf]
  cases G.lowLeft <;> cases G.fwd <;> rfl

private theorem stOutE_actual (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    (stOutE G L0 i j lib).eval (stTP L0 i j xp e) = G.output L0 i j (Fin.append xp e) := by
  rw [stOutE_eval]
  obtain ⟨-, hC, hO⟩ := stTP_params L0 i j xp e
  obtain ⟨hT, hZ⟩ := stTP_end L0 i j xp e (!G.fwd)
  unfold output
  rw [hC, hO, hT, hZ]
  cases G.fwd <;> rfl

private theorem stRatioE_actual (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    (stRatioE G L0 i j lib).eval (stTP L0 i j xp e) =
      G.outerVal L0 i j (Fin.append xp e) / G.actHi L0 i j (Fin.append xp e) := by
  rw [stRatioE_eval, stOuterE_eval, stActE_eval]
  obtain ⟨hB, hC, hO⟩ := stTP_params L0 i j xp e
  obtain ⟨hTl, hZl⟩ := stTP_end L0 i j xp e G.lowLeft
  obtain ⟨hTh, hZh⟩ := stTP_end L0 i j xp e (!G.lowLeft)
  rw [hB, hC, hO, hTl, hZl, hTh, hZh]
  unfold outerVal actHi
  cases G.lowLeft <;> rfl

private theorem stActE_actual (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (b : Bool) :
    (stActE G L0 i j lib b).eval (stTP L0 i j xp e) =
      nzAct Fm G.σ (rdB L0 _ _ (Fin.append xp e)) (rdC L0 _ _ (Fin.append xp e))
        (rdO L0 _ _ (Fin.append xp e))
        (Real.log (if b then rdClockL L0 _ _ i (Fin.append xp e) else
          rdClockR L0 _ _ j (Fin.append xp e)))
        (if b then rdStateL L0 _ _ i (Fin.append xp e) else
          rdStateR L0 _ _ j (Fin.append xp e)) := by
  rw [stActE_eval]
  obtain ⟨hB, hC, hO⟩ := stTP_params L0 i j xp e
  obtain ⟨hT, hZ⟩ := stTP_end L0 i j xp e b
  rw [hB, hC, hO, hT, hZ]

private theorem stGap_actual (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    (stGapE G L0 i j lib).eval (stTP L0 i j xp e) =
      G.actHi L0 i j (Fin.append xp e) - G.actLo L0 i j (Fin.append xp e) := by
  rw [stGapE_eval, stActE_actual, stActE_actual]
  unfold actHi actLo
  cases G.lowLeft <;> simp [NzAddData.lgL, NzAddData.lgR, NzAddData.zL, NzAddData.zR]

private theorem stActE_w (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (StDim N + 1 + 1 + 1)) (b : Bool) :
    (stActE G L0 i j lib b).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w') =
    (stActE G L0 i j lib b).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w) := by
  rw [stActE_eval, stActE_eval]
  simp [tgPt_p, tgPt_tie, stIxB, stIxC, stIxO, stIxTie, stIxP]

private theorem stOuterE_w (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (StDim N + 1 + 1 + 1)) :
    (stOuterE G L0 i j lib).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w') =
    (stOuterE G L0 i j lib).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w) := by
  rw [stOuterE_eval, stOuterE_eval]
  simp [tgPt_p, tgPt_tie, stIxB, stIxC, stIxO, stIxTie, stIxP]

private theorem stRatioE_w (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (StDim N + 1 + 1 + 1)) :
    (stRatioE G L0 i j lib).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w') =
    (stRatioE G L0 i j lib).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w) := by
  rw [stRatioE_eval, stRatioE_eval, stOuterE_w, stActE_w]

private theorem stKargE_w (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (StDim N + 1 + 1 + 1)) (q : Fin (StDim N + 1 + 1)) :
    (stKargE G L0 i j lib q).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w') =
    (stKargE G L0 i j lib q).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w) := by
  have h1 := congrFun (stKargE_eval G L0 i j lib
    (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
      xp e bi bj lg v w')) q
  have h2 := congrFun (stKargE_eval G L0 i j lib
    (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
      xp e bi bj lg v w)) q
  rw [h1, h2]
  simp [tgPt_p, tgPt_tie, stIxB, stIxC, stIxO, stIxTie, stIxP]

private theorem stOutE_w (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (StDim N + 1 + 1 + 1)) :
    (stOutE G L0 i j lib).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w') =
    (stOutE G L0 i j lib).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w) := by
  rw [stOutE_eval, stOutE_eval]
  simp [tgPt_p, tgPt_tie, stIxC, stIxO, stIxTie, stIxP]

private theorem stExt_inv (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (StDim N + 1 + 1 + 1))
    (h : tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
      xp e bi bj lg v w ∈ stExt G L0 i j lib) :
    tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
      xp e bi bj lg v w' ∈ stExt G L0 i j lib := by
  have harg (b : Bool) :
      (fun l => (stArgE G L0 i j lib b l).eval
        (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
          xp e bi bj lg v w')) =
      (fun l => (stArgE G L0 i j lib b l).eval
        (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
          xp e bi bj lg v w)) := by
    rw [stArgE_eval, stArgE_eval]
    simp [tgPt_p, tgPt_tie, stIxC, stIxO, stIxTie, stIxP]
  rcases h with ⟨hpre, hratio, hgap⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [harg G.lowLeft] using hpre.1
    · simpa only [harg (!G.lowLeft)] using hpre.2.1
    · simpa [tgPt_p, stIxB, stIxP] using hpre.2.2
  · rw [stRatioE_w]
    exact hratio
  · rw [stActE_w G L0 i j lib xp e bi bj lg v w w' (!G.lowLeft),
      stActE_w G L0 i j lib xp e bi bj lg v w w' G.lowLeft]
    exact hgap

private theorem stActual_ext (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (hx : Fin.append xp e ∈ G.base L0 i j) :
    stTP L0 i j xp e ∈ stExt G L0 i j lib := by
  have hp : Fin.append xp e ∈ G.pre L0 i j := hx.1.1
  have hL : NzAddData.argL L0 i (Fin.append xp e) ∈ ball G.cL G.ρL := hp.2.1.1
  have hR : NzAddData.argR L0 j (Fin.append xp e) ∈ ball G.cR G.ρR := hp.2.2.1
  have hB : 0 < rdB L0 N.profiles.count N.factor.ordinaryCount (Fin.append xp e) := hp.2.2.2
  have harg : ∀ b, (fun l => (stArgE G L0 i j lib b l).eval (stTP L0 i j xp e)) ∈
      ball (G.stEndC b) (G.stEndρ b) := by
    intro b
    rw [stArg_actual]
    cases b
    · simpa [stEndC, stEndρ] using hR
    · simpa [stEndC, stEndρ] using hL
  have hcoord : 0 < (stTP L0 i j xp e) (stIxB L0 i j) := by
    simpa [stTP, stIxB, stIxP, tgPt_p, rdB] using hB
  have hratio : (fun _ : Fin 1 => (stRatioE G L0 i j lib).eval (stTP L0 i j xp e)) ∈
      ball (fun _ : Fin 1 => (1 : ℝ)) (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)]
    intro q
    fin_cases q
    have h := hx.1.2.1
    change |G.outerVal L0 i j (Fin.append xp e) / G.actHi L0 i j (Fin.append xp e) - 1| < 1 / 2 at h
    rw [← stRatioE_actual] at h
    simpa [Pi.sub_apply, Real.norm_eq_abs] using h
  have hgap : 0 < (stActE G L0 i j lib (!G.lowLeft)).eval (stTP L0 i j xp e) -
      (stActE G L0 i j lib G.lowLeft).eval (stTP L0 i j xp e) := by
    rw [← stGapE_eval, stGap_actual]
    exact sub_pos.mpr hx.1.2.2
  exact ⟨⟨harg G.lowLeft, harg (!G.lowLeft), hcoord⟩, hratio, hgap⟩

private def stPsiE : Fin (StDim N + 1 + 1 + 1) → TerminalExpression (stQ G L0 i j lib) :=
  Fin.append (stKargE G L0 i j lib) (fun _ : Fin 1 => stOutE G L0 i j lib)

private def stGraphV (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) : Space 0 :=
  fun q : Fin 0 => (q.elim0 : TerminalExpression (stQ G L0 i j lib)).eval (stTP L0 i j xp e)

private def stGraphW (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) : Space (StDim N + 1 + 1 + 1) :=
  fun q => (stPsiE G L0 i j lib q).eval
    (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
      xp e
      (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
        (Fin.append xp e)) (stGraphV G L0 i j lib xp e) 0)

private def stGraphPoint (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) : Space (stDM (N := N) L0 i j) :=
  tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
    xp e
    (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
    (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
    (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
      (Fin.append xp e)) (stGraphV G L0 i j lib xp e) (stGraphW G L0 i j lib xp e)

private theorem stGraphBase_eq (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
      xp e
      (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
        (Fin.append xp e)) (stGraphV G L0 i j lib xp e) 0 = stTP L0 i j xp e := by
  have hv : stGraphV G L0 i j lib xp e = (0 : Space 0) := Subsingleton.elim _ _
  rw [hv]
  rfl

private def stT0 : TerminalExpression (stQ G L0 i j lib) :=
  .add (.coordinate (stOutIdx L0 i j))
    (.mul (.constant (-1)) (.primitive 0 []))

private def stInput : TGInput L0 i j (boxTie L0 i j true) 0 (StDim N + 1 + 1)
    (lpι L0 N.profiles.count N.factor.ordinaryCount) (G.presentation L0 i j) := by
  refine {
    cc := 1
    Qc := stQ G L0 i j lib
    ExtB := univ
    ExtB_open := isOpen_univ
    Ext := stExt G L0 i j lib
    Ext_open := stExt_open G L0 i j lib
    Ext_sub := subset_univ _
    ψB := fun q => q.elim0
    ψE := stPsiE G L0 i j lib
    ψB_reg := fun _ _ q => q.elim0
    ψ_reg := fun z hz q => by
      refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · simp only [stPsiE, Fin.append_left]
        exact stKargE_reg G L0 i j lib hz q
      · simp only [stPsiE, Fin.append_right]
        exact stOutE_reg G L0 i j lib hz
    ψB_inv := fun _ _ _ _ _ _ _ _ _ q => q.elim0
    ψ_inv := fun xp e bi bj lg v w w' q => by
      refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · simp only [stPsiE, Fin.append_left]
        exact (stKargE_w G L0 i j lib xp e bi bj lg v w w' q).symm
      · simp only [stPsiE, Fin.append_right]
        exact (stOutE_w G L0 i j lib xp e bi bj lg v w w').symm
    ExtB_inv := fun _ _ _ _ _ _ _ _ _ _ => trivial
    Ext_inv := fun xp e bi bj lg v w w' h => stExt_inv G L0 i j lib xp e bi bj lg v w w' h
    Adm := stAdm G L0 i j
    Adm_open := stAdm_open G L0 i j
    T0 := stT0 G L0 i j lib
    T0_reg := fun z _ hA => by
      simp only [stT0, TerminalExpression.RegularAt]
      refine ⟨trivial, ⟨trivial, ?_⟩⟩
      simp only [stQ, stAdmitted, PrimitiveCall.arguments, StRoom.kernel]
      exact (stAdm_iff G L0 i j z).mp hA
    T0_eval := fun xp e bi bj lg v w _ _ => by
      simp only [stT0, TerminalExpression.eval, independentJet, stOutIdx, tgPt_s2, presentation]
      have hargs : (stQ G L0 i j lib 0).arguments
          (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
            xp e bi bj lg v w) = fun q => w (Fin.castAdd 1 q) := by
        funext q
        rw [PrimitiveCall.arguments]
        change tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
            xp e bi bj lg v w (stArgIdx (N := N) L0 i j q) =
          w (Fin.castAdd 1 q)
        simp [stArgIdx, tgPt_s2]
      have hk : (stQ G L0 i j lib 0).primitive.kernel = G.M.kernel := by
        simp [stQ, stAdmitted]
        rfl
      rw [hargs, hk, neg_one_mul, ← sub_eq_add_neg]
    kernel_adm := fun xp e bi bj lg v w hA => by
      have h := (stAdm_iff G L0 i j _).mp hA
      simp only [stArgIdx, tgPt_s2] at h
      simp only [presentation, StRoom.kernel]
      exact h
    mCount := Fintype.card (StExtIx (N := N))
    m := fun q => stExtM G L0 i j lib ((Fintype.equivFin _).symm q)
    m_reg := fun z hz q => stExtM_reg G L0 i j lib hz _
    m_pos := fun z hz q => stExtM_pos G L0 i j lib hz _
    complete := fun zs b _ hlim hm => stExt_complete G L0 i j lib zs b hlim fun ι => by
      obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
      exact ⟨c, hc, fun n => by simpa using h n⟩
    aCount := 2 + StDim N
    am := stAdmM G L0 i j lib
    am_reg := fun z _ q => stAdmM_reg G L0 i j lib z q
    am_pos := fun z hz q => ((stAdmM_iff G L0 i j lib z).mpr hz) q
    am_complete := fun zs b _ hlim hm => stAdm_complete G L0 i j lib zs b hlim hm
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
      change tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
        (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
        (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
          (Fin.append xp e)) (stGraphV G L0 i j lib xp e) 0 ∈ stExt G L0 i j lib
      rw [stGraphBase_eq]
      exact stActual_ext G L0 i j lib xp e hx
    act_adm := fun xp e hx => by
      rw [stAdm_iff]
      change (fun q => stGraphPoint G L0 i j lib xp e (stArgIdx (N := N) L0 i j q)) ∈ G.M.domain
      have hargs : (fun q => stGraphPoint G L0 i j lib xp e (stArgIdx (N := N) L0 i j q)) =
          G.kargs L0 i j (Fin.append xp e) := by
        funext q
        rw [stGraphPoint, stArgIdx, tgPt_s2]
        simp only [stGraphW, stPsiE, Fin.append_left]
        rw [stGraphBase_eq]
        exact congrFun (stKargE_actual G L0 i j lib xp e) q
      rw [hargs]
      exact hx.2
    arg_id := fun xp e _ q => by
      simp only [stPsiE, Fin.append_left]
      change (stKargE G L0 i j lib q).eval
        (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
          xp e
          (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
            (Fin.append xp e)) (stGraphV G L0 i j lib xp e) 0) = _
      rw [stGraphBase_eq]
      exact congrFun (stKargE_actual G L0 i j lib xp e) q
    out_id := fun xp e _ => by
      simp only [stPsiE, Fin.append_right]
      change (stOutE G L0 i j lib).eval
        (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
          xp e
          (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
            (Fin.append xp e)) (stGraphV G L0 i j lib xp e) 0) = _
      rw [stGraphBase_eq]
      exact stOutE_actual G L0 i j lib xp e
  }

end NzStData

/-- The concrete expression data retain the original stable primitive, its
selected library and its independent argument slots before the system is
packaged existentially.
Source: 10-terminal.tex:331–349; 11-counting.tex:315–434. -/
def NzStData.expressionData {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0}
    (G : NzStData Fm hlam) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count)
    (lib : RetestablePrimitiveLibrary (.stable (nzStableSpec Fm hlam G.rev G.C)
      G.M.certificate)) : LetterExprData (G.presentation L0 i j) :=
  tgData L0 i j (boxTie L0 i j true) 0 (StDim N + 1 + 1)
    (lpι L0 N.profiles.count N.factor.ordinaryCount) (NzStData.stInput G L0 i j lib)

/- The expressions of the damped additive letter for the endpoint actions, the
invariant `γ`, the outer value `Q`, the ratio `δ` and the anchored amplitudes,
then the stable slots `S = Q - act_ℓ`, the input state and the parameters
`(ω, χ, δ, S · act_ℓ⁻¹)`. One call of the stable primitive supplies the kernel
row. Extension margins are the endpoint balls, a positive amplitude, the ratio
ball and `act_h - act_ℓ`. Admission margins are those of the stable room. -/
/-- Every stable letter with a library has a finite expression system. -/
theorem NzStData.exists_system {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0}
    (G : NzStData Fm hlam) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count)
    (lib : RetestablePrimitiveLibrary (.stable (nzStableSpec Fm hlam G.rev G.C)
      G.M.certificate)) :
    Nonempty (TerminalLetterSystem (G.presentation L0 i j)) := by
  exact ⟨tgSystem L0 i j (boxTie L0 i j true) 0 (StDim N + 1 + 1)
    (lpι L0 N.profiles.count N.factor.ordinaryCount) (NzStData.stInput G L0 i j lib)⟩

end Hilbert16.BoxKernels
