import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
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
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Room
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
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
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ScalarDependence
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableKernel
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.TerminalModels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace NzOrdData

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0}
variable (G : NzOrdData Fm hlam) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
  (i j : Fin L0.count)

private abbrev ordDM : ℕ :=
  tgDim L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)

private def ordQ : Fin 0 → PrimitiveCall (ordDM (N := N) L0 i j) := fun q => q.elim0

private def ordEndT (e : Bool) : Fin 4 := if e then 0 else 2
private def ordEndZ (e : Bool) : Fin 4 := if e then 1 else 3

private def ordIxP (s : Fin (lpDim L0 N.profiles.count N.factor.ordinaryCount)) :
    Fin (ordDM (N := N) L0 i j) :=
  tgP L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1) s

private def ordIxB : Fin (ordDM (N := N) L0 i j) :=
  ordIxP L0 i j (lpIdxB L0 N.profiles.count N.factor.ordinaryCount)

private def ordIxC (jj : Fin N.profiles.count) : Fin (ordDM (N := N) L0 i j) :=
  ordIxP L0 i j (lpIdxC L0 N.profiles.count N.factor.ordinaryCount jj)

private def ordIxO (l : Fin N.factor.ordinaryCount) : Fin (ordDM (N := N) L0 i j) :=
  ordIxP L0 i j (lpIdxO L0 N.profiles.count N.factor.ordinaryCount l)

private def ordIxTie (t : Fin 4) : Fin (ordDM (N := N) L0 i j) :=
  tgTieI L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1) t

private def ordArgIdx (q : Fin (StDim N + 1 + 1)) : Fin (ordDM (N := N) L0 i j) :=
  tgS2 L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
    (Fin.castAdd 1 q)

private def ordOutIdx : Fin (ordDM (N := N) L0 i j) :=
  tgS2 L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
    (Fin.natAdd (StDim N + 1 + 1) 0)

private def ordEndC (e : Bool) : Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
  if e then G.cL else G.cR

private def ordEndρ (e : Bool) : ℝ := if e then G.ρL else G.ρR

private theorem ordEndρ_pos (e : Bool) : 0 < G.ordEndρ e := by
  unfold ordEndρ
  cases e
  · exact G.ρR_pos
  · exact G.ρL_pos

private theorem ordEndBall (e : Bool) :
    ball (G.ordEndC e) (2 * G.ordEndρ e) ⊆ Fm.dom := by
  unfold ordEndC ordEndρ
  cases e
  · exact G.ballR
  · exact G.ballL

private def ordBaseOp (e : Bool) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn (fun w => G.σ * Fm.base w)
    (fun w hw => analyticAt_const.mul (Fm.base_analytic w hw))
    (G.ordEndC e) (G.ordEndρ e) (G.ordEndρ_pos e) (G.ordEndBall e)

private def ordShiftOp (e : Bool) (c : ℝ) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn (fun w => Fm.shift w ^ c)
    (fun w hw => AnalyticAt.comp (g := fun x : ℝ => Real.rpow x c) (f := Fm.shift)
      (rpow_analyticAt_of_pos (Fm.shift_pos w hw) c) (Fm.shift_analytic w hw))
    (G.ordEndC e) (G.ordEndρ e) (G.ordEndρ_pos e) (G.ordEndBall e)

private def ordRestOp (e : Bool) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn Fm.rest Fm.rest_analytic (G.ordEndC e) (G.ordEndρ e) (G.ordEndρ_pos e) (G.ordEndBall e)

private def ordLogShiftOp (e : Bool) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn (fun w => Real.log (Fm.shift w))
    (fun w hw => (analyticAt_log (Fm.shift_pos w hw)).comp (Fm.shift_analytic w hw))
    (G.ordEndC e) (G.ordEndρ e) (G.ordEndρ_pos e) (G.ordEndBall e)

private def ordLinOp (e : Bool) :
    BoundedAnalyticOperation (N.factor.ordinaryCount + N.profiles.count + 1) :=
  opOn Fm.lin Fm.lin_analytic (G.ordEndC e) (G.ordEndρ e) (G.ordEndρ_pos e) (G.ordEndBall e)

private theorem ord_pos_of_unit_ball {y : Space 1}
    (hy : y ∈ ball (fun _ : Fin 1 => (1 : ℝ)) 1) : 0 < y 0 := by
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)] at hy
  have h := hy 0
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h
  rw [abs_lt] at h
  linarith

private def ordPowOp (c : ℝ) : BoundedAnalyticOperation 1 :=
  opOn (fun y => y 0 ^ c)
    (fun y hy => AnalyticAt.comp (g := fun t : ℝ => Real.rpow t c)
      (f := fun y : Space 1 => y 0)
      (rpow_analyticAt_of_pos (by change 0 < y 0 at hy; exact hy) c)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt y))
    (fun _ : Fin 1 => 1) (1 / 2) (by norm_num)
    (by
      intro y hy
      have hy' : y ∈ ball (fun _ : Fin 1 => (1 : ℝ)) 1 := by simpa using hy
      exact ord_pos_of_unit_ball hy')

/-- Passage transfer on the concentric ball of radius `r₀`, analytic on the double ball. -/
private def ordOp : BoundedAnalyticOperation (StDim N + 1 + 1) where
  center := G.c₀
  radius := G.r₀
  radius_positive := G.r₀_pos
  value := fun x => G.M.sol x 1
  analytic := G.M.flow.endpoint_analytic.mono G.ball₀

private theorem ordOp_transfer (p : Space (StDim N + 1 + 1)) :
    (ordOp G).value p = (G.kernel).transfer p := by
  simp [ordOp, kernel, AnalyticScalarFlow.kernelOnBall, OrdRoom.flow]

private def ordArgE (e : Bool) : Fin (N.factor.ordinaryCount + N.profiles.count + 1) →
    TerminalExpression (ordQ (N := N) L0 i j) :=
  Fin.append
    (Fin.append (fun l => .coordinate (ordIxO L0 i j l))
      (fun jj => .mul (.coordinate (ordIxC L0 i j jj))
        (.affineExponential 0 (supp1 (ordIxTie L0 i j (ordEndT e)) (N.profiles.clockPower jj : ℝ)))))
    (fun _ : Fin 1 => .coordinate (ordIxTie L0 i j (ordEndZ e)))

private theorem ordArgE_eval (e : Bool) (z : Space (ordDM (N := N) L0 i j)) :
    (fun l => (ordArgE L0 i j e l).eval z) =
      zArgLg N (fun jj => z (ordIxC L0 i j jj)) (fun l => z (ordIxO L0 i j l))
        (z (ordIxTie L0 i j (ordEndT e))) (z (ordIxTie L0 i j (ordEndZ e))) := by
  funext idx
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
    · simp only [ordArgE, zArgLg, mkArg, Fin.append_left, TerminalExpression.eval, ordIxO]
    · simp only [ordArgE, zArgLg, mkArg, Fin.append_left, Fin.append_right,
        TerminalExpression.eval, supp1_sum, zero_add, ordIxC, ordIxTie]
  · simp only [ordArgE, zArgLg, mkArg, Fin.append_right, TerminalExpression.eval, ordIxTie]

private theorem ordArgE_reg (e : Bool) (z : Space (ordDM (N := N) L0 i j)) (l) :
    (ordArgE L0 i j e l).RegularAt z := by
  refine Fin.addCases (fun m => ?_) (fun m => ?_) l
  · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
    · simp only [ordArgE, Fin.append_left]; trivial
    · simp only [ordArgE, Fin.append_left, Fin.append_right]; exact ⟨trivial, trivial⟩
  · simp only [ordArgE, Fin.append_right]; trivial

private def ordActE (e : Bool) : TerminalExpression (ordQ (N := N) L0 i j) :=
  .mul (.mul (.coordinate (ordIxB L0 i j))
      (.analytic _ (G.ordBaseOp e) (ordArgE L0 i j e)))
    (.mul (.affineExponential 0 (supp1 (ordIxTie L0 i j (ordEndT e)) (N.clockPower : ℝ)))
      (.analytic _ (G.ordShiftOp e (N.clockPower : ℝ)) (ordArgE L0 i j e)))

private def ordGamE (e : Bool) : TerminalExpression (ordQ (N := N) L0 i j) :=
  .mul (.constant (G.σ * (N.clockPower : ℝ)⁻¹))
    (.mul (.coordinate (ordIxB L0 i j))
      (.mul (.affineExponential 0 (supp1 (ordIxTie L0 i j (ordEndT e)) (N.clockPower : ℝ)))
        (.analytic _ (G.ordRestOp e) (ordArgE L0 i j e))))

private def ordYE (e : Bool) (jj : Fin N.profiles.count) :
    TerminalExpression (ordQ (N := N) L0 i j) :=
  .mul (.mul (.coordinate (ordIxC L0 i j jj))
      (.affineExponential 0 (supp1 (ordIxTie L0 i j (ordEndT e)) (N.profiles.clockPower jj : ℝ))))
    (.analytic _ (G.ordShiftOp e (N.profiles.clockPower jj : ℝ)) (ordArgE L0 i j e))

private def ordLogShE (e : Bool) : TerminalExpression (ordQ (N := N) L0 i j) :=
  .analytic _ (G.ordLogShiftOp e) (ordArgE L0 i j e)

private def ordOuterE : TerminalExpression (ordQ (N := N) L0 i j) :=
  .add (ordActE G L0 i j (!G.lowLeft))
    (.mul (ordGamE G L0 i j G.lowLeft)
      (.add
        (.mul (.constant (N.clockPower : ℝ))
          (.add (.coordinate (ordIxTie L0 i j (ordEndT (!G.lowLeft))))
            (.mul (.constant (-1)) (.coordinate (ordIxTie L0 i j (ordEndT G.lowLeft))))))
        (.mul (.constant (N.clockPower : ℝ))
          (.add (ordLogShE G L0 i j (!G.lowLeft))
            (.mul (.constant (-1)) (ordLogShE G L0 i j G.lowLeft))))))

private def ordDeltaE : TerminalExpression (ordQ (N := N) L0 i j) :=
  .mul (ordGamE G L0 i j G.lowLeft) (.inv (ordActE G L0 i j G.lowLeft))

private def ordRatioE : TerminalExpression (ordQ (N := N) L0 i j) :=
  .mul (ordOuterE G L0 i j) (.inv (ordActE G L0 i j (!G.lowLeft)))

private def ordAmpE (jj : Fin N.profiles.count) : TerminalExpression (ordQ (N := N) L0 i j) :=
  if (N.profiles.clockPower jj / N.clockPower : ℚ) < 0 then
    ordYE G L0 i j G.lowLeft jj
  else
    .mul (ordYE G L0 i j (!G.lowLeft) jj)
      (.analytic _ (ordPowOp (N.profiles.clockPower jj / N.clockPower : ℝ))
        (fun _ : Fin 1 => ordRatioE G L0 i j))

private def ordSlowAmpE : Fin (N.profiles.count + 1) → TerminalExpression (ordQ (N := N) L0 i j) :=
  Fin.lastCases (ordDeltaE G L0 i j) (ordAmpE G L0 i j)

private def ordLinE (e : Bool) : TerminalExpression (ordQ (N := N) L0 i j) :=
  .analytic _ (G.ordLinOp e) (ordArgE L0 i j e)

private def ordInputE : TerminalExpression (ordQ (N := N) L0 i j) :=
  ordLinE G L0 i j G.fwd

private def ordOutE : TerminalExpression (ordQ (N := N) L0 i j) :=
  ordLinE G L0 i j (!G.fwd)

private def ordSE : TerminalExpression (ordQ (N := N) L0 i j) :=
  .add (ordOuterE G L0 i j) (.mul (.constant (-1)) (ordActE G L0 i j G.lowLeft))

private def ordME : TerminalExpression (ordQ (N := N) L0 i j) :=
  .mul (ordSE G L0 i j) (.inv (ordActE G L0 i j G.lowLeft))

private def ordParamE (l : Fin N.factor.ordinaryCount) :
    TerminalExpression (ordQ (N := N) L0 i j) :=
  .coordinate (ordIxO L0 i j l)

private def ordTailE : Fin 2 → TerminalExpression (ordQ (N := N) L0 i j)
  | 0 => ordDeltaE G L0 i j
  | 1 => ordME G L0 i j

/-- Stable parameters `(ω, χ, δ, S / q)`. -/
private def ordEtaE : Fin (StDim N) → TerminalExpression (ordQ (N := N) L0 i j) :=
  Fin.append (Fin.append (ordParamE L0 i j) (ordSlowAmpE G L0 i j)) (ordTailE G L0 i j)

/-- Kernel slots `Fin.snoc (Fin.cons S η) v`. -/
private def ordKargE : Fin (StDim N + 1 + 1) → TerminalExpression (ordQ (N := N) L0 i j) :=
  Fin.snoc (Fin.cons (ordSE G L0 i j) (ordEtaE G L0 i j)) (ordInputE G L0 i j)

private def ordSlotE (q : Fin (StDim N + 1 + 1)) :
    TerminalExpression (ordQ (N := N) L0 i j) :=
  .coordinate (ordArgIdx L0 i j q)

private theorem ordActE_eval (e : Bool) (z : Space (ordDM (N := N) L0 i j)) :
    (ordActE G L0 i j e).eval z =
      nzAct Fm G.σ (z (ordIxB L0 i j)) (fun jj => z (ordIxC L0 i j jj))
        (fun l => z (ordIxO L0 i j l)) (z (ordIxTie L0 i j (ordEndT e)))
        (z (ordIxTie L0 i j (ordEndZ e))) := by
  simp [ordActE, ordBaseOp, ordShiftOp, ordArgE_eval, opOn, TerminalExpression.eval, supp1_sum,
    zArgLg, mkArg, ordEndC, ordEndρ, ordEndρ_pos, ordEndBall, nzAct, ordIxB, ordIxC, ordIxO,
    ordIxTie, ordIxP]

private theorem ordGamE_eval (e : Bool) (z : Space (ordDM (N := N) L0 i j)) :
    (ordGamE G L0 i j e).eval z =
      nzGam Fm G.σ (z (ordIxB L0 i j)) (fun jj => z (ordIxC L0 i j jj))
        (fun l => z (ordIxO L0 i j l)) (z (ordIxTie L0 i j (ordEndT e)))
        (z (ordIxTie L0 i j (ordEndZ e))) := by
  simp [ordGamE, ordRestOp, ordArgE_eval, opOn, TerminalExpression.eval, supp1_sum, zArgLg, mkArg,
    ordEndC, ordEndρ, ordEndρ_pos, ordEndBall, nzGam, ordIxB, ordIxC, ordIxO, ordIxTie, ordIxP]
  have hl : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hlam
  field_simp
  <;> ring

private theorem ordYE_eval (e : Bool) (jj : Fin N.profiles.count)
    (z : Space (ordDM (N := N) L0 i j)) :
    (ordYE G L0 i j e jj).eval z =
      nzY Fm (fun jj0 => z (ordIxC L0 i j jj0)) (fun l => z (ordIxO L0 i j l))
        (z (ordIxTie L0 i j (ordEndT e))) (z (ordIxTie L0 i j (ordEndZ e))) jj := by
  simp [ordYE, ordShiftOp, ordArgE_eval, opOn, TerminalExpression.eval, supp1_sum, zArgLg, mkArg,
    ordEndC, ordEndρ, ordEndρ_pos, ordEndBall, nzY, ordIxC, ordIxO, ordIxTie, ordIxP]

private theorem ordLogShE_eval (e : Bool) (z : Space (ordDM (N := N) L0 i j)) :
    (ordLogShE G L0 i j e).eval z =
      nzLogSh Fm (fun jj => z (ordIxC L0 i j jj)) (fun l => z (ordIxO L0 i j l))
        (z (ordIxTie L0 i j (ordEndT e))) (z (ordIxTie L0 i j (ordEndZ e))) := by
  simp [ordLogShE, ordLogShiftOp, ordArgE_eval, opOn, TerminalExpression.eval, supp1_sum, zArgLg,
    mkArg, ordEndC, ordEndρ, ordEndρ_pos, ordEndBall, nzLogSh, ordIxC, ordIxO, ordIxTie, ordIxP]

private theorem ordOuterE_eval (z : Space (ordDM (N := N) L0 i j)) :
    (ordOuterE G L0 i j).eval z =
      nzOuter Fm G.σ (z (ordIxB L0 i j)) (fun jj => z (ordIxC L0 i j jj))
        (fun l => z (ordIxO L0 i j l))
        (z (ordIxTie L0 i j (ordEndT G.lowLeft))) (z (ordIxTie L0 i j (ordEndZ G.lowLeft)))
        (z (ordIxTie L0 i j (ordEndT (!G.lowLeft))))
        (z (ordIxTie L0 i j (ordEndZ (!G.lowLeft)))) := by
  simp only [ordOuterE, TerminalExpression.eval, ordActE_eval, ordGamE_eval, ordLogShE_eval]
  unfold nzOuter
  ring

private theorem ordDeltaE_eval (z : Space (ordDM (N := N) L0 i j)) :
    (ordDeltaE G L0 i j).eval z =
      nzGam Fm G.σ (z (ordIxB L0 i j)) (fun jj => z (ordIxC L0 i j jj))
        (fun l => z (ordIxO L0 i j l))
        (z (ordIxTie L0 i j (ordEndT G.lowLeft))) (z (ordIxTie L0 i j (ordEndZ G.lowLeft))) /
      nzAct Fm G.σ (z (ordIxB L0 i j)) (fun jj => z (ordIxC L0 i j jj))
        (fun l => z (ordIxO L0 i j l))
        (z (ordIxTie L0 i j (ordEndT G.lowLeft))) (z (ordIxTie L0 i j (ordEndZ G.lowLeft))) := by
  simp [ordDeltaE, ordGamE_eval, ordActE_eval, TerminalExpression.eval, div_eq_mul_inv]

private theorem ordRatioE_eval (z : Space (ordDM (N := N) L0 i j)) :
    (ordRatioE G L0 i j).eval z =
      (ordOuterE G L0 i j).eval z / (ordActE G L0 i j (!G.lowLeft)).eval z := by
  simp [ordRatioE, TerminalExpression.eval, div_eq_mul_inv]

private theorem ordSlowAmpE_eval (z : Space (ordDM (N := N) L0 i j)) :
    (fun jj => (ordSlowAmpE G L0 i j jj).eval z) =
      nzAmp Fm G.σ (z (ordIxB L0 i j)) (fun jj => z (ordIxC L0 i j jj))
        (fun l => z (ordIxO L0 i j l))
        (z (ordIxTie L0 i j (ordEndT G.lowLeft))) (z (ordIxTie L0 i j (ordEndZ G.lowLeft)))
        (z (ordIxTie L0 i j (ordEndT (!G.lowLeft))))
        (z (ordIxTie L0 i j (ordEndZ (!G.lowLeft)))) := by
  funext jj
  refine Fin.lastCases ?_ (fun j0 => ?_) jj
  · simp only [ordSlowAmpE, Fin.lastCases_last, Fin.snoc_last, TerminalExpression.eval, nzAmp]
    exact ordDeltaE_eval G L0 i j z
  · simp only [ordSlowAmpE, Fin.lastCases_castSucc, Fin.snoc_castSucc, nzAmp]
    rw [ordAmpE]
    split_ifs
    · exact ordYE_eval G L0 i j G.lowLeft j0 z
    · change (ordYE G L0 i j (!G.lowLeft) j0).eval z *
          (ordPowOp (N.profiles.clockPower j0 / N.clockPower : ℝ)).value
            (fun _ : Fin 1 => (ordRatioE G L0 i j).eval z) = _
      rw [ordYE_eval, ordRatioE_eval, ordOuterE_eval, ordActE_eval]
      simp [ordPowOp, opOn, TerminalExpression.eval, div_eq_mul_inv]

private theorem ordLinE_eval (e : Bool) (z : Space (ordDM (N := N) L0 i j)) :
    (ordLinE G L0 i j e).eval z =
      Fm.lin (zArgLg N (fun jj => z (ordIxC L0 i j jj)) (fun l => z (ordIxO L0 i j l))
        (z (ordIxTie L0 i j (ordEndT e))) (z (ordIxTie L0 i j (ordEndZ e)))) := by
  simp [ordLinE, ordLinOp, ordArgE_eval, opOn, TerminalExpression.eval, zArgLg, mkArg, ordEndC,
    ordEndρ, ordEndρ_pos, ordEndBall, ordIxC, ordIxO, ordIxTie, ordIxP]

private theorem ordSE_eval (z : Space (ordDM (N := N) L0 i j)) :
    (ordSE G L0 i j).eval z =
      (ordOuterE G L0 i j).eval z - (ordActE G L0 i j G.lowLeft).eval z := by
  simp [ordSE, TerminalExpression.eval, sub_eq_add_neg]

private theorem ordME_eval (z : Space (ordDM (N := N) L0 i j)) :
    (ordME G L0 i j).eval z =
      ((ordOuterE G L0 i j).eval z - (ordActE G L0 i j G.lowLeft).eval z) /
        (ordActE G L0 i j G.lowLeft).eval z := by
  simp [ordME, ordSE_eval, TerminalExpression.eval, div_eq_mul_inv]

private theorem ord_stPoint_eq {m : ℕ} (q v : ℝ) (η : Space m) :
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

private theorem ordKargE_eval (z : Space (ordDM (N := N) L0 i j)) :
    (fun q => (ordKargE G L0 i j q).eval z) =
      stKargs Fm G.σ (z (ordIxB L0 i j)) (fun jj => z (ordIxC L0 i j jj))
        (fun l => z (ordIxO L0 i j l))
        (z (ordIxTie L0 i j (ordEndT G.lowLeft))) (z (ordIxTie L0 i j (ordEndZ G.lowLeft)))
        (z (ordIxTie L0 i j (ordEndT (!G.lowLeft))))
        (z (ordIxTie L0 i j (ordEndZ (!G.lowLeft))))
        (z (ordIxTie L0 i j (ordEndT G.fwd))) (z (ordIxTie L0 i j (ordEndZ G.fwd))) := by
  set Bz := z (ordIxB L0 i j)
  set Cz := fun jj => z (ordIxC L0 i j jj)
  set Oz := fun l => z (ordIxO L0 i j l)
  set lgl := z (ordIxTie L0 i j (ordEndT G.lowLeft))
  set zl := z (ordIxTie L0 i j (ordEndZ G.lowLeft))
  set lgh := z (ordIxTie L0 i j (ordEndT (!G.lowLeft)))
  set zh := z (ordIxTie L0 i j (ordEndZ (!G.lowLeft)))
  set lgf := z (ordIxTie L0 i j (ordEndT G.fwd))
  set zf := z (ordIxTie L0 i j (ordEndZ G.fwd))
  have hActL := ordActE_eval G L0 i j G.lowLeft z
  have hActH := ordActE_eval G L0 i j (!G.lowLeft) z
  have hOut := ordOuterE_eval G L0 i j z
  have hDel := ordDeltaE_eval G L0 i j z
  have hAmp := ordSlowAmpE_eval G L0 i j z
  have hIn := ordLinE_eval G L0 i j G.fwd z
  have hSE := ordSE_eval G L0 i j z
  have hME := ordME_eval G L0 i j z
  rw [stKargs, stOfAdd, nzKargs, ord_stPoint_eq]
  obtain ⟨hq, hQ, hδ, hχ, hv, hω⟩ := addPoint_blocks
    (nzAct Fm G.σ Bz Cz Oz lgl zl) (nzOuter Fm G.σ Bz Cz Oz lgl zl lgh zh)
    (nzGam Fm G.σ Bz Cz Oz lgl zl / nzAct Fm G.σ Bz Cz Oz lgl zl)
    (nzAmp Fm G.σ Bz Cz Oz lgl zl lgh zh) (Fm.lin (zArgLg N Cz Oz lgf zf)) Oz
  simp only [hq, hQ, hδ, hχ, hv, hω]
  rw [div_eq_mul_inv]
  funext q
  refine Fin.lastCases ?_ (fun q => ?_) q
  · simp only [ordKargE, Fin.snoc_last, ordInputE]
    exact hIn
  · refine Fin.cases ?_ (fun q => ?_) q
    · simp only [ordKargE, Fin.snoc_castSucc, Fin.cons_zero]
      rw [hSE, hOut, hActL]
    · simp only [ordKargE, Fin.snoc_castSucc, Fin.cons_succ]
      refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · refine Fin.addCases (fun l => ?_) (fun jj => ?_) q
        · simp only [ordEtaE, Fin.append_left, ordParamE, TerminalExpression.eval, slowActionParameter]
          rfl
        · simp only [ordEtaE, Fin.append_left, Fin.append_right, slowActionParameter]
          exact congrFun hAmp jj
      · fin_cases q
        · simp only [ordEtaE, Fin.append_right, ordTailE, slowActionParameter]
          exact hDel
        · simp only [ordEtaE, Fin.append_right, ordTailE, slowActionParameter]
          rw [hME, hOut, hActL, div_eq_mul_inv]
          simp [Matrix.cons_val_one, Matrix.cons_val_zero]

private theorem ordOutE_eval (z : Space (ordDM (N := N) L0 i j)) :
    (ordOutE G L0 i j).eval z =
      Fm.lin (zArgLg N (fun jj => z (ordIxC L0 i j jj)) (fun l => z (ordIxO L0 i j l))
        (z (ordIxTie L0 i j (ordEndT (!G.fwd)))) (z (ordIxTie L0 i j (ordEndZ (!G.fwd))))) := by
  simp [ordOutE, ordLinE_eval]

private theorem ordAct_reg {z : Space (ordDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (ordArgE L0 i j e l).eval z) ∈ ball (G.ordEndC e) (G.ordEndρ e)) :
    (ordActE G L0 i j e).RegularAt z := by
  have hA : ∀ l, (ordArgE L0 i j e l).RegularAt z := fun l => ordArgE_reg L0 i j e z l
  have hbase : (fun l => (ordArgE L0 i j e l).eval z) ∈
      ball (ordBaseOp G e).center (ordBaseOp G e).radius := by
    simpa [ordBaseOp, opOn] using he
  have hshift : (fun l => (ordArgE L0 i j e l).eval z) ∈
      ball (ordShiftOp G e (N.clockPower : ℝ)).center (ordShiftOp G e (N.clockPower : ℝ)).radius := by
    simpa [ordShiftOp, opOn] using he
  simp only [ordActE, TerminalExpression.RegularAt]
  exact ⟨⟨trivial, ⟨hA, hbase⟩⟩, ⟨trivial, ⟨hA, hshift⟩⟩⟩

private theorem ordGam_reg {z : Space (ordDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (ordArgE L0 i j e l).eval z) ∈ ball (G.ordEndC e) (G.ordEndρ e)) :
    (ordGamE G L0 i j e).RegularAt z := by
  have hA : ∀ l, (ordArgE L0 i j e l).RegularAt z := fun l => ordArgE_reg L0 i j e z l
  have hrest : (fun l => (ordArgE L0 i j e l).eval z) ∈
      ball (ordRestOp G e).center (ordRestOp G e).radius := by
    simpa [ordRestOp, opOn] using he
  simp only [ordGamE, TerminalExpression.RegularAt]
  exact ⟨trivial, ⟨trivial, ⟨trivial, ⟨hA, hrest⟩⟩⟩⟩

private theorem ordYE_reg {z : Space (ordDM (N := N) L0 i j)} {e : Bool}
    (jj : Fin N.profiles.count)
    (he : (fun l => (ordArgE L0 i j e l).eval z) ∈ ball (G.ordEndC e) (G.ordEndρ e)) :
    (ordYE G L0 i j e jj).RegularAt z := by
  have hA : ∀ l, (ordArgE L0 i j e l).RegularAt z := fun l => ordArgE_reg L0 i j e z l
  have hshift : (fun l => (ordArgE L0 i j e l).eval z) ∈
      ball (ordShiftOp G e (N.profiles.clockPower jj : ℝ)).center
        (ordShiftOp G e (N.profiles.clockPower jj : ℝ)).radius := by
    simpa [ordShiftOp, opOn] using he
  simp only [ordYE, TerminalExpression.RegularAt]
  exact ⟨⟨trivial, trivial⟩, ⟨hA, hshift⟩⟩

private theorem ordLogSh_reg {z : Space (ordDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (ordArgE L0 i j e l).eval z) ∈ ball (G.ordEndC e) (G.ordEndρ e)) :
    (ordLogShE G L0 i j e).RegularAt z := by
  have hA : ∀ l, (ordArgE L0 i j e l).RegularAt z := fun l => ordArgE_reg L0 i j e z l
  have hlog : (fun l => (ordArgE L0 i j e l).eval z) ∈
      ball (ordLogShiftOp G e).center (ordLogShiftOp G e).radius := by
    simpa [ordLogShiftOp, opOn] using he
  simp only [ordLogShE, TerminalExpression.RegularAt]
  exact ⟨hA, hlog⟩

private theorem ordLin_reg {z : Space (ordDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (ordArgE L0 i j e l).eval z) ∈ ball (G.ordEndC e) (G.ordEndρ e)) :
    (ordLinE G L0 i j e).RegularAt z := by
  have hA : ∀ l, (ordArgE L0 i j e l).RegularAt z := fun l => ordArgE_reg L0 i j e z l
  have hlin : (fun l => (ordArgE L0 i j e l).eval z) ∈
      ball (ordLinOp G e).center (ordLinOp G e).radius := by
    simpa [ordLinOp, opOn] using he
  simp only [ordLinE, TerminalExpression.RegularAt]
  exact ⟨hA, hlin⟩

private theorem ordAct_pos {z : Space (ordDM (N := N) L0 i j)} {e : Bool}
    (he : (fun l => (ordArgE L0 i j e l).eval z) ∈ ball (G.ordEndC e) (G.ordEndρ e))
    (hB : 0 < z (ordIxB L0 i j)) : 0 < (ordActE G L0 i j e).eval z := by
  rw [ordActE_eval]
  have he' : (fun l => (ordArgE L0 i j e l).eval z) ∈ ball (G.ordEndC e) (2 * G.ordEndρ e) :=
    ball_subset_ball (by linarith [G.ordEndρ_pos e]) he
  have harg := ordArgE_eval L0 i j e z
  have he'' : zArgLg N (fun jj => z (ordIxC L0 i j jj)) (fun l => z (ordIxO L0 i j l))
      (z (ordIxTie L0 i j (ordEndT e))) (z (ordIxTie L0 i j (ordEndZ e))) ∈
      ball (G.ordEndC e) (2 * G.ordEndρ e) := by
    rw [← harg]
    exact he'
  have hd := G.ordEndBall e he''
  have hs : 0 < G.σ * Fm.base (zArgLg N (fun jj => z (ordIxC L0 i j jj))
      (fun l => z (ordIxO L0 i j l)) (z (ordIxTie L0 i j (ordEndT e)))
      (z (ordIxTie L0 i j (ordEndZ e)))) := by
    cases e
    · simpa [ordEndC, ordEndρ] using G.sign_R _ he''
    · simpa [ordEndC, ordEndρ] using G.sign_L _ he''
  have hshift := Fm.shift_pos _ hd
  exact mul_pos (mul_pos hB hs) (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hshift _))

private theorem ordOuter_reg {z : Space (ordDM (N := N) L0 i j)}
    (hl : (fun l => (ordArgE L0 i j G.lowLeft l).eval z) ∈
      ball (G.ordEndC G.lowLeft) (G.ordEndρ G.lowLeft))
    (hh : (fun l => (ordArgE L0 i j (!G.lowLeft) l).eval z) ∈
      ball (G.ordEndC (!G.lowLeft)) (G.ordEndρ (!G.lowLeft))) :
    (ordOuterE G L0 i j).RegularAt z := by
  have hlogL := ordLogSh_reg G L0 i j (e := G.lowLeft) hl
  have hlogH := ordLogSh_reg G L0 i j (e := !G.lowLeft) hh
  have hγ := ordGam_reg G L0 i j (e := G.lowLeft) hl
  have ha := ordAct_reg G L0 i j (e := !G.lowLeft) hh
  simp only [ordOuterE, TerminalExpression.RegularAt]
  exact ⟨ha, ⟨hγ, ⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, ⟨trivial, ⟨hlogH, ⟨trivial, hlogL⟩⟩⟩⟩⟩⟩

private theorem ordDelta_reg {z : Space (ordDM (N := N) L0 i j)}
    (hl : (fun l => (ordArgE L0 i j G.lowLeft l).eval z) ∈
      ball (G.ordEndC G.lowLeft) (G.ordEndρ G.lowLeft))
    (hB : 0 < z (ordIxB L0 i j)) : (ordDeltaE G L0 i j).RegularAt z := by
  have hγ := ordGam_reg G L0 i j (e := G.lowLeft) hl
  have ha := ordAct_reg G L0 i j (e := G.lowLeft) hl
  have hne := (ordAct_pos G L0 i j (e := G.lowLeft) hl hB).ne'
  simp only [ordDeltaE, TerminalExpression.RegularAt]
  exact ⟨hγ, ⟨ha, hne⟩⟩

private theorem ordRatio_reg {z : Space (ordDM (N := N) L0 i j)}
    (hl : (fun l => (ordArgE L0 i j G.lowLeft l).eval z) ∈
      ball (G.ordEndC G.lowLeft) (G.ordEndρ G.lowLeft))
    (hh : (fun l => (ordArgE L0 i j (!G.lowLeft) l).eval z) ∈
      ball (G.ordEndC (!G.lowLeft)) (G.ordEndρ (!G.lowLeft)))
    (hB : 0 < z (ordIxB L0 i j)) : (ordRatioE G L0 i j).RegularAt z := by
  have ho := ordOuter_reg G L0 i j hl hh
  have ha := ordAct_reg G L0 i j (e := !G.lowLeft) hh
  have hne := (ordAct_pos G L0 i j (e := !G.lowLeft) hh hB).ne'
  simp only [ordRatioE, TerminalExpression.RegularAt]
  exact ⟨ho, ⟨ha, hne⟩⟩

private theorem ordSE_reg {z : Space (ordDM (N := N) L0 i j)}
    (hl : (fun l => (ordArgE L0 i j G.lowLeft l).eval z) ∈
      ball (G.ordEndC G.lowLeft) (G.ordEndρ G.lowLeft))
    (hh : (fun l => (ordArgE L0 i j (!G.lowLeft) l).eval z) ∈
      ball (G.ordEndC (!G.lowLeft)) (G.ordEndρ (!G.lowLeft))) :
    (ordSE G L0 i j).RegularAt z := by
  simp only [ordSE, TerminalExpression.RegularAt]
  exact ⟨ordOuter_reg G L0 i j hl hh, ⟨trivial, ordAct_reg G L0 i j (e := G.lowLeft) hl⟩⟩

private theorem ordME_reg {z : Space (ordDM (N := N) L0 i j)}
    (hl : (fun l => (ordArgE L0 i j G.lowLeft l).eval z) ∈
      ball (G.ordEndC G.lowLeft) (G.ordEndρ G.lowLeft))
    (hh : (fun l => (ordArgE L0 i j (!G.lowLeft) l).eval z) ∈
      ball (G.ordEndC (!G.lowLeft)) (G.ordEndρ (!G.lowLeft)))
    (hB : 0 < z (ordIxB L0 i j)) : (ordME G L0 i j).RegularAt z := by
  have hS := ordSE_reg G L0 i j hl hh
  have ha := ordAct_reg G L0 i j (e := G.lowLeft) hl
  have hne := (ordAct_pos G L0 i j (e := G.lowLeft) hl hB).ne'
  simp only [ordME, TerminalExpression.RegularAt]
  exact ⟨hS, ⟨ha, hne⟩⟩

private theorem ordAmp_reg {z : Space (ordDM (N := N) L0 i j)} (jj : Fin N.profiles.count)
    (hl : (fun l => (ordArgE L0 i j G.lowLeft l).eval z) ∈
      ball (G.ordEndC G.lowLeft) (G.ordEndρ G.lowLeft))
    (hh : (fun l => (ordArgE L0 i j (!G.lowLeft) l).eval z) ∈
      ball (G.ordEndC (!G.lowLeft)) (G.ordEndρ (!G.lowLeft)))
    (hB : 0 < z (ordIxB L0 i j))
    (hr : (fun _ : Fin 1 => (ordRatioE G L0 i j).eval z) ∈ ball (fun _ : Fin 1 => (1 : ℝ)) (1 / 2)) :
    (ordAmpE G L0 i j jj).RegularAt z := by
  have hpow : (fun _ : Fin 1 => (ordRatioE G L0 i j).eval z) ∈
      ball (ordPowOp (N.profiles.clockPower jj / N.clockPower : ℝ)).center
        (ordPowOp (N.profiles.clockPower jj / N.clockPower : ℝ)).radius := by
    simpa [ordPowOp, opOn] using hr
  simp only [ordAmpE]
  split_ifs with hneg
  · exact ordYE_reg G L0 i j jj (e := G.lowLeft) hl
  · exact ⟨ordYE_reg G L0 i j jj (e := !G.lowLeft) hh,
      ⟨fun _ => ordRatio_reg G L0 i j hl hh hB, hpow⟩⟩

private theorem ordFwdBall {z : Space (ordDM (N := N) L0 i j)}
    (hl : (fun l => (ordArgE L0 i j G.lowLeft l).eval z) ∈
      ball (G.ordEndC G.lowLeft) (G.ordEndρ G.lowLeft))
    (hh : (fun l => (ordArgE L0 i j (!G.lowLeft) l).eval z) ∈
      ball (G.ordEndC (!G.lowLeft)) (G.ordEndρ (!G.lowLeft))) :
    (fun l => (ordArgE L0 i j G.fwd l).eval z) ∈ ball (G.ordEndC G.fwd) (G.ordEndρ G.fwd) := by
  cases hL : G.lowLeft <;> cases hF : G.fwd
  · simpa [hL, hF, ordEndC, ordEndρ] using hl
  · simpa [hL, hF, ordEndC, ordEndρ] using hh
  · simpa [hL, hF, ordEndC, ordEndρ] using hh
  · simpa [hL, hF, ordEndC, ordEndρ] using hl

private theorem ordBackBall {z : Space (ordDM (N := N) L0 i j)}
    (hl : (fun l => (ordArgE L0 i j G.lowLeft l).eval z) ∈
      ball (G.ordEndC G.lowLeft) (G.ordEndρ G.lowLeft))
    (hh : (fun l => (ordArgE L0 i j (!G.lowLeft) l).eval z) ∈
      ball (G.ordEndC (!G.lowLeft)) (G.ordEndρ (!G.lowLeft))) :
    (fun l => (ordArgE L0 i j (!G.fwd) l).eval z) ∈
      ball (G.ordEndC (!G.fwd)) (G.ordEndρ (!G.fwd)) := by
  cases hL : G.lowLeft <;> cases hF : G.fwd
  · simpa [hL, hF, ordEndC, ordEndρ] using hh
  · simpa [hL, hF, ordEndC, ordEndρ] using hl
  · simpa [hL, hF, ordEndC, ordEndρ] using hl
  · simpa [hL, hF, ordEndC, ordEndρ] using hh

private def ordPre : Set (Space (ordDM (N := N) L0 i j)) :=
  {z | (fun l => (ordArgE L0 i j G.lowLeft l).eval z) ∈
      ball (G.ordEndC G.lowLeft) (G.ordEndρ G.lowLeft) ∧
    (fun l => (ordArgE L0 i j (!G.lowLeft) l).eval z) ∈
      ball (G.ordEndC (!G.lowLeft)) (G.ordEndρ (!G.lowLeft)) ∧
    0 < z (ordIxB L0 i j)}

private def ordExt : Set (Space (ordDM (N := N) L0 i j)) :=
  {z | z ∈ ordPre G L0 i j ∧
    (fun _ : Fin 1 => (ordRatioE G L0 i j).eval z) ∈ ball (fun _ : Fin 1 => (1 : ℝ)) (1 / 2) ∧
    0 < (ordActE G L0 i j (!G.lowLeft)).eval z - (ordActE G L0 i j G.lowLeft).eval z ∧
    0 < (ordOuterE G L0 i j).eval z - (ordActE G L0 i j G.lowLeft).eval z}

private def ordGapE : TerminalExpression (ordQ (N := N) L0 i j) :=
  .add (ordActE G L0 i j (!G.lowLeft)) (.mul (.constant (-1)) (ordActE G L0 i j G.lowLeft))

private def ordLenE : TerminalExpression (ordQ (N := N) L0 i j) :=
  .add (ordOuterE G L0 i j) (.mul (.constant (-1)) (ordActE G L0 i j G.lowLeft))

private theorem ordGapE_eval (z : Space (ordDM (N := N) L0 i j)) :
    (ordGapE G L0 i j).eval z =
      (ordActE G L0 i j (!G.lowLeft)).eval z - (ordActE G L0 i j G.lowLeft).eval z := by
  simp [ordGapE, TerminalExpression.eval, sub_eq_add_neg]

private theorem ordLenE_eval (z : Space (ordDM (N := N) L0 i j)) :
    (ordLenE G L0 i j).eval z =
      (ordOuterE G L0 i j).eval z - (ordActE G L0 i j G.lowLeft).eval z := by
  simp [ordLenE, TerminalExpression.eval, sub_eq_add_neg]

private theorem ordArg_cont (e : Bool) :
    Continuous (fun z : Space (ordDM (N := N) L0 i j) =>
      fun l => (ordArgE L0 i j e l).eval z) := by
  apply continuous_pi
  intro l
  exact continuous_iff_continuousAt.mpr fun z =>
    (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (ordArgE_reg L0 i j e z l)).continuousAt

private theorem ordPre_open : IsOpen (ordPre G L0 i j) := by
  have hB : IsOpen {z : Space (ordDM (N := N) L0 i j) | 0 < z (ordIxB L0 i j)} :=
    isOpen_lt continuous_const (continuous_apply _)
  exact (isOpen_ball.preimage (ordArg_cont L0 i j G.lowLeft)).inter
    ((isOpen_ball.preimage (ordArg_cont L0 i j (!G.lowLeft))).inter hB)

private theorem ordRatio_contOn :
    ContinuousOn (fun z => fun _ : Fin 1 => (ordRatioE G L0 i j).eval z) (ordPre G L0 i j) := by
  apply continuousOn_pi.mpr
  intro q z hz
  exact (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (ordRatio_reg G L0 i j hz.1 hz.2.1 hz.2.2)).continuousAt.continuousWithinAt

private theorem ordGap_contOn :
    ContinuousOn (fun z => (ordGapE G L0 i j).eval z) (ordPre G L0 i j) := by
  intro z hz
  exact (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (by
      simp only [ordGapE, TerminalExpression.RegularAt]
      exact ⟨ordAct_reg G L0 i j (e := !G.lowLeft) hz.2.1,
        ⟨trivial, ordAct_reg G L0 i j (e := G.lowLeft) hz.1⟩⟩)).continuousAt.continuousWithinAt

private theorem ordLen_contOn :
    ContinuousOn (fun z => (ordLenE G L0 i j).eval z) (ordPre G L0 i j) := by
  intro z hz
  exact (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (by
      simp only [ordLenE, TerminalExpression.RegularAt]
      exact ⟨ordOuter_reg G L0 i j hz.1 hz.2.1,
        ⟨trivial, ordAct_reg G L0 i j (e := G.lowLeft) hz.1⟩⟩)).continuousAt.continuousWithinAt

private theorem ordExt_open : IsOpen (ordExt G L0 i j) := by
  have h1 := (ordRatio_contOn G L0 i j).isOpen_inter_preimage (ordPre_open G L0 i j)
    (isOpen_ball (x := fun _ : Fin 1 => (1 : ℝ)) (ε := (1 / 2 : ℝ)))
  have h2 := (ordGap_contOn G L0 i j).isOpen_inter_preimage (ordPre_open G L0 i j)
    (isOpen_Ioi (a := (0 : ℝ)))
  have h3 := (ordLen_contOn G L0 i j).isOpen_inter_preimage (ordPre_open G L0 i j)
    (isOpen_Ioi (a := (0 : ℝ)))
  convert ((h1.inter h2).inter h3) using 1
  ext z
  simp only [ordExt, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, ordGapE_eval, ordLenE_eval]
  tauto

private abbrev OrdExtIx :=
  (Fin (N.factor.ordinaryCount + N.profiles.count + 1) × Bool) ⊕
    ((Fin (N.factor.ordinaryCount + N.profiles.count + 1) × Bool) ⊕
      (Fin 1 ⊕ ((Fin 1 × Bool) ⊕ Fin 2)))

private def ordExtM : OrdExtIx (N := N) → TerminalExpression (ordQ (N := N) L0 i j)
  | .inl ι => ballM (ordArgE L0 i j G.lowLeft) (G.ordEndC G.lowLeft) (G.ordEndρ G.lowLeft) ι
  | .inr (.inl ι) =>
      ballM (ordArgE L0 i j (!G.lowLeft)) (G.ordEndC (!G.lowLeft)) (G.ordEndρ (!G.lowLeft)) ι
  | .inr (.inr (.inl _)) => .coordinate (ordIxB L0 i j)
  | .inr (.inr (.inr (.inl ι))) =>
      ballM (fun _ : Fin 1 => ordRatioE G L0 i j) (fun _ : Fin 1 => 1) (1 / 2) ι
  | .inr (.inr (.inr (.inr k))) =>
      match k with
      | 0 => ordGapE G L0 i j
      | 1 => ordLenE G L0 i j

private theorem ordExtM_gap :
    ordExtM G L0 i j (.inr (.inr (.inr (.inr 0)))) = ordGapE G L0 i j := by
  simp [ordExtM]

private theorem ordExtM_len :
    ordExtM G L0 i j (.inr (.inr (.inr (.inr 1)))) = ordLenE G L0 i j := by
  simp [ordExtM]

private theorem ordExtM_reg {z : Space (ordDM (N := N) L0 i j)} (hz : z ∈ ordExt G L0 i j)
    (ι : OrdExtIx (N := N)) : (ordExtM G L0 i j ι).RegularAt z := by
  rcases ι with ι | ι | ι | ι | k
  · exact ballM_reg _ _ _ z (fun l => ordArgE_reg L0 i j G.lowLeft z l) ι
  · exact ballM_reg _ _ _ z (fun l => ordArgE_reg L0 i j (!G.lowLeft) z l) ι
  · trivial
  · exact ballM_reg _ _ _ z (fun _ => ordRatio_reg G L0 i j hz.1.1 hz.1.2.1 hz.1.2.2) ι
  · fin_cases k
    · simp only [ordExtM, ordGapE, TerminalExpression.RegularAt]
      exact ⟨ordAct_reg G L0 i j (e := !G.lowLeft) hz.1.2.1,
        ⟨trivial, ordAct_reg G L0 i j (e := G.lowLeft) hz.1.1⟩⟩
    · simp only [ordExtM, ordLenE, TerminalExpression.RegularAt]
      exact ⟨ordOuter_reg G L0 i j hz.1.1 hz.1.2.1,
        ⟨trivial, ordAct_reg G L0 i j (e := G.lowLeft) hz.1.1⟩⟩

private theorem ordExtM_pos {z : Space (ordDM (N := N) L0 i j)} (hz : z ∈ ordExt G L0 i j)
    (ι : OrdExtIx (N := N)) : 0 < (ordExtM G L0 i j ι).eval z := by
  rcases ι with ι | ι | ι | ι | k
  · exact (ballM_iff _ _ (G.ordEndρ_pos G.lowLeft) z).mpr hz.1.1 ι
  · exact (ballM_iff _ _ (G.ordEndρ_pos (!G.lowLeft)) z).mpr hz.1.2.1 ι
  · exact hz.1.2.2
  · exact (ballM_iff _ _ (by norm_num : (0 : ℝ) < 1 / 2) z).mpr hz.2.1 ι
  · fin_cases k
    · simpa only [ordExtM, ordGapE_eval] using hz.2.2.1
    · simpa only [ordExtM, ordLenE_eval] using hz.2.2.2

private theorem ordExt_complete (zs : ℕ → Space (ordDM (N := N) L0 i j))
    (b : Space (ordDM (N := N) L0 i j)) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι : OrdExtIx (N := N), ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (ordExtM G L0 i j ι).eval (zs n)) :
    b ∈ ordExt G L0 i j := by
  have hleft : (fun l => (ordArgE L0 i j G.lowLeft l).eval b) ∈
      ball (G.ordEndC G.lowLeft) (G.ordEndρ G.lowLeft) := by
    apply (ballM_iff _ _ (G.ordEndρ_pos G.lowLeft) b).mp
    intro ι
    obtain ⟨c, hc, h⟩ := hm (.inl ι)
    exact pos_of_limit (ballM_contAt _ _ _ b (fun l => ordArgE_reg L0 i j G.lowLeft b l) ι) hlim
      ⟨c, hc, fun n => by simpa [ordExtM] using h n⟩
  have hright : (fun l => (ordArgE L0 i j (!G.lowLeft) l).eval b) ∈
      ball (G.ordEndC (!G.lowLeft)) (G.ordEndρ (!G.lowLeft)) := by
    apply (ballM_iff _ _ (G.ordEndρ_pos (!G.lowLeft)) b).mp
    intro ι
    obtain ⟨c, hc, h⟩ := hm (.inr (.inl ι))
    exact pos_of_limit (ballM_contAt _ _ _ b (fun l => ordArgE_reg L0 i j (!G.lowLeft) b l) ι) hlim
      ⟨c, hc, fun n => by simpa [ordExtM] using h n⟩
  obtain ⟨cB, hcB, hB⟩ := hm (.inr (.inr (.inl 0)))
  have hBlim : 0 < b (ordIxB L0 i j) :=
    pos_of_limit (continuous_apply _).continuousAt hlim
      ⟨cB, hcB, fun n => by simpa [ordExtM, TerminalExpression.eval] using hB n⟩
  have hpre : b ∈ ordPre G L0 i j := ⟨hleft, hright, hBlim⟩
  have hratio : (fun _ : Fin 1 => (ordRatioE G L0 i j).eval b) ∈
      ball (fun _ : Fin 1 => (1 : ℝ)) (1 / 2) := by
    apply (ballM_iff _ _ (by norm_num : (0 : ℝ) < 1 / 2) b).mp
    intro ι
    obtain ⟨c, hc, h⟩ := hm (.inr (.inr (.inr (.inl ι))))
    exact pos_of_limit (ballM_contAt _ _ _ b
      (fun _ => ordRatio_reg G L0 i j hleft hright hBlim) ι) hlim
      ⟨c, hc, fun n => by simpa [ordExtM] using h n⟩
  have hgap : 0 < (ordGapE G L0 i j).eval b := by
    obtain ⟨c, hc, h⟩ := hm (.inr (.inr (.inr (.inr 0))))
    exact pos_of_limit (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (by
        simp only [ordGapE, TerminalExpression.RegularAt]
        exact ⟨ordAct_reg G L0 i j (e := !G.lowLeft) hright,
          ⟨trivial, ordAct_reg G L0 i j (e := G.lowLeft) hleft⟩⟩)).continuousAt hlim
      ⟨c, hc, fun n => by simpa only [ordExtM_gap] using h n⟩
  have hlen : 0 < (ordLenE G L0 i j).eval b := by
    obtain ⟨c, hc, h⟩ := hm (.inr (.inr (.inr (.inr 1))))
    exact pos_of_limit (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (by
        simp only [ordLenE, TerminalExpression.RegularAt]
        exact ⟨ordOuter_reg G L0 i j hleft hright,
          ⟨trivial, ordAct_reg G L0 i j (e := G.lowLeft) hleft⟩⟩)).continuousAt hlim
      ⟨c, hc, fun n => by simpa only [ordExtM_len] using h n⟩
  refine ⟨hpre, hratio, ?_, ?_⟩
  · simpa [ordGapE_eval] using hgap
  · simpa [ordLenE_eval] using hlen

private def ordAdm : Set (Space (ordDM (N := N) L0 i j)) :=
  {z | (fun q => z (ordArgIdx L0 i j q)) ∈ ball G.c₀ G.r₀}

private theorem ordSlot_reg (z : Space (ordDM (N := N) L0 i j)) (q : Fin (StDim N + 1 + 1)) :
    (ordSlotE L0 i j q).RegularAt z := by
  simp [ordSlotE, TerminalExpression.RegularAt]

private abbrev OrdAdmIx := Fin (StDim N + 1 + 1) × Bool

private def ordAdmM : OrdAdmIx (N := N) → TerminalExpression (ordQ (N := N) L0 i j) :=
  ballM (ordSlotE L0 i j) G.c₀ G.r₀

private theorem ordAdm_iff (z : Space (ordDM (N := N) L0 i j)) :
    z ∈ ordAdm G L0 i j ↔ (fun q => z (ordArgIdx L0 i j q)) ∈ ball G.c₀ G.r₀ := by
  simp [ordAdm]

private theorem ordAdmM_iff (z : Space (ordDM (N := N) L0 i j)) :
    (∀ ι, 0 < (ordAdmM G L0 i j ι).eval z) ↔ z ∈ ordAdm G L0 i j := by
  rw [ordAdm_iff]
  simpa [ordAdmM, ordSlotE, TerminalExpression.eval] using
    (ballM_iff (ordSlotE L0 i j) G.c₀ G.r₀_pos z)

private theorem ordAdm_open : IsOpen (ordAdm G L0 i j) := by
  have hc : Continuous (fun z : Space (ordDM (N := N) L0 i j) =>
      fun q => z (ordArgIdx L0 i j q)) := by
    apply continuous_pi
    intro q
    exact continuous_apply _
  exact isOpen_ball.preimage hc

private theorem ordAdm_complete (zs : ℕ → Space (ordDM (N := N) L0 i j))
    (b : Space (ordDM (N := N) L0 i j)) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι : OrdAdmIx (N := N), ∃ c : ℝ, 0 < c ∧ ∀ n,
      c ≤ (ordAdmM G L0 i j ι).eval (zs n)) : b ∈ ordAdm G L0 i j := by
  rw [← ordAdmM_iff]
  intro ι
  obtain ⟨c, hc, h⟩ := hm ι
  exact pos_of_limit (ballM_contAt _ _ _ b (fun l => ordSlot_reg L0 i j b l) ι) hlim ⟨c, hc, h⟩

private theorem ordKargE_reg {z : Space (ordDM (N := N) L0 i j)} (hz : z ∈ ordExt G L0 i j)
    (q : Fin (StDim N + 1 + 1)) : (ordKargE G L0 i j q).RegularAt z := by
  have hl := hz.1.1
  have hh := hz.1.2.1
  have hB := hz.1.2.2
  have hr := hz.2.1
  have hAmp : ∀ jj, (ordAmpE G L0 i j jj).RegularAt z :=
    fun jj => ordAmp_reg G L0 i j jj hl hh hB hr
  have hDelta := ordDelta_reg G L0 i j hl hB
  have hfwd := ordFwdBall G L0 i j hl hh
  refine Fin.lastCases ?_ (fun q => ?_) q
  · simp only [ordKargE, Fin.snoc_last, ordInputE]
    exact ordLin_reg G L0 i j (e := G.fwd) hfwd
  · refine Fin.cases ?_ (fun q => ?_) q
    · simp only [ordKargE, Fin.snoc_castSucc, Fin.cons_zero]
      exact ordSE_reg G L0 i j hl hh
    · simp only [ordKargE, Fin.snoc_castSucc, Fin.cons_succ]
      refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · refine Fin.addCases (fun l => ?_) (fun jj => ?_) q
        · simp only [ordEtaE, Fin.append_left, ordParamE, TerminalExpression.RegularAt]
        · simp only [ordEtaE, Fin.append_left, Fin.append_right, ordSlowAmpE]
          refine Fin.lastCases ?_ (fun j0 => ?_) jj
          · simp only [Fin.lastCases_last]; exact hDelta
          · simp only [Fin.lastCases_castSucc]; exact hAmp j0
      · fin_cases q
        · simp only [ordEtaE, Fin.append_right, ordTailE]
          exact hDelta
        · simp only [ordEtaE, Fin.append_right, ordTailE]
          exact ordME_reg G L0 i j hl hh hB

private theorem ordOutE_reg {z : Space (ordDM (N := N) L0 i j)} (hz : z ∈ ordExt G L0 i j) :
    (ordOutE G L0 i j).RegularAt z := by
  simp only [ordOutE]
  exact ordLin_reg G L0 i j (e := !G.fwd) (ordBackBall G L0 i j hz.1.1 hz.1.2.1)

private def ordTP (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4) :
    Space (ordDM (N := N) L0 i j) :=
  tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
    xp e
    (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
    (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
    (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
      (Fin.append xp e)) 0 0

private theorem ordTP_ties (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    (ordTP L0 i j xp e) (ordIxTie L0 i j 0) = Real.log (rdClockL L0 _ _ i (Fin.append xp e)) ∧
    (ordTP L0 i j xp e) (ordIxTie L0 i j 1) = rdStateL L0 _ _ i (Fin.append xp e) ∧
    (ordTP L0 i j xp e) (ordIxTie L0 i j 2) = Real.log (rdClockR L0 _ _ j (Fin.append xp e)) ∧
    (ordTP L0 i j xp e) (ordIxTie L0 i j 3) = rdStateR L0 _ _ j (Fin.append xp e) := by
  simp only [ordTP, ordIxTie, tgPt_tie, boxTie_lgv]
  simp [stageInv]

private theorem ordTP_params (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    (ordTP L0 i j xp e) (ordIxB L0 i j) = rdB L0 _ _ (Fin.append xp e) ∧
    (fun jj => (ordTP L0 i j xp e) (ordIxC L0 i j jj)) = rdC L0 _ _ (Fin.append xp e) ∧
    (fun l => (ordTP L0 i j xp e) (ordIxO L0 i j l)) = rdO L0 _ _ (Fin.append xp e) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ordTP, ordIxB, ordIxP, tgPt_p, rdB]
  · funext jj
    simp [ordTP, ordIxC, ordIxP, tgPt_p, rdC]
  · funext l
    simp [ordTP, ordIxO, ordIxP, tgPt_p, rdO]

private theorem ordTP_end (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (b : Bool) :
    (ordTP L0 i j xp e) (ordIxTie L0 i j (ordEndT b)) =
      Real.log (if b then rdClockL L0 _ _ i (Fin.append xp e) else
        rdClockR L0 _ _ j (Fin.append xp e)) ∧
    (ordTP L0 i j xp e) (ordIxTie L0 i j (ordEndZ b)) =
      (if b then rdStateL L0 _ _ i (Fin.append xp e) else
        rdStateR L0 _ _ j (Fin.append xp e)) := by
  obtain ⟨h0, h1, h2, h3⟩ := ordTP_ties L0 i j xp e
  cases b
  · simpa [ordEndT, ordEndZ] using And.intro h2 h3
  · simpa [ordEndT, ordEndZ] using And.intro h0 h1

private theorem ordArg_actual (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (b : Bool) :
    (fun l => (ordArgE L0 i j b l).eval (ordTP L0 i j xp e)) =
      if b then NzAddData.argL L0 i (Fin.append xp e) else
        NzAddData.argR L0 j (Fin.append xp e) := by
  rw [ordArgE_eval]
  obtain ⟨hT, hZ⟩ := ordTP_end L0 i j xp e b
  obtain ⟨-, hC, hO⟩ := ordTP_params L0 i j xp e
  rw [hT, hZ, hC, hO]
  cases b <;> rfl

private theorem ordKargE_actual (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    (fun q => (ordKargE G L0 i j q).eval (ordTP L0 i j xp e)) =
      G.kargs L0 i j (Fin.append xp e) := by
  rw [ordKargE_eval]
  obtain ⟨hB, hC, hO⟩ := ordTP_params L0 i j xp e
  obtain ⟨hTl, hZl⟩ := ordTP_end L0 i j xp e G.lowLeft
  obtain ⟨hTh, hZh⟩ := ordTP_end L0 i j xp e (!G.lowLeft)
  obtain ⟨hTf, hZf⟩ := ordTP_end L0 i j xp e G.fwd
  unfold kargs
  rw [hB, hC, hO, hTl, hZl, hTh, hZh, hTf, hZf]
  cases G.lowLeft <;> cases G.fwd <;> rfl

private theorem ordOutE_actual (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    (ordOutE G L0 i j).eval (ordTP L0 i j xp e) = G.output L0 i j (Fin.append xp e) := by
  rw [ordOutE_eval]
  obtain ⟨-, hC, hO⟩ := ordTP_params L0 i j xp e
  obtain ⟨hT, hZ⟩ := ordTP_end L0 i j xp e (!G.fwd)
  unfold output
  rw [hC, hO, hT, hZ]
  cases G.fwd <;> rfl

private theorem ordRatioE_actual (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    (ordRatioE G L0 i j).eval (ordTP L0 i j xp e) =
      G.outerVal L0 i j (Fin.append xp e) / G.actHi L0 i j (Fin.append xp e) := by
  rw [ordRatioE_eval, ordOuterE_eval, ordActE_eval]
  obtain ⟨hB, hC, hO⟩ := ordTP_params L0 i j xp e
  obtain ⟨hTl, hZl⟩ := ordTP_end L0 i j xp e G.lowLeft
  obtain ⟨hTh, hZh⟩ := ordTP_end L0 i j xp e (!G.lowLeft)
  rw [hB, hC, hO, hTl, hZl, hTh, hZh]
  unfold outerVal actHi
  cases G.lowLeft <;> rfl

private theorem ordActE_actual (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (b : Bool) :
    (ordActE G L0 i j b).eval (ordTP L0 i j xp e) =
      nzAct Fm G.σ (rdB L0 _ _ (Fin.append xp e)) (rdC L0 _ _ (Fin.append xp e))
        (rdO L0 _ _ (Fin.append xp e))
        (Real.log (if b then rdClockL L0 _ _ i (Fin.append xp e) else
          rdClockR L0 _ _ j (Fin.append xp e)))
        (if b then rdStateL L0 _ _ i (Fin.append xp e) else
          rdStateR L0 _ _ j (Fin.append xp e)) := by
  rw [ordActE_eval]
  obtain ⟨hB, hC, hO⟩ := ordTP_params L0 i j xp e
  obtain ⟨hT, hZ⟩ := ordTP_end L0 i j xp e b
  rw [hB, hC, hO, hT, hZ]

private theorem ordGap_actual (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    (ordGapE G L0 i j).eval (ordTP L0 i j xp e) =
      G.actHi L0 i j (Fin.append xp e) - G.actLo L0 i j (Fin.append xp e) := by
  rw [ordGapE_eval, ordActE_actual, ordActE_actual]
  unfold actHi actLo
  cases G.lowLeft <;> simp [NzAddData.lgL, NzAddData.lgR, NzAddData.zL, NzAddData.zR]

private theorem ordLen_actual (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    (ordLenE G L0 i j).eval (ordTP L0 i j xp e) =
      G.outerVal L0 i j (Fin.append xp e) - G.actLo L0 i j (Fin.append xp e) := by
  rw [ordLenE_eval, ordOuterE_eval, ordActE_eval]
  obtain ⟨hB, hC, hO⟩ := ordTP_params L0 i j xp e
  obtain ⟨hTl, hZl⟩ := ordTP_end L0 i j xp e G.lowLeft
  obtain ⟨hTh, hZh⟩ := ordTP_end L0 i j xp e (!G.lowLeft)
  rw [hB, hC, hO, hTl, hZl, hTh, hZh]
  unfold outerVal actLo
  cases G.lowLeft <;> simp [NzAddData.lgL, NzAddData.lgR, NzAddData.zL, NzAddData.zR]

private theorem ordActE_w (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (StDim N + 1 + 1 + 1)) (b : Bool) :
    (ordActE G L0 i j b).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w') =
    (ordActE G L0 i j b).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w) := by
  rw [ordActE_eval, ordActE_eval]
  simp [tgPt_p, tgPt_tie, ordIxB, ordIxC, ordIxO, ordIxTie, ordIxP]

private theorem ordOuterE_w (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (StDim N + 1 + 1 + 1)) :
    (ordOuterE G L0 i j).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w') =
    (ordOuterE G L0 i j).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w) := by
  rw [ordOuterE_eval, ordOuterE_eval]
  simp [tgPt_p, tgPt_tie, ordIxB, ordIxC, ordIxO, ordIxTie, ordIxP]

private theorem ordRatioE_w (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (StDim N + 1 + 1 + 1)) :
    (ordRatioE G L0 i j).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w') =
    (ordRatioE G L0 i j).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w) := by
  rw [ordRatioE_eval, ordRatioE_eval, ordOuterE_w, ordActE_w]

private theorem ordKargE_w (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (StDim N + 1 + 1 + 1)) (q : Fin (StDim N + 1 + 1)) :
    (ordKargE G L0 i j q).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w') =
    (ordKargE G L0 i j q).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w) := by
  have h1 := congrFun (ordKargE_eval G L0 i j
    (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
      xp e bi bj lg v w')) q
  have h2 := congrFun (ordKargE_eval G L0 i j
    (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
      xp e bi bj lg v w)) q
  rw [h1, h2]
  simp [tgPt_p, tgPt_tie, ordIxB, ordIxC, ordIxO, ordIxTie, ordIxP]

private theorem ordOutE_w (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (StDim N + 1 + 1 + 1)) :
    (ordOutE G L0 i j).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w') =
    (ordOutE G L0 i j).eval
      (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
        xp e bi bj lg v w) := by
  rw [ordOutE_eval, ordOutE_eval]
  simp [tgPt_p, tgPt_tie, ordIxC, ordIxO, ordIxTie, ordIxP]

private theorem ordExt_inv (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space 0) (w w' : Space (StDim N + 1 + 1 + 1))
    (h : tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
      xp e bi bj lg v w ∈ ordExt G L0 i j) :
    tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
      xp e bi bj lg v w' ∈ ordExt G L0 i j := by
  have harg (b : Bool) :
      (fun l => (ordArgE L0 i j b l).eval
        (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
          xp e bi bj lg v w')) =
      (fun l => (ordArgE L0 i j b l).eval
        (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
          xp e bi bj lg v w)) := by
    rw [ordArgE_eval, ordArgE_eval]
    simp [tgPt_p, tgPt_tie, ordIxC, ordIxO, ordIxTie, ordIxP]
  rcases h with ⟨hpre, hratio, hgap, hlen⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [harg G.lowLeft] using hpre.1
    · simpa only [harg (!G.lowLeft)] using hpre.2.1
    · simpa [tgPt_p, ordIxB, ordIxP] using hpre.2.2
  · rw [ordRatioE_w]
    exact hratio
  · rw [ordActE_w G L0 i j xp e bi bj lg v w w' (!G.lowLeft),
      ordActE_w G L0 i j xp e bi bj lg v w w' G.lowLeft]
    exact hgap
  · rw [ordOuterE_w G L0 i j xp e bi bj lg v w w',
      ordActE_w G L0 i j xp e bi bj lg v w w' G.lowLeft]
    exact hlen

private theorem ordActual_ext (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) (hx : Fin.append xp e ∈ G.base L0 i j) :
    ordTP L0 i j xp e ∈ ordExt G L0 i j := by
  have hp : Fin.append xp e ∈ G.pre L0 i j := hx.1.1
  have hL : NzAddData.argL L0 i (Fin.append xp e) ∈ ball G.cL G.ρL := hp.2.1.1
  have hR : NzAddData.argR L0 j (Fin.append xp e) ∈ ball G.cR G.ρR := hp.2.2.1
  have hB : 0 < rdB L0 N.profiles.count N.factor.ordinaryCount (Fin.append xp e) := hp.2.2.2
  have harg : ∀ b, (fun l => (ordArgE L0 i j b l).eval (ordTP L0 i j xp e)) ∈
      ball (G.ordEndC b) (G.ordEndρ b) := by
    intro b
    rw [ordArg_actual]
    cases b
    · simpa [ordEndC, ordEndρ] using hR
    · simpa [ordEndC, ordEndρ] using hL
  have hcoord : 0 < (ordTP L0 i j xp e) (ordIxB L0 i j) := by
    simpa [ordTP, ordIxB, ordIxP, tgPt_p, rdB] using hB
  have hratio : (fun _ : Fin 1 => (ordRatioE G L0 i j).eval (ordTP L0 i j xp e)) ∈
      ball (fun _ : Fin 1 => (1 : ℝ)) (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)]
    intro q
    fin_cases q
    have h := hx.1.2.1
    change |G.outerVal L0 i j (Fin.append xp e) / G.actHi L0 i j (Fin.append xp e) - 1| < 1 / 2 at h
    rw [← ordRatioE_actual] at h
    simpa [Pi.sub_apply, Real.norm_eq_abs] using h
  have hgap : 0 < (ordActE G L0 i j (!G.lowLeft)).eval (ordTP L0 i j xp e) -
      (ordActE G L0 i j G.lowLeft).eval (ordTP L0 i j xp e) := by
    rw [← ordGapE_eval, ordGap_actual]
    exact sub_pos.mpr hx.1.2.2.1
  have hlen : 0 < (ordOuterE G L0 i j).eval (ordTP L0 i j xp e) -
      (ordActE G L0 i j G.lowLeft).eval (ordTP L0 i j xp e) := by
    rw [← ordLenE_eval, ordLen_actual]
    exact hx.1.2.2.2
  exact ⟨⟨harg G.lowLeft, harg (!G.lowLeft), hcoord⟩, hratio, hgap, hlen⟩

private def ordPsiE : Fin (StDim N + 1 + 1 + 1) → TerminalExpression (ordQ (N := N) L0 i j) :=
  Fin.append (ordKargE G L0 i j) (fun _ : Fin 1 => ordOutE G L0 i j)

private def ordGraphV (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) : Space 0 :=
  fun q : Fin 0 => (q.elim0 : TerminalExpression (ordQ (N := N) L0 i j)).eval (ordTP L0 i j xp e)

private def ordGraphW (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) : Space (StDim N + 1 + 1 + 1) :=
  fun q => (ordPsiE G L0 i j q).eval
    (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
      xp e
      (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
        (Fin.append xp e)) (ordGraphV L0 i j xp e) 0)

private def ordGraphPoint (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) : Space (ordDM (N := N) L0 i j) :=
  tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
    xp e
    (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
    (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
    (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
      (Fin.append xp e)) (ordGraphV L0 i j xp e) (ordGraphW G L0 i j xp e)

private theorem ordGraphBase_eq (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount))
    (e : Space 4) :
    tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
      xp e
      (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
      (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
        (Fin.append xp e)) (ordGraphV L0 i j xp e) 0 = ordTP L0 i j xp e := by
  have hv : ordGraphV L0 i j xp e = (0 : Space 0) := Subsingleton.elim _ _
  rw [hv]
  rfl

private def ordT0 : TerminalExpression (ordQ (N := N) L0 i j) :=
  .add (.coordinate (ordOutIdx L0 i j))
    (.mul (.constant (-1))
      (.analytic _ (ordOp G) (fun q => .coordinate (ordArgIdx L0 i j q))))

private def ordInput : TGInput L0 i j (boxTie L0 i j true) 0 (StDim N + 1 + 1)
    (lpι L0 N.profiles.count N.factor.ordinaryCount) (G.presentation L0 i j) := by
  refine {
    cc := 0
    Qc := ordQ L0 i j
    ExtB := univ
    ExtB_open := isOpen_univ
    Ext := ordExt G L0 i j
    Ext_open := ordExt_open G L0 i j
    Ext_sub := subset_univ _
    ψB := fun q => q.elim0
    ψE := ordPsiE G L0 i j
    ψB_reg := fun _ _ q => q.elim0
    ψ_reg := fun z hz q => by
      refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · simp only [ordPsiE, Fin.append_left]
        exact ordKargE_reg G L0 i j hz q
      · simp only [ordPsiE, Fin.append_right]
        exact ordOutE_reg G L0 i j hz
    ψB_inv := fun _ _ _ _ _ _ _ _ _ q => q.elim0
    ψ_inv := fun xp e bi bj lg v w w' q => by
      refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · simp only [ordPsiE, Fin.append_left]
        exact (ordKargE_w G L0 i j xp e bi bj lg v w w' q).symm
      · simp only [ordPsiE, Fin.append_right]
        exact (ordOutE_w G L0 i j xp e bi bj lg v w w').symm
    ExtB_inv := fun _ _ _ _ _ _ _ _ _ _ => trivial
    Ext_inv := fun xp e bi bj lg v w w' h => ordExt_inv G L0 i j xp e bi bj lg v w w' h
    Adm := ordAdm G L0 i j
    Adm_open := ordAdm_open G L0 i j
    T0 := ordT0 G L0 i j
    T0_reg := fun z _ hA => by
      have hball : (fun q => z (ordArgIdx L0 i j q)) ∈ ball G.c₀ G.r₀ :=
        (ordAdm_iff G L0 i j z).mp hA
      simp only [ordT0, TerminalExpression.RegularAt]
      refine ⟨trivial, ⟨trivial, ⟨fun q => by simp [TerminalExpression.RegularAt], ?_⟩⟩⟩
      simpa [ordOp, TerminalExpression.eval] using hball
    T0_eval := fun xp e bi bj lg v w _ _ => by
      simp only [ordT0, TerminalExpression.eval, tgPt_s2, ordOutIdx, ordArgIdx]
      rw [neg_one_mul, ← sub_eq_add_neg, ordOp_transfer]
      rfl
    kernel_adm := fun xp e bi bj lg v w hA => by
      have h := (ordAdm_iff G L0 i j _).mp hA
      simp only [ordArgIdx, tgPt_s2] at h
      rw [presentation]
      simpa [kernel, AnalyticScalarFlow.kernelOnBall, Metric.mem_ball] using h
    mCount := Fintype.card (OrdExtIx (N := N))
    m := fun q => ordExtM G L0 i j ((Fintype.equivFin _).symm q)
    m_reg := fun z hz q => ordExtM_reg G L0 i j hz _
    m_pos := fun z hz q => ordExtM_pos G L0 i j hz _
    complete := fun zs b _ hlim hm => ordExt_complete G L0 i j zs b hlim fun ι => by
      obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
      exact ⟨c, hc, fun n => by simpa using h n⟩
    aCount := Fintype.card (OrdAdmIx (N := N))
    am := fun q => ordAdmM G L0 i j ((Fintype.equivFin _).symm q)
    am_reg := fun z _ q => by
      simpa [ordAdmM] using ballM_reg _ _ _ z (fun l => ordSlot_reg L0 i j z l) _
    am_pos := fun z hz q => by
      have h := (ordAdmM_iff G L0 i j z).mpr hz
      simpa [ordAdmM] using h ((Fintype.equivFin (OrdAdmIx (N := N))).symm q)
    am_complete := fun zs b _ hlim hm => ordAdm_complete G L0 i j zs b hlim fun ι => by
      obtain ⟨c, hc, h⟩ := hm (Fintype.equivFin _ ι)
      exact ⟨c, hc, fun n => by simpa using h n⟩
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
          (Fin.append xp e)) (ordGraphV L0 i j xp e) 0 ∈ ordExt G L0 i j
      rw [ordGraphBase_eq]
      exact ordActual_ext G L0 i j xp e hx
    act_adm := fun xp e hx => by
      rw [ordAdm_iff]
      change (fun q => ordGraphPoint G L0 i j xp e (ordArgIdx L0 i j q)) ∈ ball G.c₀ G.r₀
      have hargs : (fun q => ordGraphPoint G L0 i j xp e (ordArgIdx L0 i j q)) =
          G.kargs L0 i j (Fin.append xp e) := by
        funext q
        rw [ordGraphPoint, ordArgIdx, tgPt_s2]
        simp only [ordGraphW, ordPsiE, Fin.append_left]
        rw [ordGraphBase_eq]
        exact congrFun (ordKargE_actual G L0 i j xp e) q
      rw [hargs]
      simpa [kernel, AnalyticScalarFlow.kernelOnBall, Metric.mem_ball] using hx.2
    arg_id := fun xp e _ q => by
      simp only [ordPsiE, Fin.append_left]
      change (ordKargE G L0 i j q).eval
        (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
          xp e
          (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
            (Fin.append xp e)) (ordGraphV L0 i j xp e) 0) = _
      rw [ordGraphBase_eq]
      exact congrFun (ordKargE_actual G L0 i j xp e) q
    out_id := fun xp e _ => by
      simp only [ordPsiE, Fin.append_right]
      change (ordOutE G L0 i j).eval
        (tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) 0 (StDim N + 1 + 1)
          xp e
          (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgLgv L0 i j (boxTie L0 i j true) (lpι L0 N.profiles.count N.factor.ordinaryCount)
            (Fin.append xp e)) (ordGraphV L0 i j xp e) 0) = _
      rw [ordGraphBase_eq]
      exact ordOutE_actual G L0 i j xp e
  }

end NzOrdData

/- Proof sketch (template: `NzStData.exists_system`, Stable/Pending/LetterSystem.lean, which clones
`NzAddData.exists_system`; for the ordinary transfer see the short letter systems
PowerNozero/ShortSys.lean). The expressions and auxiliary ties are those of the stable letter
(kernel slots `S = Q - act_ℓ`, input, `(O, χ, δ, S·act_ℓ⁻¹)`). The kernel is ordinary, so the
kernel row `out - transfer(slots)` uses no primitive call: the transfer is the bounded analytic
operation `⟨G.c₀, G.r₀, fun x => G.M.sol x 1, (G.M.flow.endpoint_analytic.mono G.ball₀)⟩`
(analytic on `ball G.c₀ (2 * G.r₀)`) applied to the slot expressions. Ext = both `argE` in their
radius-ρ balls ∧ `0 < B` ∧ `|Q/act_h - 1| < 1/2` ∧ `act_h - act_ℓ > 0` ∧ `Q - act_ℓ > 0`; Adm = the
ball margins of `kernelOnBall` (`r₀² - (slot_l - c₀_l)²`), which also give the regularity of the
operation (`ballM`). -/
/-- Every ordinary letter has a finite expression system. -/
theorem NzOrdData.exists_system {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0}
    (G : NzOrdData Fm hlam) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) :
    Nonempty (TerminalLetterSystem (G.presentation L0 i j)) := by
  exact ⟨tgSystem L0 i j (boxTie L0 i j true) 0 (StDim N + 1 + 1)
    (lpι L0 N.profiles.count N.factor.ordinaryCount) (NzOrdData.ordInput G L0 i j)⟩

end Hilbert16.BoxKernels
