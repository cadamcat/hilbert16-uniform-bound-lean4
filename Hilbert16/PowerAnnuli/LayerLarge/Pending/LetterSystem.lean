import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieData
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.BoxKernels.Ties.TieLetter
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Additive.Pending.ReadAnalytic
import Hilbert16.PowerAnnuli.Additive.ResidualBase
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.Large.LargePresentation
import Hilbert16.PowerAnnuli.LayerLarge.Field
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.LetterData
import Hilbert16.PowerAnnuli.LayerLarge.LetterPres
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyLargerRoom
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LayerLarge.Spec
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.Long.LongSystem
import Hilbert16.PowerAnnuli.Long.StepRev
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerMargins
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.ZeroBase
/-!
# Residual layer letters: `exists_lySystem`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε}

namespace LyLetterData

open Filter
open scoped Topology

local notation "rP" => N.profiles.count
local notation "kO" => N.factor.ordinaryCount

private abbrev lyNB : ℕ := 15

private abbrev lyNA (G : LyLetterData N) : ℕ := G.argCount

private abbrev lyDA (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) : ℕ :=
  tgDim L0 i j (lpDim L0 rP kO) lyNB (lyNA G)

private def lyTie (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count) :
    TieSpec L0 i j where
  slot := ![Fin.castAdd _ (L0.clockSlot i), Fin.castAdd _ (L0.stateSlot i),
    Fin.natAdd _ (L0.clockSlot j), Fin.natAdd _ (L0.stateSlot j)]
  kind := fun _ => some 1
  kind_ok := by
    intro t c h
    obtain rfl := Option.some_injective _ h.symm
    norm_num

private def lyP (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (nb na : ℕ) (s : Fin (lpDim L0 rP kO)) : Fin (tgDim L0 i j (lpDim L0 rP kO) nb na) :=
  tgP L0 i j (lpDim L0 rP kO) nb na s

private def lyT (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (nb na : ℕ) (t : Fin 4) : Fin (tgDim L0 i j (lpDim L0 rP kO) nb na) :=
  tgTieI L0 i j (lpDim L0 rP kO) nb na t

private def lyB (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (na : ℕ) (q : Fin lyNB) : Fin (tgDim L0 i j (lpDim L0 rP kO) lyNB na) :=
  tgB L0 i j (lpDim L0 rP kO) lyNB na q

private def lyEnd (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (nb na : ℕ) (q : Fin 4) : Fin (tgDim L0 i j (lpDim L0 rP kO) nb na) :=
  tgE L0 i j (lpDim L0 rP kO) nb na q

private def lyArgIdx (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (na : ℕ) (q : Fin na) : Fin (tgDim L0 i j (lpDim L0 rP kO) lyNB na) :=
  tgS2 L0 i j (lpDim L0 rP kO) lyNB na (Fin.castAdd 1 q)

private def lyQ (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Fin 1 → PrimitiveCall (lyDA G L0 i j hthr lib) :=
  fun _ => ⟨lyNA G, G.R.admitted hthr lib,
    ⟨lyArgIdx G L0 i j (lyNA G), fun q q' h => by
      simpa [lyArgIdx, tgS2, Fin.ext_iff] using h⟩⟩

private def lyBc (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (nb na : ℕ) : Fin (tgDim L0 i j (lpDim L0 rP kO) nb na) :=
  tgP L0 i j (lpDim L0 rP kO) nb na (lpIdxB L0 rP kO)

private def lyCc (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (nb na : ℕ) (m : Fin rP) : Fin (tgDim L0 i j (lpDim L0 rP kO) nb na) :=
  tgP L0 i j (lpDim L0 rP kO) nb na (lpIdxC L0 rP kO m)

private def lyOc (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (nb na : ℕ) (m : Fin kO) : Fin (tgDim L0 i j (lpDim L0 rP kO) nb na) :=
  tgP L0 i j (lpDim L0 rP kO) nb na (lpIdxO L0 rP kO m)

private def lySupp2 {n : ℕ} (a b : Fin n) (p q : ℝ) : Space n :=
  supp1 a p + supp1 b q

private theorem lySupp2_sum {n : ℕ} (a b : Fin n) (p q : ℝ) (z : Space n) :
    ∑ t, lySupp2 a b p q t * z t = p * z a + q * z b := by
  simp only [lySupp2, Pi.add_apply, add_mul, Finset.sum_add_distrib, supp1_sum]

private def lyOpAct (G : LyLetterData N) : BoundedAnalyticOperation (kO + rP) where
  center := readCenter G.ω₀
  radius := G.K.ρ₁ / 2
  radius_positive := half_pos G.K.ρ₁_pos
  value := G.W.Rd.actRe
  analytic := by
    have h : 2 * (G.K.ρ₁ / 2) = G.K.ρ₁ := by ring
    rw [h]
    exact fun x hx => G.W.Rd.read_analytic.2.1 x hx

private def lyOpRest (G : LyLetterData N) : BoundedAnalyticOperation (kO + rP) where
  center := readCenter G.ω₀
  radius := G.K.ρ₁ / 2
  radius_positive := half_pos G.K.ρ₁_pos
  value := G.W.Rd.restRe
  analytic := by
    have h : 2 * (G.K.ρ₁ / 2) = G.K.ρ₁ := by ring
    rw [h]
    exact fun x hx => G.W.Rd.read_analytic.2.2.1 x hx

private def lyOpLogAct (G : LyLetterData N) : BoundedAnalyticOperation (kO + rP) where
  center := readCenter G.ω₀
  radius := G.K.ρ₁ / 2
  radius_positive := half_pos G.K.ρ₁_pos
  value := G.W.Rd.logActRe
  analytic := by
    have h : 2 * (G.K.ρ₁ / 2) = G.K.ρ₁ := by ring
    rw [h]
    exact fun x hx => G.W.Rd.read_analytic.2.2.2.1 x hx

private def lyOpSh (G : LyLetterData N) (m : Fin rP) : BoundedAnalyticOperation (kO + rP) where
  center := readCenter G.ω₀
  radius := G.K.ρ₁ / 2
  radius_positive := half_pos G.K.ρ₁_pos
  value := G.W.Rd.shPowRe (N.profiles.clockPower m)
  analytic := by
    have h : 2 * (G.K.ρ₁ / 2) = G.K.ρ₁ := by ring
    rw [h]
    exact fun x hx => G.W.Rd.read_analytic.2.2.2.2 (N.profiles.clockPower m) x hx

private def lyOpLog1p : BoundedAnalyticOperation 1 where
  center := fun _ => 0
  radius := 1 / 2
  radius_positive := by norm_num
  value := fun y => Real.log (1 + y 0)
  analytic := by
    intro y hy
    have hd : dist y (fun _ : Fin 1 => 0) < 2 * (1 / 2) := Metric.mem_ball.mp hy
    rw [dist_eq_norm] at hd
    have hcoord : |y 0| < 1 := by
      have hle : |y 0| ≤ ‖y‖ := norm_le_pi_norm y 0
      have hy0 : y - (fun _ : Fin 1 => 0) = y := by ext q; simp
      rw [hy0] at hd
      have hd' : ‖y‖ < 1 := by simpa using hd
      exact lt_of_le_of_lt hle hd'
    have hpos : 0 < 1 + y 0 := by linarith [(abs_lt.mp hcoord).1]
    have hsum : AnalyticAt ℝ (fun x : ℝ => 1 + x) (y 0) := analyticAt_const.add analyticAt_id
    have hlog : AnalyticAt ℝ (fun x : ℝ => Real.log (1 + x)) (y 0) :=
      (analyticAt_log hpos).comp hsum
    have hproj : AnalyticAt ℝ (fun x : Space 1 => x 0) y :=
      (ContinuousLinearMap.proj (0 : Fin 1) : Space 1 →L[ℝ] ℝ).analyticAt y
    simpa [Function.comp_def] using
      AnalyticAt.comp (g := fun x : ℝ => Real.log (1 + x))
        (f := fun x : Space 1 => x 0) hlog hproj

private def lyOpPow (c : ℝ) : BoundedAnalyticOperation 1 where
  center := fun _ => 1
  radius := 1 / 2
  radius_positive := by norm_num
  value := fun y => Real.rpow (y 0) c
  analytic := by
    intro y hy
    have hd : dist y (fun _ : Fin 1 => 1) < 2 * (1 / 2) := Metric.mem_ball.mp hy
    rw [dist_eq_norm] at hd
    have hle : |y 0 - 1| ≤ ‖y - fun _ : Fin 1 => 1‖ := norm_le_pi_norm (y - fun _ => 1) 0
    have hlt : |y 0 - 1| < 1 := by linarith
    have hpos : 0 < y 0 := by linarith [(abs_lt.mp hlt).1]
    have ha : AnalyticAt ℝ (fun t => Real.rpow t c) (y 0) := by
      have hrexp : AnalyticAt ℝ (fun x => Real.exp (Real.log x * c)) (y 0) :=
        analyticAt_rexp.comp ((analyticAt_log hpos).mul analyticAt_const)
      apply hrexp.congr
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with x hx
      exact (Real.rpow_def_of_pos hx c).symm
    have hproj : AnalyticAt ℝ (fun x : Space 1 => x 0) y :=
      (ContinuousLinearMap.proj (0 : Fin 1) : Space 1 →L[ℝ] ℝ).analyticAt y
    exact AnalyticAt.comp (g := fun t => Real.rpow t c) (f := fun x : Space 1 => x 0) ha hproj

private abbrev lyP0 (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :=
  lyQ G L0 i j hthr lib

private def lyReadE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) : Fin (kO + rP) → TerminalExpression (lyP0 G L0 i j hthr lib) :=
  Fin.append (fun m => .coordinate (lyOc G L0 i j lyNB (lyNA G) m))
    (fun m => if N.profiles.statePower m = 0 then
      .mul (.coordinate (lyCc G L0 i j lyNB (lyNA G) m))
        (.affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) t)
          (N.profiles.clockPower m : ℝ))) else .constant 0)

private def lyReadTrimE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib)) :
    Fin (kO + rP) → TerminalExpression (lyP0 G L0 i j hthr lib) :=
  Fin.append (fun m => .coordinate (lyOc G L0 i j lyNB (lyNA G) m))
    (fun m => if N.profiles.statePower m = 0 then
      .mul (.coordinate (lyCc G L0 i j lyNB (lyNA G) m))
        (.mul (.affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) t)
          (N.profiles.clockPower m : ℝ)))
          (.analytic 1 (lyOpPow (N.profiles.clockPower m : ℝ)) (fun _ => .add (.constant 1) ρ)))
      else .constant 0)

private def lyReadOpE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) : TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .analytic (kO + rP) (lyOpAct G) (lyReadE G L0 i j hthr lib t)

private def lyReadRestE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) : TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .analytic (kO + rP) (lyOpRest G) (lyReadE G L0 i j hthr lib t)

private def lyReadLogE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) : TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .analytic (kO + rP) (lyOpLogAct G) (lyReadE G L0 i j hthr lib t)

private def lyTrimActE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib)) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .analytic (kO + rP) (lyOpAct G) (lyReadTrimE G L0 i j hthr lib t ρ)

private def lyTrimRestE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib)) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .analytic (kO + rP) (lyOpRest G) (lyReadTrimE G L0 i j hthr lib t ρ)

private def lyTrimLogE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib)) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .analytic (kO + rP) (lyOpLogAct G) (lyReadTrimE G L0 i j hthr lib t ρ)

private def lyRhoE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) : TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .mul (.constant (if t = 2 then -(sgnB G.σ * G.Δ) else sgnB G.σ * G.Δ))
    (.mul (.inv (.mul (.constant (sgnB G.κ)) (.coordinate (lyBc G L0 i j lyNB (lyNA G)))))
      (.affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) t) (-1))))

private def lyTrimArgsE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (tl tu : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib)) :
    Fin (1 + 1 + rP + kO) → TerminalExpression (lyP0 G L0 i j hthr lib) := by
  let τ : TerminalExpression (lyP0 G L0 i j hthr lib) :=
    .affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) tl) 1)
  let υ : TerminalExpression (lyP0 G L0 i j hthr lib) :=
    .affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) tu) 1)
  let τ' : TerminalExpression (lyP0 G L0 i j hthr lib) := .mul τ (.add (.constant 1) ρ)
  let v0 : Fin 1 → TerminalExpression (lyP0 G L0 i j hthr lib) := fun _ =>
    .mul (.coordinate (lyBc G L0 i j lyNB (lyNA G))) (.add τ' (.mul (.constant (-1)) τ))
  let v1 : Fin 1 → TerminalExpression (lyP0 G L0 i j hthr lib) := fun _ =>
    .mul τ' (.rationalPower (lyEnd L0 i j lyNB (lyNA G) tl) (-1))
  let vC : Fin rP → TerminalExpression (lyP0 G L0 i j hthr lib) := fun m =>
    .mul (.coordinate (lyCc G L0 i j lyNB (lyNA G) m))
      (.mul (.rationalPower (lyEnd L0 i j lyNB (lyNA G) tl) (N.profiles.clockPower m))
        (.rationalPower (lyEnd L0 i j lyNB (lyNA G) tu) (N.profiles.statePower m)))
  let vO : Fin kO → TerminalExpression (lyP0 G L0 i j hthr lib) := fun m =>
    .coordinate (lyOc G L0 i j lyNB (lyNA G) m)
  let v01 : Fin (1 + 1) → TerminalExpression (lyP0 G L0 i j hthr lib) := Fin.append v0 v1
  let v012 : Fin (1 + 1 + rP) → TerminalExpression (lyP0 G L0 i j hthr lib) :=
    Fin.append v01 vC
  exact Fin.append v012 vO

private def lyW0E (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .mul (.mul (.constant (sgnB G.κ)) (.coordinate (lyBc G L0 i j lyNB (lyNA G))))
    (.mul (.affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) 0) 1))
      (lyReadOpE G L0 i j hthr lib 0))

private def lyGammaE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .mul (.mul (.constant (sgnB G.κ)) (.coordinate (lyBc G L0 i j lyNB (lyNA G))))
    (.mul (.affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) 0) 1))
      (lyReadRestE G L0 i j hthr lib 0))

private def lyWtE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib)) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .mul (.mul (.mul (.constant (sgnB G.κ)) (.coordinate (lyBc G L0 i j lyNB (lyNA G))))
      (.affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) t) 1)))
    (.mul (.add (.constant 1) ρ) (lyTrimActE G L0 i j hthr lib t ρ))

private def lyIncE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib)) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .add (.add (lyWtE G L0 i j hthr lib t ρ) (.mul (.constant (-1)) (lyW0E G L0 i j hthr lib)))
    (.mul (lyGammaE G L0 i j hthr lib)
      (.add (.analytic 1 lyOpLog1p (fun _ => ρ))
        (.add (lyTrimLogE G L0 i j hthr lib t ρ)
          (.mul (.constant (-1)) (lyReadLogE G L0 i j hthr lib 0)))))

private def lyA1E (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  lyIncE G L0 i j hthr lib 0 (lyRhoE G L0 i j hthr lib 0)

private def lyA2E (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .add (.add (lyWtE G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2))
      (.mul (.constant (-1)) (lyW0E G L0 i j hthr lib)))
    (.mul (lyGammaE G L0 i j hthr lib)
      (.add (.add (.add (.coordinate (lyT L0 i j lyNB (lyNA G) 2))
            (.mul (.constant (-1)) (.coordinate (lyT L0 i j lyNB (lyNA G) 0)))
            ) (.analytic 1 lyOpLog1p (fun _ => lyRhoE G L0 i j hthr lib 2)))
        (.add (lyTrimLogE G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2))
          (.mul (.constant (-1)) (lyReadLogE G L0 i j hthr lib 0)))))

private def lyW1E (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  lyWtE G L0 i j hthr lib 0 (lyRhoE G L0 i j hthr lib 0)

private def lyW2E (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  lyWtE G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2)

private def lyLenE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .mul (.constant (sgnB G.σ))
    (.add (lyA2E G L0 i j hthr lib) (.mul (.constant (-1)) (lyA1E G L0 i j hthr lib)))

private def lyInnerWE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  if G.σ then lyW1E G L0 i j hthr lib else lyW2E G L0 i j hthr lib

private def lyOuterE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .add (lyInnerWE G L0 i j hthr lib) (lyLenE G L0 i j hthr lib)

private def lyRatio1E (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .mul (lyOuterE G L0 i j hthr lib) (.inv (lyW1E G L0 i j hthr lib))

private def lyRatio2E (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .mul (lyOuterE G L0 i j hthr lib) (.inv (lyW2E G L0 i j hthr lib))

private def lyDeltaRatioE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .mul (lyGammaE G L0 i j hthr lib) (.inv (lyInnerWE G L0 i j hthr lib))

private def lyLenRatioE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .mul (lyLenE G L0 i j hthr lib) (.inv (lyInnerWE G L0 i j hthr lib))

private def lyTrimOpFE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .analytic (1 + 1 + rP + kO) G.opF
    (lyTrimArgsE G L0 i j hthr lib 0 1 (lyRhoE G L0 i j hthr lib 0))

private def lyTrimOpBE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .analytic (1 + 1 + rP + kO) G.opB
    (lyTrimArgsE G L0 i j hthr lib 2 3 (lyRhoE G L0 i j hthr lib 2))

private def lyψB (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Fin lyNB → TerminalExpression (lyP0 G L0 i j hthr lib) :=
  ![lyRhoE G L0 i j hthr lib 0,
    lyRhoE G L0 i j hthr lib 2,
    lyA1E G L0 i j hthr lib,
    lyA2E G L0 i j hthr lib,
    lyW1E G L0 i j hthr lib,
    lyW2E G L0 i j hthr lib,
    lyGammaE G L0 i j hthr lib,
    lyLenE G L0 i j hthr lib,
    lyOuterE G L0 i j hthr lib,
    lyRatio1E G L0 i j hthr lib,
    lyRatio2E G L0 i j hthr lib,
    lyDeltaRatioE G L0 i j hthr lib,
    lyLenRatioE G L0 i j hthr lib,
    lyTrimOpFE G L0 i j hthr lib,
    lyTrimOpBE G L0 i j hthr lib]

private def lySlot1E (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) (m : Fin rP) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .mul (.coordinate (lyCc G L0 i j lyNB (lyNA G) m))
    (.mul (.affineExponential 0 (lySupp2 (lyT L0 i j lyNB (lyNA G) 0)
      (lyT L0 i j lyNB (lyNA G) 1) (N.profiles.clockPower m : ℝ) (N.profiles.statePower m : ℝ)))
      (.mul (.analytic 1 (lyOpPow (N.profiles.clockPower m : ℝ))
          (fun _ => .add (.constant 1) (.coordinate (lyB L0 i j (lyNA G) 0))))
        (.analytic (kO + rP) (lyOpSh G m)
          (lyReadTrimE G L0 i j hthr lib 0 (.coordinate (lyB L0 i j (lyNA G) 0))))))

private def lySlot2E (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) (m : Fin rP) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .mul (.coordinate (lyCc G L0 i j lyNB (lyNA G) m))
    (.mul (.affineExponential 0 (lySupp2 (lyT L0 i j lyNB (lyNA G) 2)
      (lyT L0 i j lyNB (lyNA G) 1) (N.profiles.clockPower m : ℝ) (N.profiles.statePower m : ℝ)))
      (.mul (.analytic 1 (lyOpPow (N.profiles.clockPower m : ℝ))
          (fun _ => .add (.constant 1) (.coordinate (lyB L0 i j (lyNA G) 1))))
        (.analytic (kO + rP) (lyOpSh G m)
          (lyReadTrimE G L0 i j hthr lib 2 (.coordinate (lyB L0 i j (lyNA G) 1))))))

private theorem lyPowArg_ball (ρ : ℝ) (hρ : (fun _ : Fin 1 => ρ) ∈ ball (fun _ => 0) (1 / 2)) :
    (fun _ : Fin 1 => 1 + ρ) ∈ ball (fun _ => 1) (1 / 2) := by
  have hsmall : |ρ| < 1 / 2 := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hρ
    have h := hρ 0
    simpa [Real.norm_eq_abs] using h
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)]
  intro q
  fin_cases q
  have h := hsmall
  simpa [Real.norm_eq_abs] using h

private theorem lySpecLeftCount (G : LyLetterData N) : G.spec.left.count = rP := by
  simp [LyLetterData.spec, LyRoom.spec, residCharges]

private theorem lySpecRightCount (G : LyLetterData N) : G.spec.right.count = rP := by
  simp [LyLetterData.spec, LyRoom.spec, residCharges]

private def lyLeftArgE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (m : Fin G.spec.left.count) : TerminalExpression (lyP0 G L0 i j hthr lib) :=
  let m' : Fin rP := Fin.cast (lySpecLeftCount G) m
  if leftSide (sgnB G.κ * sgnB G.σ) N.profiles.statePower m' then
    .mul (lySlot1E G L0 i j hthr lib m')
      (.mul (.affineExponential 0 (supp1 (lyB L0 i j (lyNA G) 2)
        (sgnB G.κ * (N.profiles.statePower m' : ℝ))))
        (if G.σ then TerminalExpression.constant 1 else .rationalPower
          (lyB L0 i j (lyNA G) 9) (N.profiles.clockPower m')))
  else .constant 0

private def lyRightArgE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (m : Fin G.spec.right.count) : TerminalExpression (lyP0 G L0 i j hthr lib) :=
  let m' : Fin rP := Fin.cast (lySpecRightCount G) m
  if rightSide (sgnB G.κ * sgnB G.σ) N.profiles.statePower m' then
    .mul (lySlot2E G L0 i j hthr lib m')
      (.mul (.affineExponential 0 (supp1 (lyB L0 i j (lyNA G) 3)
        (sgnB G.κ * (N.profiles.statePower m' : ℝ))))
        (if G.σ then .rationalPower (lyB L0 i j (lyNA G) 10)
          (N.profiles.clockPower m') else TerminalExpression.constant 1))
  else .constant 0

private def lyPureArgE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) (m : Fin rP) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  if N.profiles.statePower m = 0 then
    if G.σ then lySlot1E G L0 i j hthr lib m else lySlot2E G L0 i j hthr lib m
  else .constant 0

private def lyOrdArgRaw (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Fin (lyDim kO rP) → TerminalExpression (lyP0 G L0 i j hthr lib) :=
  Fin.append (Fin.append
    (fun m : Fin kO => TerminalExpression.coordinate (lyOc G L0 i j lyNB (lyNA G) m))
    (Fin.append (lyPureArgE G L0 i j hthr lib) (fun _ : Fin 1 =>
      TerminalExpression.coordinate (lyB L0 i j (lyNA G) 11))))
    (fun _ : Fin 1 => TerminalExpression.coordinate (lyB L0 i j (lyNA G) 12))

private theorem lySpecOrdDim (G : LyLetterData N) : G.spec.ordinaryDimension = lyDim kO rP := rfl

private def lyOrdArgE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Fin G.spec.ordinaryDimension → TerminalExpression (lyP0 G L0 i j hthr lib) :=
  fun q => lyOrdArgRaw G L0 i j hthr lib (Fin.cast (lySpecOrdDim G) q)

private def lyKargE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Fin (lyNA G) → TerminalExpression (lyP0 G L0 i j hthr lib) := by
  let a1 : TerminalExpression (lyP0 G L0 i j hthr lib) := .coordinate (lyB L0 i j (lyNA G) 2)
  let a2 : TerminalExpression (lyP0 G L0 i j hthr lib) := .coordinate (lyB L0 i j (lyNA G) 3)
  let yin : TerminalExpression (lyP0 G L0 i j hthr lib) := .coordinate (lyB L0 i j (lyNA G) 13)
  let leftArg : Fin G.spec.left.count → TerminalExpression (lyP0 G L0 i j hthr lib) :=
    lyLeftArgE G L0 i j hthr lib
  let rightArg : Fin G.spec.right.count → TerminalExpression (lyP0 G L0 i j hthr lib) :=
    lyRightArgE G L0 i j hthr lib
  exact Fin.append (fun _ : Fin 1 => .mul (.constant (sgnB G.σ / (G.D : ℝ)))
      (.add a2 (.mul (.constant (-1)) a1)))
    (Fin.append leftArg (Fin.append rightArg
      (Fin.append (fun _ : Fin 1 => .add yin
          (.mul (.constant (-sgnB G.κ)) a1))
        (lyOrdArgE G L0 i j hthr lib))))

private def lyOutE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .add (.add (.coordinate (lyT L0 i j lyNB (lyNA G) 3))
      (.coordinate (lyB L0 i j (lyNA G) 14)))
    (.add (.mul (.constant (-1)) (.coordinate (lyT L0 i j lyNB (lyNA G) 1)))
      (.mul (.constant (-sgnB G.κ)) (.coordinate (lyB L0 i j (lyNA G) 3))))

private def lyψE (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Fin (lyNA G + 1) → TerminalExpression (lyP0 G L0 i j hthr lib) :=
  Fin.append (lyKargE G L0 i j hthr lib) (fun _ : Fin 1 => lyOutE G L0 i j hthr lib)

private theorem lyTie_lgv (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (x : Space (lpDim L0 rP kO + 4)) :
    tgLgv L0 i j (lyTie L0 i j) (lpι L0 rP kO) x =
      ![Real.log (rdClockL L0 rP kO i x), Real.log (rdStateL L0 rP kO i x),
        Real.log (rdClockR L0 rP kO j x), Real.log (rdStateR L0 rP kO j x)] := by
  funext t
  fin_cases t <;> simp [tgLgv, tgTie_val, lyTie, rdClockL, rdStateL, rdClockR, rdStateR,
    stageInv]

private theorem lyReadE_reg (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (z : Space (lyDA G L0 i j hthr lib)) (m : Fin (kO + rP)) :
    (lyReadE G L0 i j hthr lib t m).RegularAt z := by
  refine Fin.addCases (fun m => ?_) (fun m => ?_) m
  · simp only [lyReadE, Fin.append_left]
    trivial
  · simp only [lyReadE, Fin.append_right]
    split_ifs <;> trivial

private theorem lyReadE_eval (G : LyLetterData N) (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (hthr : 0 < G.R.thr)
    (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (xp : Space (lpDim L0 rP kO)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space lyNB) (w : Space (lyNA G + 1)) :
    (fun m => (lyReadE G L0 i j hthr lib t m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
      readIn N (rdO L0 rP kO (Fin.append xp e)) (rdC L0 rP kO (Fin.append xp e)) (lg t) := by
  funext m
  refine Fin.addCases (fun m => ?_) (fun m => ?_) m
  · simp [lyReadE, readIn, TerminalExpression.eval, lyOc, lyP, tgPt_p, rdO, Fin.append_left]
  · simp only [lyReadE, readIn, Fin.append_right]
    split_ifs with h
    · simp [TerminalExpression.eval, tgPt_p, tgPt_tie, supp1_sum, rdC, pureY, h,
        lyCc, lyP, lyT, Fin.append_left, zero_add]
    · simp [TerminalExpression.eval, pureY, h, ite_false, Fin.append_left]

private theorem lyRhoE_graph_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (xp : Space (lpDim L0 rP kO)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space lyNB) (w : Space (lyNA G + 1)) :
    (lyRhoE G L0 i j hthr lib t).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      (if t = 2 then -(sgnB G.σ * G.Δ) else sgnB G.σ * G.Δ) *
        ((sgnB G.κ * xp (lpIdxB L0 rP kO))⁻¹ * Real.exp (-lg t)) := by
  simp [lyRhoE, TerminalExpression.eval, lyBc, lyP, lyT, tgPt_p, tgPt_tie,
    supp1_sum, mul_assoc]

private def lyChartLogs (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) (x : Space (lpDim L0 rP kO + 4)) : Space 4 :=
  ![Real.log (rdClockL L0 rP kO i x), Real.log (rdStateL L0 rP kO i x),
    Real.log (rdClockR L0 rP kO j x), Real.log (rdStateR L0 rP kO j x)]

private theorem lyRhoE_chart_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (xp : Space (lpDim L0 rP kO)) (e : Space 4) :
    (lyRhoE G L0 i j hthr lib t).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e
        (tgBI L0 i (lpι L0 rP kO) (Fin.append xp e))
        (tgBJ L0 j (lpι L0 rP kO) (Fin.append xp e))
        (tgLgv L0 i j (lyTie L0 i j) (lpι L0 rP kO) (Fin.append xp e)) 0 0) =
      (if t = 2 then -(sgnB G.σ * G.Δ) else sgnB G.σ * G.Δ) *
        ((sgnB G.κ * xp (lpIdxB L0 rP kO))⁻¹ *
          Real.exp (-(lyChartLogs L0 i j (Fin.append xp e) t))) := by
  simpa [lyTie_lgv, lyChartLogs] using
    (lyRhoE_graph_eval G L0 i j hthr lib t xp e
      (tgBI L0 i (lpι L0 rP kO) (Fin.append xp e))
      (tgBJ L0 j (lpι L0 rP kO) (Fin.append xp e))
      (tgLgv L0 i j (lyTie L0 i j) (lpι L0 rP kO) (Fin.append xp e)) 0 0)

private theorem lyRho_small (ρ : ℝ) (hρ : (fun _ : Fin 1 => ρ) ∈ ball (fun _ => 0) (1 / 2)) :
    |ρ| < 1 / 2 := by
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hρ
  have h := hρ 0
  simpa [Real.norm_eq_abs] using h

private theorem lyRho_positive (ρ : ℝ) (hρ : (fun _ : Fin 1 => ρ) ∈ ball (fun _ => 0) (1 / 2)) :
    0 < 1 + ρ := by
  have h := lyRho_small ρ hρ
  linarith [(abs_lt.mp h).1]

private theorem lyReadTrimE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (z : Space (lyDA G L0 i j hthr lib)) (hρr : ρ.RegularAt z)
    (hρ : (fun _ : Fin 1 => ρ.eval z) ∈ ball (fun _ => 0) (1 / 2))
    (m : Fin (kO + rP)) : (lyReadTrimE G L0 i j hthr lib t ρ m).RegularAt z := by
  refine Fin.addCases (fun m => ?_) (fun m => ?_) m
  · simp only [lyReadTrimE, Fin.append_left]
    trivial
  · simp only [lyReadTrimE, Fin.append_right]
    split_ifs with hs
    · have hp := lyPowArg_ball (ρ.eval z) hρ
      exact ⟨trivial, ⟨trivial, ⟨(fun _ => ⟨trivial, hρr⟩), hp⟩⟩⟩
    · trivial

private theorem lyReadTrimCoord_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space lyNB)
    (w w' : Space (lyNA G + 1)) (t : Fin 4) (bq : Fin lyNB) (m : Fin (kO + rP)) :
    (lyReadTrimE G L0 i j hthr lib t (.coordinate (lyB L0 i j (lyNA G) bq)) m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyReadTrimE G L0 i j hthr lib t (.coordinate (lyB L0 i j (lyNA G) bq)) m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w') := by
  refine Fin.addCases (fun m => ?_) (fun m => ?_) m
  · simp [lyReadTrimE, TerminalExpression.eval, lyOc, lyP, tgPt_p, Fin.append_left]
  · simp only [lyReadTrimE, Fin.append_right]
    split_ifs with hs
    · have hsum :
          (∑ x, supp1 (lyT L0 i j lyNB (lyNA G) t) (N.profiles.clockPower m : ℝ) x *
              tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w x) =
          ∑ x, supp1 (lyT L0 i j lyNB (lyNA G) t) (N.profiles.clockPower m : ℝ) x *
              tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w' x := by
        rw [supp1_sum, supp1_sum]
        simp [lyT, tgPt_tie]
      simp only [TerminalExpression.eval]
      rw [hsum]
      simp [TerminalExpression.eval, lyCc, lyP, lyT, lyB, tgPt_p, tgPt_tie, tgPt_b]
    · simp [TerminalExpression.eval, lyCc, lyP, lyT, lyB, tgPt_p, tgPt_tie, tgPt_b]

private theorem lySlot1E_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (m : Fin rP)
    (hρ : (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 0)) ∈ ball (fun _ => 0) (1 / 2))
    (hread : (fun l => (lyReadTrimE G L0 i j hthr lib 0
      (.coordinate (lyB L0 i j (lyNA G) 0)) l).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lySlot1E G L0 i j hthr lib m).RegularAt z := by
  have hpow := lyPowArg_ball (z (lyB L0 i j (lyNA G) 0)) hρ
  have hreadreg : ∀ l, (lyReadTrimE G L0 i j hthr lib 0
      (.coordinate (lyB L0 i j (lyNA G) 0)) l).RegularAt z := by
    intro l
    exact lyReadTrimE_reg G L0 i j hthr lib 0 (.coordinate (lyB L0 i j (lyNA G) 0))
      z trivial (by simpa only [TerminalExpression.eval] using hρ) l
  simp only [lySlot1E]
  refine ⟨trivial, ⟨trivial, ⟨?_, ?_⟩⟩⟩
  · exact ⟨(fun _ => by simp [TerminalExpression.RegularAt]), hpow⟩
  · exact ⟨hreadreg, hread⟩

private theorem lySlot2E_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (m : Fin rP)
    (hρ : (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 1)) ∈ ball (fun _ => 0) (1 / 2))
    (hread : (fun l => (lyReadTrimE G L0 i j hthr lib 2
      (.coordinate (lyB L0 i j (lyNA G) 1)) l).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lySlot2E G L0 i j hthr lib m).RegularAt z := by
  have hpow := lyPowArg_ball (z (lyB L0 i j (lyNA G) 1)) hρ
  have hreadreg : ∀ l, (lyReadTrimE G L0 i j hthr lib 2
      (.coordinate (lyB L0 i j (lyNA G) 1)) l).RegularAt z := by
    intro l
    exact lyReadTrimE_reg G L0 i j hthr lib 2 (.coordinate (lyB L0 i j (lyNA G) 1))
      z trivial (by simpa only [TerminalExpression.eval] using hρ) l
  simp only [lySlot2E]
  refine ⟨trivial, ⟨trivial, ⟨?_, ?_⟩⟩⟩
  · exact ⟨(fun _ => by simp [TerminalExpression.RegularAt]), hpow⟩
  · exact ⟨hreadreg, hread⟩

private theorem lySlot1E_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space lyNB)
    (w w' : Space (lyNA G + 1)) (m : Fin rP) :
    (lySlot1E G L0 i j hthr lib m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lySlot1E G L0 i j hthr lib m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w') := by
  have hread : (fun l => (lyReadTrimE G L0 i j hthr lib 0
      (.coordinate (lyB L0 i j (lyNA G) 0)) l).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
    fun l => (lyReadTrimE G L0 i j hthr lib 0
      (.coordinate (lyB L0 i j (lyNA G) 0)) l).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w') := by
    funext l
    exact lyReadTrimCoord_w_inv G L0 i j hthr lib xp e bi bj lg v w w' 0 0 l
  simp only [lySlot1E, TerminalExpression.eval]
  congr 1
  · simp [lyCc, lyP, tgPt_p]
  · congr 1
    · simp [lySupp2_sum, lyT, tgPt_tie]
    · congr 1
      · simp [lyOpPow, lyB, tgPt_b]
      · simp only [lyOpSh]
        rw [hread]

private theorem lySlot2E_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space lyNB)
    (w w' : Space (lyNA G + 1)) (m : Fin rP) :
    (lySlot2E G L0 i j hthr lib m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lySlot2E G L0 i j hthr lib m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w') := by
  have hread : (fun l => (lyReadTrimE G L0 i j hthr lib 2
      (.coordinate (lyB L0 i j (lyNA G) 1)) l).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
    fun l => (lyReadTrimE G L0 i j hthr lib 2
      (.coordinate (lyB L0 i j (lyNA G) 1)) l).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w') := by
    funext l
    exact lyReadTrimCoord_w_inv G L0 i j hthr lib xp e bi bj lg v w w' 2 1 l
  simp only [lySlot2E, TerminalExpression.eval]
  congr 1
  · simp [lyCc, lyP, tgPt_p]
  · congr 1
    · simp [lySupp2_sum, lyT, tgPt_tie]
    · congr 1
      · simp [lyOpPow, lyB, tgPt_b]
      · simp only [lyOpSh]
        rw [hread]

private theorem lyPureArgE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space lyNB)
    (w w' : Space (lyNA G + 1)) (m : Fin rP) :
    (lyPureArgE G L0 i j hthr lib m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyPureArgE G L0 i j hthr lib m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w') := by
  by_cases hstate : N.profiles.statePower m = 0
  · by_cases hσ : G.σ = true
    · simpa [lyPureArgE, hstate, hσ] using
        lySlot1E_w_inv G L0 i j hthr lib xp e bi bj lg v w w' m
    · simpa [lyPureArgE, hstate, hσ] using
        lySlot2E_w_inv G L0 i j hthr lib xp e bi bj lg v w w' m
  · simp [lyPureArgE, hstate, TerminalExpression.eval]

private theorem lyLeftArgE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space lyNB)
    (w w' : Space (lyNA G + 1)) (m : Fin G.spec.left.count) :
    (lyLeftArgE G L0 i j hthr lib m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyLeftArgE G L0 i j hthr lib m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w') := by
  let PT : Space (lyNA G + 1) → Space (lyDA G L0 i j hthr lib) := fun ww =>
    tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v ww
  let m' : Fin rP := Fin.cast (lySpecLeftCount G) m
  let ex : TerminalExpression (lyP0 G L0 i j hthr lib) :=
    .affineExponential 0 (supp1 (lyB L0 i j (lyNA G) 2)
      (sgnB G.κ * (N.profiles.statePower m' : ℝ)))
  let pow : TerminalExpression (lyP0 G L0 i j hthr lib) :=
    .rationalPower (lyB L0 i j (lyNA G) 9) (N.profiles.clockPower m')
  let one : TerminalExpression (lyP0 G L0 i j hthr lib) := .constant 1
  change (lyLeftArgE G L0 i j hthr lib m).eval (PT w) =
    (lyLeftArgE G L0 i j hthr lib m).eval (PT w')
  dsimp [lyLeftArgE]
  by_cases hside : leftSide (sgnB G.κ * sgnB G.σ) N.profiles.statePower
      (Fin.cast (lySpecLeftCount G) m)
  · by_cases hσ : G.σ = true
    · simp only [if_pos hside, if_pos hσ]
      have hs : (lySlot1E G L0 i j hthr lib (Fin.cast (lySpecLeftCount G) m)).eval (PT w) =
          (lySlot1E G L0 i j hthr lib (Fin.cast (lySpecLeftCount G) m)).eval (PT w') :=
        lySlot1E_w_inv G L0 i j hthr lib xp e bi bj lg v w w' (Fin.cast (lySpecLeftCount G) m)
      have he : ex.eval (PT w) = ex.eval (PT w') := by
        simp only [ex, TerminalExpression.eval]
        congr 1
        rw [supp1_sum, supp1_sum]
        simp [lyB, PT]
      change (lySlot1E G L0 i j hthr lib (Fin.cast (lySpecLeftCount G) m)).eval (PT w) *
          (ex.eval (PT w) * one.eval (PT w)) = _
      rw [hs, he]
      rfl
    · simp only [if_pos hside, if_neg hσ]
      have hs : (lySlot1E G L0 i j hthr lib (Fin.cast (lySpecLeftCount G) m)).eval (PT w) =
          (lySlot1E G L0 i j hthr lib (Fin.cast (lySpecLeftCount G) m)).eval (PT w') :=
        lySlot1E_w_inv G L0 i j hthr lib xp e bi bj lg v w w' (Fin.cast (lySpecLeftCount G) m)
      have he : ex.eval (PT w) = ex.eval (PT w') := by
        simp only [ex, TerminalExpression.eval]
        congr 1
        rw [supp1_sum, supp1_sum]
        simp [lyB, PT]
      have hp : pow.eval (PT w) = pow.eval (PT w') := by
        simp [pow, TerminalExpression.eval, lyB, PT]
      change (lySlot1E G L0 i j hthr lib (Fin.cast (lySpecLeftCount G) m)).eval (PT w) *
        (ex.eval (PT w) * pow.eval (PT w)) = _
      rw [hs, he, hp]
      rfl
  · simp [if_neg hside, TerminalExpression.eval]

private theorem lyRightArgE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space lyNB)
    (w w' : Space (lyNA G + 1)) (m : Fin G.spec.right.count) :
    (lyRightArgE G L0 i j hthr lib m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyRightArgE G L0 i j hthr lib m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w') := by
  let PT : Space (lyNA G + 1) → Space (lyDA G L0 i j hthr lib) := fun ww =>
    tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v ww
  let m' : Fin rP := Fin.cast (lySpecRightCount G) m
  let ex : TerminalExpression (lyP0 G L0 i j hthr lib) :=
    .affineExponential 0 (supp1 (lyB L0 i j (lyNA G) 3)
      (sgnB G.κ * (N.profiles.statePower m' : ℝ)))
  let pow : TerminalExpression (lyP0 G L0 i j hthr lib) :=
    .rationalPower (lyB L0 i j (lyNA G) 10) (N.profiles.clockPower m')
  let one : TerminalExpression (lyP0 G L0 i j hthr lib) := .constant 1
  change (lyRightArgE G L0 i j hthr lib m).eval (PT w) =
    (lyRightArgE G L0 i j hthr lib m).eval (PT w')
  dsimp [lyRightArgE]
  by_cases hside : rightSide (sgnB G.κ * sgnB G.σ) N.profiles.statePower
      (Fin.cast (lySpecRightCount G) m)
  · by_cases hσ : G.σ = true
    · simp only [if_pos hside, if_pos hσ]
      have hs : (lySlot2E G L0 i j hthr lib (Fin.cast (lySpecRightCount G) m)).eval (PT w) =
          (lySlot2E G L0 i j hthr lib (Fin.cast (lySpecRightCount G) m)).eval (PT w') :=
        lySlot2E_w_inv G L0 i j hthr lib xp e bi bj lg v w w' (Fin.cast (lySpecRightCount G) m)
      have he : ex.eval (PT w) = ex.eval (PT w') := by
        simp only [ex, TerminalExpression.eval]
        congr 1
        rw [supp1_sum, supp1_sum]
        simp [lyB, PT]
      have hp : pow.eval (PT w) = pow.eval (PT w') := by
        simp [pow, TerminalExpression.eval, lyB, PT]
      change (lySlot2E G L0 i j hthr lib (Fin.cast (lySpecRightCount G) m)).eval (PT w) *
        (ex.eval (PT w) * pow.eval (PT w)) = _
      rw [hs, he, hp]
      rfl
    · simp only [if_pos hside, if_neg hσ]
      have hs : (lySlot2E G L0 i j hthr lib (Fin.cast (lySpecRightCount G) m)).eval (PT w) =
          (lySlot2E G L0 i j hthr lib (Fin.cast (lySpecRightCount G) m)).eval (PT w') :=
        lySlot2E_w_inv G L0 i j hthr lib xp e bi bj lg v w w' (Fin.cast (lySpecRightCount G) m)
      have he : ex.eval (PT w) = ex.eval (PT w') := by
        simp only [ex, TerminalExpression.eval]
        congr 1
        rw [supp1_sum, supp1_sum]
        simp [lyB, PT]
      change (lySlot2E G L0 i j hthr lib (Fin.cast (lySpecRightCount G) m)).eval (PT w) *
        (ex.eval (PT w) * one.eval (PT w)) = _
      rw [hs, he]
      rfl
  · simp [if_neg hside, TerminalExpression.eval]

private theorem lyLeftArgE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (m : Fin G.spec.left.count)
    (hslot : (lySlot1E G L0 i j hthr lib (Fin.cast (lySpecLeftCount G) m)).RegularAt z)
    (h9 : 0 < z (lyB L0 i j (lyNA G) 9)) :
    (lyLeftArgE G L0 i j hthr lib m).RegularAt z := by
  rcases hslot with ⟨hCc, ⟨hAffine, ⟨hPow, hSh⟩⟩⟩
  have hslot' : (lySlot1E G L0 i j hthr lib (Fin.cast (lySpecLeftCount G) m)).RegularAt z :=
    ⟨hCc, ⟨hAffine, ⟨hPow, hSh⟩⟩⟩
  dsimp [lyLeftArgE]
  by_cases hside : leftSide (sgnB G.κ * sgnB G.σ) N.profiles.statePower
      (Fin.cast (lySpecLeftCount G) m)
  · simp only [if_pos hside]
    have hfac : (if G.σ then
        (TerminalExpression.constant 1 : TerminalExpression (lyP0 G L0 i j hthr lib))
      else TerminalExpression.rationalPower (lyB L0 i j (lyNA G) 9)
        (N.profiles.clockPower (Fin.cast (lySpecLeftCount G) m))).RegularAt z := by
      by_cases hσ : G.σ = true
      · simp [hσ, TerminalExpression.RegularAt]
      · simpa [hσ, TerminalExpression.RegularAt] using h9
    exact ⟨hslot', ⟨trivial, hfac⟩⟩
  · simp only [if_neg hside, TerminalExpression.RegularAt]

private theorem lyRightArgE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (m : Fin G.spec.right.count)
    (hslot : (lySlot2E G L0 i j hthr lib (Fin.cast (lySpecRightCount G) m)).RegularAt z)
    (h10 : 0 < z (lyB L0 i j (lyNA G) 10)) :
    (lyRightArgE G L0 i j hthr lib m).RegularAt z := by
  rcases hslot with ⟨hCc, ⟨hAffine, ⟨hPow, hSh⟩⟩⟩
  have hslot' : (lySlot2E G L0 i j hthr lib (Fin.cast (lySpecRightCount G) m)).RegularAt z :=
    ⟨hCc, ⟨hAffine, ⟨hPow, hSh⟩⟩⟩
  dsimp [lyRightArgE]
  by_cases hside : rightSide (sgnB G.κ * sgnB G.σ) N.profiles.statePower
      (Fin.cast (lySpecRightCount G) m)
  · simp only [if_pos hside]
    have hfac : (if G.σ then
        TerminalExpression.rationalPower (lyB L0 i j (lyNA G) 10)
          (N.profiles.clockPower (Fin.cast (lySpecRightCount G) m))
      else (TerminalExpression.constant 1 : TerminalExpression (lyP0 G L0 i j hthr lib))).RegularAt z := by
      by_cases hσ : G.σ = true
      · simpa [hσ, TerminalExpression.RegularAt] using h10
      · simp [hσ, TerminalExpression.RegularAt]
    exact ⟨hslot', ⟨trivial, hfac⟩⟩
  · simp only [if_neg hside, TerminalExpression.RegularAt]

private theorem lyReadTrimE_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (z : Space (lyDA G L0 i j hthr lib))
    (hρ : (fun _ : Fin 1 => ρ.eval z) ∈ ball (fun _ => 0) (1 / 2)) :
    (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval z) =
      readIn N (fun m => z (lyOc G L0 i j lyNB (lyNA G) m))
        (fun m => z (lyCc G L0 i j lyNB (lyNA G) m))
        (z (lyT L0 i j lyNB (lyNA G) t) + Real.log (1 + ρ.eval z)) := by
  funext m
  refine Fin.addCases (fun m => ?_) (fun m => ?_) m
  · simp [lyReadTrimE, readIn, TerminalExpression.eval, lyOc, Fin.append_left]
  · simp only [lyReadTrimE, Fin.append_right]
    split_ifs with hs
    · simp only [TerminalExpression.eval, lyOpPow, lyCc, lyP, lyT, supp1_sum]
      have hpow : Real.rpow (1 + ρ.eval z) (N.profiles.clockPower m : ℝ) =
          Real.exp (Real.log (1 + ρ.eval z) * (N.profiles.clockPower m : ℝ)) :=
        Real.rpow_def_of_pos (lyRho_positive (ρ.eval z) hρ) _
      rw [hpow]
      simp only [readIn, pureY, hs, ite_true, Fin.append_right, zero_add]
      rw [← Real.exp_add]
      have harg : (N.profiles.clockPower m : ℝ) * z (lyT L0 i j lyNB (lyNA G) t) +
          Real.log (1 + ρ.eval z) * (N.profiles.clockPower m : ℝ) =
          (N.profiles.clockPower m : ℝ) *
            (z (lyT L0 i j lyNB (lyNA G) t) + Real.log (1 + ρ.eval z)) := by ring
      have harg' : (N.profiles.clockPower m : ℝ) *
            z (tgTieI L0 i j (lpDim L0 rP kO) lyNB (lyNA G) t) +
          Real.log (1 + ρ.eval z) * (N.profiles.clockPower m : ℝ) =
          (N.profiles.clockPower m : ℝ) *
            (z (tgTieI L0 i j (lpDim L0 rP kO) lyNB (lyNA G) t) +
              Real.log (1 + ρ.eval z)) := by
        simpa [lyT] using harg
      rw [harg']
    · simp [TerminalExpression.eval, readIn, pureY, hs, Fin.append_left, Fin.append_right]

private abbrev lyOneBallIdx := Fin 1 × Bool
private abbrev lyReadBallIdx (r k : ℕ) := Fin (k + r) × Bool
private abbrev lyTrimBallIdx (r k : ℕ) := Fin (1 + 1 + r + k) × Bool

private abbrev lyExtBIdx (r k : ℕ) :=
  lyOneBallIdx ⊕ (lyOneBallIdx ⊕ (lyReadBallIdx r k ⊕ (lyReadBallIdx r k ⊕
    (lyReadBallIdx r k ⊕ (lyReadBallIdx r k ⊕ (lyTrimBallIdx r k ⊕ (lyTrimBallIdx r k ⊕ Fin 9)))))))

private abbrev lyExtGraphIdx (r k : ℕ) :=
  lyOneBallIdx ⊕ (lyOneBallIdx ⊕ (lyReadBallIdx r k ⊕ (lyReadBallIdx r k ⊕ Fin 2)))

private def lyBaseScalarE (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Fin 9 → TerminalExpression (lyP0 G L0 i j hthr lib) :=
  ![.mul (.constant (sgnB G.κ)) (.coordinate (lyBc G L0 i j lyNB (lyNA G))),
    .coordinate (lyEnd L0 i j lyNB (lyNA G) 0),
    .coordinate (lyEnd L0 i j lyNB (lyNA G) 1),
    .coordinate (lyEnd L0 i j lyNB (lyNA G) 2),
    .coordinate (lyEnd L0 i j lyNB (lyNA G) 3),
    lyW1E G L0 i j hthr lib,
    lyW2E G L0 i j hthr lib,
    lyLenE G L0 i j hthr lib,
    lyOuterE G L0 i j hthr lib]

private def lyExtBM (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    lyExtBIdx rP kO → TerminalExpression (lyP0 G L0 i j hthr lib)
  | .inl q => ballM (fun _ : Fin 1 => lyRhoE G L0 i j hthr lib 0) (fun _ => 0) (1 / 2) q
  | .inr (.inl q) => ballM (fun _ : Fin 1 => lyRhoE G L0 i j hthr lib 2) (fun _ => 0) (1 / 2) q
  | .inr (.inr (.inl q)) => ballM (lyReadE G L0 i j hthr lib 0) (readCenter G.ω₀)
      (G.K.ρ₁ / 2) q
  | .inr (.inr (.inr (.inl q))) => ballM (lyReadE G L0 i j hthr lib 2) (readCenter G.ω₀)
      (G.K.ρ₁ / 2) q
  | .inr (.inr (.inr (.inr (.inl q)))) =>
      ballM (lyReadTrimE G L0 i j hthr lib 0 (lyRhoE G L0 i j hthr lib 0))
        (readCenter G.ω₀) (G.K.ρ₁ / 2) q
  | .inr (.inr (.inr (.inr (.inr (.inl q))))) =>
      ballM (lyReadTrimE G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2))
        (readCenter G.ω₀) (G.K.ρ₁ / 2) q
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))) =>
      ballM (lyTrimArgsE G L0 i j hthr lib 0 1 (lyRhoE G L0 i j hthr lib 0))
        G.opF.center G.opF.radius q
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl q))))))) =>
      ballM (lyTrimArgsE G L0 i j hthr lib 2 3 (lyRhoE G L0 i j hthr lib 2))
        G.opB.center G.opB.radius q
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr q))))))) =>
      lyBaseScalarE G L0 i j hthr lib q

private def lyExtGM (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    lyExtGraphIdx rP kO → TerminalExpression (lyP0 G L0 i j hthr lib)
  | .inl q => ballM (fun _ : Fin 1 => .coordinate (lyB L0 i j (lyNA G) 0)) (fun _ => 0) (1 / 2) q
  | .inr (.inl q) => ballM (fun _ : Fin 1 => .coordinate (lyB L0 i j (lyNA G) 1)) (fun _ => 0) (1 / 2) q
  | .inr (.inr (.inl q)) =>
      ballM (lyReadTrimE G L0 i j hthr lib 0 (.coordinate (lyB L0 i j (lyNA G) 0)))
        (readCenter G.ω₀) (G.K.ρ₁ / 2) q
  | .inr (.inr (.inr (.inl q))) =>
      ballM (lyReadTrimE G L0 i j hthr lib 2 (.coordinate (lyB L0 i j (lyNA G) 1)))
        (readCenter G.ω₀) (G.K.ρ₁ / 2) q
  | .inr (.inr (.inr (.inr q))) =>
      .add (.coordinate (lyB L0 i j (lyNA G) (if q = 0 then 9 else 10))) (.constant 0)

private theorem lyExpr_contOn {Dm calls : ℕ} {Qc : Fin calls → PrimitiveCall Dm}
    {S : Set (Space Dm)} (f : TerminalExpression Qc)
    (hreg : ∀ z ∈ S, f.RegularAt z) : ContinuousOn (fun z => f.eval z) S := by
  intro z hz
  exact (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ (hreg z hz)).continuousAt.continuousWithinAt

private theorem lyVec_contOn {Dm calls n : ℕ} {Qc : Fin calls → PrimitiveCall Dm}
    {S : Set (Space Dm)} (f : Fin n → TerminalExpression Qc)
    (hreg : ∀ z ∈ S, ∀ q, (f q).RegularAt z) :
    ContinuousOn (fun z => fun q => (f q).eval z) S := by
  refine continuousOn_pi.2 fun q => ?_
  exact lyExpr_contOn (f q) (fun z hz => hreg z hz q)

private theorem lyRhoE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hB : 0 < sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G))) (t : Fin 4) :
    (lyRhoE G L0 i j hthr lib t).RegularAt z := by
  simp only [lyRhoE]
  refine ⟨trivial, ?_⟩
  refine ⟨?_, trivial⟩
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  simpa only [TerminalExpression.eval] using (ne_of_gt hB)

private theorem lyTrimArgsE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (tl tu : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (z : Space (lyDA G L0 i j hthr lib)) (hEnds : ∀ t : Fin 4, 0 < z (lyEnd L0 i j lyNB (lyNA G) t))
    (hρr : ρ.RegularAt z)
    (q : Fin (1 + 1 + rP + kO)) :
    (lyTrimArgsE G L0 i j hthr lib tl tu ρ q).RegularAt z := by
  have htl := hEnds tl
  have htu := hEnds tu
  refine Fin.addCases (fun q => ?_) (fun k => ?_) q
  · refine Fin.addCases (fun q => ?_) (fun m => ?_) q
    · refine Fin.addCases (fun x => ?_) (fun x => ?_) q
      · fin_cases x
        simp only [lyTrimArgsE, Fin.append_left]
        simp [TerminalExpression.RegularAt]
        exact hρr
      · fin_cases x
        simp only [lyTrimArgsE, Fin.append_left]
        rw [Fin.append_right]
        simpa [TerminalExpression.RegularAt] using ⟨hρr, htl⟩
    · simp only [lyTrimArgsE, Fin.append_left, Fin.append_right, TerminalExpression.RegularAt,
        true_and]
      exact ⟨htl, htu⟩
  · simp [lyTrimArgsE, TerminalExpression.RegularAt]

private theorem lyReadOpE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (z : Space (lyDA G L0 i j hthr lib))
    (hread : (fun m => (lyReadE G L0 i j hthr lib t m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyReadOpE G L0 i j hthr lib t).RegularAt z := by
  exact ⟨fun m => lyReadE_reg G L0 i j hthr lib t z m, hread⟩

private theorem lyReadRestE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (z : Space (lyDA G L0 i j hthr lib))
    (hread : (fun m => (lyReadE G L0 i j hthr lib t m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyReadRestE G L0 i j hthr lib t).RegularAt z := by
  exact ⟨fun m => lyReadE_reg G L0 i j hthr lib t z m, hread⟩

private theorem lyReadLogE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (z : Space (lyDA G L0 i j hthr lib))
    (hread : (fun m => (lyReadE G L0 i j hthr lib t m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyReadLogE G L0 i j hthr lib t).RegularAt z := by
  exact ⟨fun m => lyReadE_reg G L0 i j hthr lib t z m, hread⟩

private theorem lyTrimActE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (z : Space (lyDA G L0 i j hthr lib)) (hρr : ρ.RegularAt z)
    (hρ : (fun _ : Fin 1 => ρ.eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hread : (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyTrimActE G L0 i j hthr lib t ρ).RegularAt z := by
  exact ⟨(fun m => lyReadTrimE_reg G L0 i j hthr lib t ρ z hρr hρ m), hread⟩

private theorem lyTrimRestE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (z : Space (lyDA G L0 i j hthr lib)) (hρr : ρ.RegularAt z)
    (hρ : (fun _ : Fin 1 => ρ.eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hread : (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyTrimRestE G L0 i j hthr lib t ρ).RegularAt z := by
  exact ⟨(fun m => lyReadTrimE_reg G L0 i j hthr lib t ρ z hρr hρ m), hread⟩

private theorem lyTrimLogE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (z : Space (lyDA G L0 i j hthr lib)) (hρr : ρ.RegularAt z)
    (hρ : (fun _ : Fin 1 => ρ.eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hread : (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyTrimLogE G L0 i j hthr lib t ρ).RegularAt z := by
  exact ⟨(fun m => lyReadTrimE_reg G L0 i j hthr lib t ρ z hρr hρ m), hread⟩

private theorem lyTrimOpFE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hEnds : ∀ t : Fin 4, 0 < z (lyEnd L0 i j lyNB (lyNA G) t))
    (hρr : (lyRhoE G L0 i j hthr lib 0).RegularAt z)
    (harg : (fun m => (lyTrimArgsE G L0 i j hthr lib 0 1
      (lyRhoE G L0 i j hthr lib 0) m).eval z) ∈ ball G.opF.center G.opF.radius) :
    (lyTrimOpFE G L0 i j hthr lib).RegularAt z := by
  exact ⟨(fun m => lyTrimArgsE_reg G L0 i j hthr lib 0 1
    (lyRhoE G L0 i j hthr lib 0) z hEnds hρr m), harg⟩

private theorem lyTrimOpBE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hEnds : ∀ t : Fin 4, 0 < z (lyEnd L0 i j lyNB (lyNA G) t))
    (hρr : (lyRhoE G L0 i j hthr lib 2).RegularAt z)
    (harg : (fun m => (lyTrimArgsE G L0 i j hthr lib 2 3
      (lyRhoE G L0 i j hthr lib 2) m).eval z) ∈ ball G.opB.center G.opB.radius) :
    (lyTrimOpBE G L0 i j hthr lib).RegularAt z := by
  exact ⟨(fun m => lyTrimArgsE_reg G L0 i j hthr lib 2 3
    (lyRhoE G L0 i j hthr lib 2) z hEnds hρr m), harg⟩

private theorem lyW0E_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hread : (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyW0E G L0 i j hthr lib).RegularAt z := by
  exact ⟨⟨trivial, trivial⟩, ⟨trivial, lyReadOpE_reg G L0 i j hthr lib 0 z hread⟩⟩

private theorem lyGammaE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hread : (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyGammaE G L0 i j hthr lib).RegularAt z := by
  exact ⟨⟨trivial, trivial⟩, ⟨trivial, lyReadRestE_reg G L0 i j hthr lib 0 z hread⟩⟩

private theorem lyWtE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (z : Space (lyDA G L0 i j hthr lib)) (hρr : ρ.RegularAt z)
    (hρ : (fun _ : Fin 1 => ρ.eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hread : (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyWtE G L0 i j hthr lib t ρ).RegularAt z := by
  refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, ?_⟩
  exact ⟨⟨trivial, hρr⟩, lyTrimActE_reg G L0 i j hthr lib t ρ z hρr hρ hread⟩

private theorem lyIncE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (z : Space (lyDA G L0 i j hthr lib)) (hρr : ρ.RegularAt z)
    (hρ : (fun _ : Fin 1 => ρ.eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hraw : (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2))
    (htrim : (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyIncE G L0 i j hthr lib t ρ).RegularAt z := by
  simp only [lyIncE]
  refine ⟨⟨lyWtE_reg G L0 i j hthr lib t ρ z hρr hρ htrim,
      ⟨trivial, lyW0E_reg G L0 i j hthr lib z hraw⟩⟩,
    ⟨lyGammaE_reg G L0 i j hthr lib z hraw, ?_⟩⟩
  refine ⟨⟨fun _ => hρr, ?_⟩,
    ⟨lyTrimLogE_reg G L0 i j hthr lib t ρ z hρr hρ htrim,
      ⟨trivial, lyReadLogE_reg G L0 i j hthr lib 0 z hraw⟩⟩⟩
  exact hρ

private theorem lyA1E_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hB : 0 < sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G)))
    (hρ : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hraw : (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2))
    (htrim : (fun m => (lyReadTrimE G L0 i j hthr lib 0
      (lyRhoE G L0 i j hthr lib 0) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyA1E G L0 i j hthr lib).RegularAt z := by
  exact lyIncE_reg G L0 i j hthr lib 0 (lyRhoE G L0 i j hthr lib 0) z
    (lyRhoE_reg G L0 i j hthr lib z hB 0) hρ hraw htrim

private theorem lyA2E_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hB : 0 < sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G)))
    (hρ : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hraw : (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2))
    (htrim : (fun m => (lyReadTrimE G L0 i j hthr lib 2
      (lyRhoE G L0 i j hthr lib 2) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyA2E G L0 i j hthr lib).RegularAt z := by
  have hρr := lyRhoE_reg G L0 i j hthr lib z hB 2
  have hwt := lyWtE_reg G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2) z hρr hρ htrim
  have h0 := lyW0E_reg G L0 i j hthr lib z hraw
  have hγ := lyGammaE_reg G L0 i j hthr lib z hraw
  have hlog : (TerminalExpression.analytic 1 lyOpLog1p (fun _ => lyRhoE G L0 i j hthr lib 2)).RegularAt z :=
    ⟨fun _ => hρr, hρ⟩
  have htrimlog := lyTrimLogE_reg G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2)
    z hρr hρ htrim
  have hreadlog := lyReadLogE_reg G L0 i j hthr lib 0 z hraw
  simp only [lyA2E]
  exact ⟨⟨hwt, ⟨trivial, h0⟩⟩,
    ⟨hγ, ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, hlog⟩,
      ⟨htrimlog, ⟨trivial, hreadlog⟩⟩⟩⟩⟩

private theorem lyW1E_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hB : 0 < sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G)))
    (hρ : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval z) ∈ ball (fun _ => 0) (1 / 2))
    (htrim : (fun m => (lyReadTrimE G L0 i j hthr lib 0
      (lyRhoE G L0 i j hthr lib 0) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyW1E G L0 i j hthr lib).RegularAt z := by
  exact lyWtE_reg G L0 i j hthr lib 0 (lyRhoE G L0 i j hthr lib 0) z
    (lyRhoE_reg G L0 i j hthr lib z hB 0) hρ htrim

private theorem lyW2E_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hB : 0 < sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G)))
    (hρ : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval z) ∈ ball (fun _ => 0) (1 / 2))
    (htrim : (fun m => (lyReadTrimE G L0 i j hthr lib 2
      (lyRhoE G L0 i j hthr lib 2) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyW2E G L0 i j hthr lib).RegularAt z := by
  exact lyWtE_reg G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2) z
    (lyRhoE_reg G L0 i j hthr lib z hB 2) hρ htrim

private theorem lyLenE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hB : 0 < sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G)))
    (hρ1 : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hρ2 : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hraw : (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2))
    (htrim1 : (fun m => (lyReadTrimE G L0 i j hthr lib 0
      (lyRhoE G L0 i j hthr lib 0) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2))
    (htrim2 : (fun m => (lyReadTrimE G L0 i j hthr lib 2
      (lyRhoE G L0 i j hthr lib 2) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyLenE G L0 i j hthr lib).RegularAt z := by
  have h1 := lyA1E_reg G L0 i j hthr lib z hB hρ1 hraw htrim1
  have h2 := lyA2E_reg G L0 i j hthr lib z hB hρ2 hraw htrim2
  simp only [lyLenE]
  exact ⟨trivial, ⟨h2, ⟨trivial, h1⟩⟩⟩

private theorem lyOuterE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hB : 0 < sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G)))
    (hρ1 : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hρ2 : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hraw : (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2))
    (htrim1 : (fun m => (lyReadTrimE G L0 i j hthr lib 0
      (lyRhoE G L0 i j hthr lib 0) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2))
    (htrim2 : (fun m => (lyReadTrimE G L0 i j hthr lib 2
      (lyRhoE G L0 i j hthr lib 2) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyOuterE G L0 i j hthr lib).RegularAt z := by
  have hlen := lyLenE_reg G L0 i j hthr lib z hB hρ1 hρ2 hraw htrim1 htrim2
  cases hs : G.σ
  · simp only [lyOuterE, lyInnerWE, hs]
    exact ⟨lyW2E_reg G L0 i j hthr lib z hB hρ2 htrim2, hlen⟩
  · simp only [lyOuterE, lyInnerWE, hs]
    exact ⟨lyW1E_reg G L0 i j hthr lib z hB hρ1 htrim1, hlen⟩

private def lyExtB0 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  {z | 0 < (lyBaseScalarE G L0 i j hthr lib 0).eval z ∧
    ∀ t : Fin 4, 0 < z (lyEnd L0 i j lyNB (lyNA G) t)}

private def lyExtB1 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB0 G L0 i j hthr lib ∩
    {z | (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval z) ∈ ball (fun _ => 0) (1 / 2)}

private def lyExtB2 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB1 G L0 i j hthr lib ∩
    {z | (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval z) ∈ ball (fun _ => 0) (1 / 2)}

private def lyExtB3 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB2 G L0 i j hthr lib ∩
    {z | (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)}

private def lyExtB4 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB3 G L0 i j hthr lib ∩
    {z | (fun m => (lyReadE G L0 i j hthr lib 2 m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)}

private def lyExtB5 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB4 G L0 i j hthr lib ∩ {z | (fun m => (lyReadTrimE G L0 i j hthr lib 0
    (lyRhoE G L0 i j hthr lib 0) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)}

private def lyExtB6 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB5 G L0 i j hthr lib ∩ {z | (fun m => (lyReadTrimE G L0 i j hthr lib 2
    (lyRhoE G L0 i j hthr lib 2) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)}

private def lyExtB7 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB6 G L0 i j hthr lib ∩ {z | (fun m => (lyTrimArgsE G L0 i j hthr lib 0 1
    (lyRhoE G L0 i j hthr lib 0) m).eval z) ∈ ball G.opF.center G.opF.radius}

private def lyExtB8 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB7 G L0 i j hthr lib ∩ {z | (fun m => (lyTrimArgsE G L0 i j hthr lib 2 3
    (lyRhoE G L0 i j hthr lib 2) m).eval z) ∈ ball G.opB.center G.opB.radius}

private def lyExtB9 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB8 G L0 i j hthr lib ∩ {z | 0 < (lyW1E G L0 i j hthr lib).eval z}

private def lyExtB10 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB9 G L0 i j hthr lib ∩ {z | 0 < (lyW2E G L0 i j hthr lib).eval z}

private def lyExtB11 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB10 G L0 i j hthr lib ∩ {z | 0 < (lyLenE G L0 i j hthr lib).eval z}

private def lyExtB12 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB11 G L0 i j hthr lib ∩ {z | 0 < (lyOuterE G L0 i j hthr lib).eval z}

private def lyExtB (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB12 G L0 i j hthr lib

private def lyExtG0 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtB G L0 i j hthr lib ∩ {z | (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 0)) ∈ ball (fun _ => 0) (1 / 2)}

private def lyExtG1 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtG0 G L0 i j hthr lib ∩ {z | (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 1)) ∈ ball (fun _ => 0) (1 / 2)}

private def lyExtG2 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtG1 G L0 i j hthr lib ∩ {z | (fun m =>
    (lyReadTrimE G L0 i j hthr lib 0 (.coordinate (lyB L0 i j (lyNA G) 0)) m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2)}

private def lyExtG3 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtG2 G L0 i j hthr lib ∩ {z | (fun m =>
    (lyReadTrimE G L0 i j hthr lib 2 (.coordinate (lyB L0 i j (lyNA G) 1)) m).eval z) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2)}

private def lyExtG4 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtG3 G L0 i j hthr lib ∩ {z | 0 < z (lyB L0 i j (lyNA G) 9) ∧ 0 < z (lyB L0 i j (lyNA G) 10)}

private def lyExt (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  lyExtG4 G L0 i j hthr lib

private theorem lyBallStep_open {Dm calls n : ℕ} {Qc : Fin calls → PrimitiveCall Dm}
    {S : Set (Space Dm)} (hS : IsOpen S) (f : Fin n → TerminalExpression Qc)
    (hreg : ∀ z ∈ S, ∀ q, (f q).RegularAt z) (center : Space n) (radius : ℝ) :
    IsOpen (S ∩ {z | (fun q => (f q).eval z) ∈ ball center radius}) := by
  exact (lyVec_contOn f hreg).isOpen_inter_preimage hS isOpen_ball

private theorem lyPositiveStep_open {Dm calls : ℕ} {Qc : Fin calls → PrimitiveCall Dm}
    {S : Set (Space Dm)} (hS : IsOpen S) (f : TerminalExpression Qc)
    (hreg : ∀ z ∈ S, f.RegularAt z) :
    IsOpen (S ∩ {z | 0 < f.eval z}) := by
  exact (lyExpr_contOn f hreg).isOpen_inter_preimage hS isOpen_Ioi

private theorem lyExtB4_unpack (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExtB4 G L0 i j hthr lib) :
    z ∈ lyExtB0 G L0 i j hthr lib ∧
      (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval z) ∈ ball (fun _ => 0) (1 / 2) ∧
      (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval z) ∈ ball (fun _ => 0) (1 / 2) ∧
      (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyReadE G L0 i j hthr lib 2 m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) := by
  rcases hz with ⟨⟨⟨⟨hB0, hρ0⟩, hρ2⟩, hread0⟩, hread2⟩
  exact ⟨hB0, hρ0, hρ2, hread0, hread2⟩

private theorem lyExtB6_unpack (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExtB6 G L0 i j hthr lib) :
    z ∈ lyExtB0 G L0 i j hthr lib ∧
      (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval z) ∈ ball (fun _ => 0) (1 / 2) ∧
      (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval z) ∈ ball (fun _ => 0) (1 / 2) ∧
      (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyReadE G L0 i j hthr lib 2 m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 0 (lyRhoE G L0 i j hthr lib 0) m).eval z) ∈
        ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2) m).eval z) ∈
        ball (readCenter G.ω₀) (G.K.ρ₁ / 2) := by
  rcases hz with ⟨hB5, htrim2⟩
  rcases hB5 with ⟨hB4, htrim1⟩
  rcases lyExtB4_unpack G L0 i j hthr lib z hB4 with
    ⟨hB0, hρ0, hρ2, hread0, hread2⟩
  exact ⟨hB0, hρ0, hρ2, hread0, hread2, htrim1, htrim2⟩

private theorem lyExtB8_unpack (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExtB8 G L0 i j hthr lib) :
    z ∈ lyExtB0 G L0 i j hthr lib ∧
      (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval z) ∈ ball (fun _ => 0) (1 / 2) ∧
      (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval z) ∈ ball (fun _ => 0) (1 / 2) ∧
      (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyReadE G L0 i j hthr lib 2 m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 0 (lyRhoE G L0 i j hthr lib 0) m).eval z) ∈
        ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2) m).eval z) ∈
        ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyTrimArgsE G L0 i j hthr lib 0 1 (lyRhoE G L0 i j hthr lib 0) m).eval z) ∈
        ball G.opF.center G.opF.radius ∧
      (fun m => (lyTrimArgsE G L0 i j hthr lib 2 3 (lyRhoE G L0 i j hthr lib 2) m).eval z) ∈
        ball G.opB.center G.opB.radius := by
  rcases hz with ⟨hB7, hargB⟩
  rcases hB7 with ⟨hB6, hargF⟩
  rcases lyExtB6_unpack G L0 i j hthr lib z hB6 with
    ⟨hB0, hρ0, hρ2, hread0, hread2, htrim1, htrim2⟩
  exact ⟨hB0, hρ0, hρ2, hread0, hread2, htrim1, htrim2, hargF, hargB⟩

private theorem lyExtB0_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB0 G L0 i j hthr lib) := by
  have hκeval (z : Space (lyDA G L0 i j hthr lib)) :
      (lyBaseScalarE G L0 i j hthr lib 0).eval z =
        sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G)) := by
    simp [lyBaseScalarE, TerminalExpression.eval, lyBc]
  have hκ : IsOpen {z : Space (lyDA G L0 i j hthr lib) |
      0 < sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G))} :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_apply _))
  have hEnds : IsOpen {z : Space (lyDA G L0 i j hthr lib) |
      ∀ t : Fin 4, 0 < z (lyEnd L0 i j lyNB (lyNA G) t)} := by
    have heq : {z : Space (lyDA G L0 i j hthr lib) |
        ∀ t : Fin 4, 0 < z (lyEnd L0 i j lyNB (lyNA G) t)} =
        ⋂ t : Fin 4, {z | 0 < z (lyEnd L0 i j lyNB (lyNA G) t)} := by
      ext z
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun t =>
      isOpen_lt continuous_const (continuous_apply (lyEnd L0 i j lyNB (lyNA G) t))
  have heq : lyExtB0 G L0 i j hthr lib =
      {z | 0 < sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G)) ∧
        ∀ t : Fin 4, 0 < z (lyEnd L0 i j lyNB (lyNA G) t)} := by
    ext z
    simp only [lyExtB0, Set.mem_setOf_eq, hκeval]
  rw [heq]
  exact hκ.inter hEnds

private theorem lyExtB1_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB1 G L0 i j hthr lib) := by
  apply lyBallStep_open (lyExtB0_open G L0 i j hthr lib)
  · intro z hz _
    exact lyRhoE_reg G L0 i j hthr lib z hz.1 0

private theorem lyExtB2_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB2 G L0 i j hthr lib) := by
  apply lyBallStep_open (lyExtB1_open G L0 i j hthr lib)
  · intro z hz _
    exact lyRhoE_reg G L0 i j hthr lib z hz.1.1 2

private theorem lyExtB3_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB3 G L0 i j hthr lib) := by
  apply lyBallStep_open (lyExtB2_open G L0 i j hthr lib)
  · intro z _ q
    exact lyReadE_reg G L0 i j hthr lib 0 z q

private theorem lyExtB4_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB4 G L0 i j hthr lib) := by
  apply lyBallStep_open (lyExtB3_open G L0 i j hthr lib)
  · intro z _ q
    exact lyReadE_reg G L0 i j hthr lib 2 z q

private theorem lyExtB5_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB5 G L0 i j hthr lib) := by
  apply lyBallStep_open (lyExtB4_open G L0 i j hthr lib)
  · intro z hz q
    rcases lyExtB4_unpack G L0 i j hthr lib z hz with ⟨hB0, hρ0, hρ2, _, _⟩
    exact lyReadTrimE_reg G L0 i j hthr lib 0 (lyRhoE G L0 i j hthr lib 0) z
      (lyRhoE_reg G L0 i j hthr lib z hB0.1 0) hρ0 q

private theorem lyExtB6_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB6 G L0 i j hthr lib) := by
  apply lyBallStep_open (lyExtB5_open G L0 i j hthr lib)
  · intro z hz q
    rcases lyExtB4_unpack G L0 i j hthr lib z hz.1 with
      ⟨hB0, hρ0, hρ2, _, _⟩
    exact lyReadTrimE_reg G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2) z
      (lyRhoE_reg G L0 i j hthr lib z hB0.1 2) hρ2 q

private theorem lyExtB7_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB7 G L0 i j hthr lib) := by
  apply lyBallStep_open (lyExtB6_open G L0 i j hthr lib)
  · intro z hz q
    rcases lyExtB6_unpack G L0 i j hthr lib z hz with
      ⟨hB0, hρ0, _, _, _, _, _⟩
    exact lyTrimArgsE_reg G L0 i j hthr lib 0 1 (lyRhoE G L0 i j hthr lib 0) z hB0.2
      (lyRhoE_reg G L0 i j hthr lib z hB0.1 0) q

private theorem lyExtB8_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB8 G L0 i j hthr lib) := by
  apply lyBallStep_open (lyExtB7_open G L0 i j hthr lib)
  · intro z hz q
    rcases lyExtB6_unpack G L0 i j hthr lib z hz.1 with
      ⟨hB0, _, hρ2, _, _, _, _⟩
    exact lyTrimArgsE_reg G L0 i j hthr lib 2 3 (lyRhoE G L0 i j hthr lib 2) z hB0.2
      (lyRhoE_reg G L0 i j hthr lib z hB0.1 2) q

private theorem lyExtB9_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB9 G L0 i j hthr lib) := by
  apply lyPositiveStep_open (lyExtB8_open G L0 i j hthr lib)
  intro z hz
  rcases lyExtB8_unpack G L0 i j hthr lib z hz with ⟨hB0, hρ0, _, _, _, htrim1, _, _, _⟩
  exact lyW1E_reg G L0 i j hthr lib z hB0.1 hρ0 htrim1

private theorem lyExtB10_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB10 G L0 i j hthr lib) := by
  apply lyPositiveStep_open (lyExtB9_open G L0 i j hthr lib)
  intro z hz
  rcases lyExtB8_unpack G L0 i j hthr lib z hz.1 with ⟨hB0, _, hρ2, _, _, _, htrim2, _, _⟩
  exact lyW2E_reg G L0 i j hthr lib z hB0.1 hρ2 htrim2

private theorem lyExtB11_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB11 G L0 i j hthr lib) := by
  apply lyPositiveStep_open (lyExtB10_open G L0 i j hthr lib)
  intro z hz
  rcases lyExtB8_unpack G L0 i j hthr lib z hz.1.1 with
    ⟨hB0, hρ0, hρ2, hread0, _, htrim1, htrim2, _, _⟩
  exact lyLenE_reg G L0 i j hthr lib z hB0.1 hρ0 hρ2 hread0 htrim1 htrim2

private theorem lyExtB12_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB12 G L0 i j hthr lib) := by
  apply lyPositiveStep_open (lyExtB11_open G L0 i j hthr lib)
  intro z hz
  rcases lyExtB8_unpack G L0 i j hthr lib z hz.1.1.1 with
    ⟨hB0, hρ0, hρ2, hread0, _, htrim1, htrim2, _, _⟩
  exact lyOuterE_reg G L0 i j hthr lib z hB0.1 hρ0 hρ2 hread0 htrim1 htrim2

private theorem lyExtB_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtB G L0 i j hthr lib) := lyExtB12_open G L0 i j hthr lib

set_option maxHeartbeats 1000000 in
private theorem lyExtG0_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtG0 G L0 i j hthr lib) := by
  change IsOpen (lyExtB G L0 i j hthr lib ∩
    {z | (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 0)) ∈ ball (fun _ => 0) (1 / 2)})
  simpa only [TerminalExpression.eval] using
    (lyBallStep_open (lyExtB_open G L0 i j hthr lib)
      (fun _ : Fin 1 => (TerminalExpression.coordinate (lyB L0 i j (lyNA G) 0) :
        TerminalExpression (lyP0 G L0 i j hthr lib)))
      (by intro z hz q; simp [TerminalExpression.RegularAt]) (fun _ => 0) (1 / 2))

set_option maxHeartbeats 1000000 in
private theorem lyExtG1_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtG1 G L0 i j hthr lib) := by
  change IsOpen (lyExtG0 G L0 i j hthr lib ∩
    {z | (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 1)) ∈ ball (fun _ => 0) (1 / 2)})
  simpa only [TerminalExpression.eval] using
    (lyBallStep_open (lyExtG0_open G L0 i j hthr lib)
      (fun _ : Fin 1 => (TerminalExpression.coordinate (lyB L0 i j (lyNA G) 1) :
        TerminalExpression (lyP0 G L0 i j hthr lib)))
      (by intro z hz q; simp [TerminalExpression.RegularAt]) (fun _ => 0) (1 / 2))

private theorem lyExtG2_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtG2 G L0 i j hthr lib) := by
  apply lyBallStep_open (lyExtG1_open G L0 i j hthr lib)
  · intro z hz q
    let ρ : TerminalExpression (lyP0 G L0 i j hthr lib) :=
      .coordinate (lyB L0 i j (lyNA G) 0)
    have hρ : (fun _ : Fin 1 => ρ.eval z) ∈ ball (fun _ => 0) (1 / 2) := by
      simpa [ρ, TerminalExpression.eval] using hz.1.2
    exact lyReadTrimE_reg G L0 i j hthr lib 0 ρ z trivial hρ q

private theorem lyExtG3_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtG3 G L0 i j hthr lib) := by
  apply lyBallStep_open (lyExtG2_open G L0 i j hthr lib)
  · intro z hz q
    let ρ : TerminalExpression (lyP0 G L0 i j hthr lib) :=
      .coordinate (lyB L0 i j (lyNA G) 1)
    have hρ : (fun _ : Fin 1 => ρ.eval z) ∈ ball (fun _ => 0) (1 / 2) := by
      simpa [ρ, TerminalExpression.eval] using hz.1.2
    exact lyReadTrimE_reg G L0 i j hthr lib 2 ρ z trivial hρ q

private theorem lyExtG4_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExtG4 G L0 i j hthr lib) := by
  have h9 : IsOpen {z : Space (lyDA G L0 i j hthr lib) |
      0 < z (lyB L0 i j (lyNA G) 9)} :=
    isOpen_lt continuous_const (continuous_apply _)
  have h10 : IsOpen {z : Space (lyDA G L0 i j hthr lib) |
      0 < z (lyB L0 i j (lyNA G) 10)} :=
    isOpen_lt continuous_const (continuous_apply _)
  have hpos : IsOpen {z : Space (lyDA G L0 i j hthr lib) |
      0 < z (lyB L0 i j (lyNA G) 9) ∧ 0 < z (lyB L0 i j (lyNA G) 10)} := by
    exact h9.inter h10
  have heq : lyExtG4 G L0 i j hthr lib = lyExtG3 G L0 i j hthr lib ∩
      {z | 0 < z (lyB L0 i j (lyNA G) 9) ∧ 0 < z (lyB L0 i j (lyNA G) 10)} := rfl
  rw [heq]
  exact (lyExtG3_open G L0 i j hthr lib).inter hpos

private theorem lyExt_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyExt G L0 i j hthr lib) := lyExtG4_open G L0 i j hthr lib

private theorem lyExtB12_unpack (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExtB12 G L0 i j hthr lib) :
    z ∈ lyExtB0 G L0 i j hthr lib ∧
      (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval z) ∈ ball (fun _ => 0) (1 / 2) ∧
      (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval z) ∈ ball (fun _ => 0) (1 / 2) ∧
      (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyReadE G L0 i j hthr lib 2 m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 0 (lyRhoE G L0 i j hthr lib 0) m).eval z) ∈
        ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2) m).eval z) ∈
        ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyTrimArgsE G L0 i j hthr lib 0 1 (lyRhoE G L0 i j hthr lib 0) m).eval z) ∈
        ball G.opF.center G.opF.radius ∧
      (fun m => (lyTrimArgsE G L0 i j hthr lib 2 3 (lyRhoE G L0 i j hthr lib 2) m).eval z) ∈
        ball G.opB.center G.opB.radius ∧
      0 < (lyW1E G L0 i j hthr lib).eval z ∧ 0 < (lyW2E G L0 i j hthr lib).eval z ∧
      0 < (lyLenE G L0 i j hthr lib).eval z ∧ 0 < (lyOuterE G L0 i j hthr lib).eval z := by
  rcases hz with ⟨hB11, houter⟩
  rcases hB11 with ⟨hB10, hlen⟩
  rcases hB10 with ⟨hB9, hw2⟩
  rcases hB9 with ⟨hB8, hw1⟩
  rcases lyExtB8_unpack G L0 i j hthr lib z hB8 with
    ⟨hB0, hρ0, hρ2, hread0, hread2, htrim1, htrim2, hargF, hargB⟩
  exact ⟨hB0, hρ0, hρ2, hread0, hread2, htrim1, htrim2, hargF, hargB, hw1, hw2, hlen, houter⟩

private theorem lyExtG3_unpack (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExtG3 G L0 i j hthr lib) :
    z ∈ lyExtB G L0 i j hthr lib ∧
      (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 0)) ∈ ball (fun _ => 0) (1 / 2) ∧
      (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 1)) ∈ ball (fun _ => 0) (1 / 2) ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 0
        (.coordinate (lyB L0 i j (lyNA G) 0)) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 2
        (.coordinate (lyB L0 i j (lyNA G) 1)) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) := by
  rcases hz with ⟨hG2, htrim2⟩
  rcases hG2 with ⟨hG1, htrim1⟩
  rcases hG1 with ⟨hG0, hρ1⟩
  rcases hG0 with ⟨hB, hρ0⟩
  exact ⟨hB, hρ0, hρ1, htrim1, htrim2⟩

private theorem lyExtG4_unpack (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExtG4 G L0 i j hthr lib) :
    z ∈ lyExtB G L0 i j hthr lib ∧
      (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 0)) ∈ ball (fun _ => 0) (1 / 2) ∧
      (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 1)) ∈ ball (fun _ => 0) (1 / 2) ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 0
        (.coordinate (lyB L0 i j (lyNA G) 0)) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 2
        (.coordinate (lyB L0 i j (lyNA G) 1)) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) ∧
      0 < z (lyB L0 i j (lyNA G) 9) ∧ 0 < z (lyB L0 i j (lyNA G) 10) := by
  rcases hz with ⟨hG3, hq⟩
  rcases hq with ⟨h9, h10⟩
  rcases lyExtG3_unpack G L0 i j hthr lib z hG3 with
    ⟨hB, hρ0, hρ1, htrim1, htrim2⟩
  exact ⟨hB, hρ0, hρ1, htrim1, htrim2, h9, h10⟩

private abbrev lyMI (r k : ℕ) := lyExtBIdx r k ⊕ lyExtGraphIdx r k

private def lyM (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    lyMI rP kO → TerminalExpression (lyP0 G L0 i j hthr lib)
  | .inl q => lyExtBM G L0 i j hthr lib q
  | .inr q => lyExtGM G L0 i j hthr lib q

private def lyExtBScalarIdx (q : Fin 9) : lyExtBIdx rP kO :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr q)))))))

private def lyExtBArgFIdx (q : lyTrimBallIdx rP kO) : lyExtBIdx rP kO :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl q))))))

private def lyExtBArgBIdx (q : lyTrimBallIdx rP kO) : lyExtBIdx rP kO :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl q)))))))

private def lyExtGScalarIdx (q : Fin 2) : lyExtGraphIdx rP kO :=
  .inr (.inr (.inr (.inr q)))

private theorem lyM_scalar_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (q : Fin 9) :
    (lyM G L0 i j hthr lib (.inl (lyExtBScalarIdx q))).eval z =
      (lyBaseScalarE G L0 i j hthr lib q).eval z := by
  simp [lyM, lyExtBScalarIdx, lyExtBM]

private theorem lyExtBM_scalar_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (q : Fin 9) :
    (lyExtBM G L0 i j hthr lib (lyExtBScalarIdx q)).eval z =
      (lyBaseScalarE G L0 i j hthr lib q).eval z := by
  simp [lyExtBScalarIdx, lyExtBM]

private theorem lyExtBM_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExtB G L0 i j hthr lib)
    (q : lyExtBIdx rP kO) : (lyExtBM G L0 i j hthr lib q).RegularAt z := by
  obtain ⟨hB0, hρ0, hρ2, hread0, hread2, htrim1, htrim2, hargF, hargB,
      hw1, hw2, hlen, houter⟩ := lyExtB12_unpack G L0 i j hthr lib z hz
  rcases q with ι | ι | ι | ι | ι | ι | ι | ι | k
  · exact ballM_reg _ _ _ z (fun _ => lyRhoE_reg G L0 i j hthr lib z hB0.1 0) ι
  · exact ballM_reg _ _ _ z (fun _ => lyRhoE_reg G L0 i j hthr lib z hB0.1 2) ι
  · exact ballM_reg _ _ _ z (fun m => lyReadE_reg G L0 i j hthr lib 0 z m) ι
  · exact ballM_reg _ _ _ z (fun m => lyReadE_reg G L0 i j hthr lib 2 z m) ι
  · exact ballM_reg _ _ _ z (fun m => lyReadTrimE_reg G L0 i j hthr lib 0
      (lyRhoE G L0 i j hthr lib 0) z (lyRhoE_reg G L0 i j hthr lib z hB0.1 0) hρ0 m) ι
  · exact ballM_reg _ _ _ z (fun m => lyReadTrimE_reg G L0 i j hthr lib 2
      (lyRhoE G L0 i j hthr lib 2) z (lyRhoE_reg G L0 i j hthr lib z hB0.1 2) hρ2 m) ι
  · exact ballM_reg _ _ _ z (fun m => lyTrimArgsE_reg G L0 i j hthr lib 0 1
      (lyRhoE G L0 i j hthr lib 0) z hB0.2 (lyRhoE_reg G L0 i j hthr lib z hB0.1 0) m) ι
  · exact ballM_reg _ _ _ z (fun m => lyTrimArgsE_reg G L0 i j hthr lib 2 3
      (lyRhoE G L0 i j hthr lib 2) z hB0.2 (lyRhoE_reg G L0 i j hthr lib z hB0.1 2) m) ι
  · fin_cases k
    · change (lyBaseScalarE G L0 i j hthr lib 0).RegularAt z
      simp [lyBaseScalarE, TerminalExpression.RegularAt, lyBc]
    · change (lyBaseScalarE G L0 i j hthr lib 1).RegularAt z
      simp [lyBaseScalarE, TerminalExpression.RegularAt, lyEnd]
    · change (lyBaseScalarE G L0 i j hthr lib 2).RegularAt z
      simp [lyBaseScalarE, TerminalExpression.RegularAt, lyEnd]
    · change (lyBaseScalarE G L0 i j hthr lib 3).RegularAt z
      simp [lyBaseScalarE, TerminalExpression.RegularAt, lyEnd]
    · change (lyBaseScalarE G L0 i j hthr lib 4).RegularAt z
      simp [lyBaseScalarE, TerminalExpression.RegularAt, lyEnd]
    · change (lyW1E G L0 i j hthr lib).RegularAt z
      exact lyW1E_reg G L0 i j hthr lib z hB0.1 hρ0 htrim1
    · change (lyW2E G L0 i j hthr lib).RegularAt z
      exact lyW2E_reg G L0 i j hthr lib z hB0.1 hρ2 htrim2
    · change (lyLenE G L0 i j hthr lib).RegularAt z
      exact lyLenE_reg G L0 i j hthr lib z hB0.1 hρ0 hρ2 hread0 htrim1 htrim2
    · change (lyOuterE G L0 i j hthr lib).RegularAt z
      exact lyOuterE_reg G L0 i j hthr lib z hB0.1 hρ0 hρ2 hread0 htrim1 htrim2

private theorem lyExtGM_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExt G L0 i j hthr lib)
    (q : lyExtGraphIdx rP kO) : (lyExtGM G L0 i j hthr lib q).RegularAt z := by
  obtain ⟨_, hρ0, hρ1, htrim1, htrim2, _, _⟩ :=
    lyExtG4_unpack G L0 i j hthr lib z hz
  rcases q with ι | ι | ι | ι | k
  · exact ballM_reg _ _ _ z (fun _ => by simp [TerminalExpression.RegularAt]) ι
  · exact ballM_reg _ _ _ z (fun _ => by simp [TerminalExpression.RegularAt]) ι
  · exact ballM_reg _ _ _ z (fun m => lyReadTrimE_reg G L0 i j hthr lib 0
      (.coordinate (lyB L0 i j (lyNA G) 0)) z trivial (by simpa only [TerminalExpression.eval] using hρ0) m) ι
  · exact ballM_reg _ _ _ z (fun m => lyReadTrimE_reg G L0 i j hthr lib 2
      (.coordinate (lyB L0 i j (lyNA G) 1)) z trivial (by simpa only [TerminalExpression.eval] using hρ1) m) ι
  · fin_cases k <;> simp [lyExtGM, TerminalExpression.RegularAt, lyB]

private theorem lyM_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExt G L0 i j hthr lib)
    (q : lyMI rP kO) : (lyM G L0 i j hthr lib q).RegularAt z := by
  rcases q with q | q
  · obtain ⟨hB, _, _, _, _, _, _⟩ := lyExtG4_unpack G L0 i j hthr lib z hz
    exact lyExtBM_reg G L0 i j hthr lib z hB q
  · exact lyExtGM_reg G L0 i j hthr lib z hz q

private theorem lyM_pos (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExt G L0 i j hthr lib)
    (q : lyMI rP kO) : 0 < (lyM G L0 i j hthr lib q).eval z := by
  rcases q with q | q
  · obtain ⟨hB0, hρ0, hρ2, hread0, hread2, htrim1, htrim2,
      hargF, hargB, hw1, hw2, hlen, houter⟩ :=
        lyExtB12_unpack G L0 i j hthr lib z ((lyExtG4_unpack G L0 i j hthr lib z hz).1)
    rcases q with ι | ι | ι | ι | ι | ι | ι | ι | k
    · exact ((ballM_iff (fun _ : Fin 1 => lyRhoE G L0 i j hthr lib 0) (fun _ => 0)
        (by norm_num) z).mpr hρ0) ι
    · exact ((ballM_iff (fun _ : Fin 1 => lyRhoE G L0 i j hthr lib 2) (fun _ => 0)
        (by norm_num) z).mpr hρ2) ι
    · exact ((ballM_iff (lyReadE G L0 i j hthr lib 0) (readCenter G.ω₀)
        (half_pos G.K.ρ₁_pos) z).mpr hread0) ι
    · exact ((ballM_iff (lyReadE G L0 i j hthr lib 2) (readCenter G.ω₀)
        (half_pos G.K.ρ₁_pos) z).mpr hread2) ι
    · exact ((ballM_iff (lyReadTrimE G L0 i j hthr lib 0 (lyRhoE G L0 i j hthr lib 0))
        (readCenter G.ω₀) (half_pos G.K.ρ₁_pos) z).mpr htrim1) ι
    · exact ((ballM_iff (lyReadTrimE G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2))
        (readCenter G.ω₀) (half_pos G.K.ρ₁_pos) z).mpr htrim2) ι
    · exact ((ballM_iff (lyTrimArgsE G L0 i j hthr lib 0 1 (lyRhoE G L0 i j hthr lib 0))
        G.opF.center G.opF.radius_positive z).mpr hargF) ι
    · exact ((ballM_iff (lyTrimArgsE G L0 i j hthr lib 2 3 (lyRhoE G L0 i j hthr lib 2))
        G.opB.center G.opB.radius_positive z).mpr hargB) ι
    · fin_cases k
      · change 0 < (lyBaseScalarE G L0 i j hthr lib 0).eval z
        exact hB0.1
      · change 0 < (lyBaseScalarE G L0 i j hthr lib 1).eval z
        simpa [lyBaseScalarE, TerminalExpression.eval] using hB0.2 0
      · change 0 < (lyBaseScalarE G L0 i j hthr lib 2).eval z
        simpa [lyBaseScalarE, TerminalExpression.eval] using hB0.2 1
      · change 0 < (lyBaseScalarE G L0 i j hthr lib 3).eval z
        simpa [lyBaseScalarE, TerminalExpression.eval] using hB0.2 2
      · change 0 < (lyBaseScalarE G L0 i j hthr lib 4).eval z
        simpa [lyBaseScalarE, TerminalExpression.eval] using hB0.2 3
      · change 0 < (lyBaseScalarE G L0 i j hthr lib 5).eval z
        simpa [lyBaseScalarE, TerminalExpression.eval] using hw1
      · change 0 < (lyBaseScalarE G L0 i j hthr lib 6).eval z
        simpa [lyBaseScalarE, TerminalExpression.eval] using hw2
      · change 0 < (lyBaseScalarE G L0 i j hthr lib 7).eval z
        simpa [lyBaseScalarE, TerminalExpression.eval] using hlen
      · change 0 < (lyBaseScalarE G L0 i j hthr lib 8).eval z
        simpa [lyBaseScalarE, TerminalExpression.eval] using houter
  · obtain ⟨_, hρ0, hρ1, htrim1, htrim2, h9, h10⟩ :=
      lyExtG4_unpack G L0 i j hthr lib z hz
    rcases q with ι | ι | ι | ι | k
    · exact ((ballM_iff (fun _ : Fin 1 => (TerminalExpression.coordinate
        (lyB L0 i j (lyNA G) 0) : TerminalExpression (lyP0 G L0 i j hthr lib)))
        (fun _ => 0) (by norm_num) z).mpr hρ0) ι
    · exact ((ballM_iff (fun _ : Fin 1 => (TerminalExpression.coordinate
        (lyB L0 i j (lyNA G) 1) : TerminalExpression (lyP0 G L0 i j hthr lib)))
        (fun _ => 0) (by norm_num) z).mpr hρ1) ι
    · exact ((ballM_iff (lyReadTrimE G L0 i j hthr lib 0
        (.coordinate (lyB L0 i j (lyNA G) 0))) (readCenter G.ω₀)
        (half_pos G.K.ρ₁_pos) z).mpr htrim1) ι
    · exact ((ballM_iff (lyReadTrimE G L0 i j hthr lib 2
        (.coordinate (lyB L0 i j (lyNA G) 1))) (readCenter G.ω₀)
        (half_pos G.K.ρ₁_pos) z).mpr htrim2) ι
    · fin_cases k
      · simpa [lyM, lyExtGM, TerminalExpression.eval] using h9
      · simpa [lyM, lyExtGM, TerminalExpression.eval] using h10

private theorem lyExtB_complete (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (zs : ℕ → Space (lyDA G L0 i j hthr lib)) (b : Space (lyDA G L0 i j hthr lib))
    (hmem : ∀ n, zs n ∈ lyExtB G L0 i j hthr lib)
    (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ q : lyExtBIdx rP kO, ∃ c : ℝ, 0 < c ∧
      ∀ n, c ≤ (lyExtBM G L0 i j hthr lib q).eval (zs n)) :
    b ∈ lyExtB G L0 i j hthr lib := by
  have hκm := hm (lyExtBScalarIdx 0)
  obtain ⟨cκ, hcκ, hcκn⟩ := hκm
  have hκs : 0 < (lyBaseScalarE G L0 i j hthr lib 0).eval b := by
    apply pos_of_limit
      ((continuous_const.mul (continuous_apply (lyBc G L0 i j lyNB (lyNA G)))).continuousAt)
      hlim
    refine ⟨cκ, hcκ, fun n => ?_⟩
    have hn := hcκn n
    rw [lyExtBM_scalar_eval] at hn
    simpa [lyBaseScalarE, TerminalExpression.eval] using hn
  have hκ : 0 < sgnB G.κ * b (lyBc G L0 i j lyNB (lyNA G)) := by
    simpa [lyBaseScalarE, TerminalExpression.eval] using hκs
  have hEnds : ∀ t : Fin 4, 0 < b (lyEnd L0 i j lyNB (lyNA G) t) := by
    intro t
    fin_cases t
    · obtain ⟨c, hc, hcn⟩ := hm (lyExtBScalarIdx 1)
      apply pos_of_limit (continuous_apply (lyEnd L0 i j lyNB (lyNA G) 0)).continuousAt hlim
      refine ⟨c, hc, fun n => ?_⟩
      have hn := hcn n
      rw [lyExtBM_scalar_eval] at hn
      simpa [lyBaseScalarE, TerminalExpression.eval] using hn
    · obtain ⟨c, hc, hcn⟩ := hm (lyExtBScalarIdx 2)
      apply pos_of_limit (continuous_apply (lyEnd L0 i j lyNB (lyNA G) 1)).continuousAt hlim
      refine ⟨c, hc, fun n => ?_⟩
      have hn := hcn n
      rw [lyExtBM_scalar_eval] at hn
      simpa [lyBaseScalarE, TerminalExpression.eval] using hn
    · obtain ⟨c, hc, hcn⟩ := hm (lyExtBScalarIdx 3)
      apply pos_of_limit (continuous_apply (lyEnd L0 i j lyNB (lyNA G) 2)).continuousAt hlim
      refine ⟨c, hc, fun n => ?_⟩
      have hn := hcn n
      rw [lyExtBM_scalar_eval] at hn
      simpa [lyBaseScalarE, TerminalExpression.eval] using hn
    · obtain ⟨c, hc, hcn⟩ := hm (lyExtBScalarIdx 4)
      apply pos_of_limit (continuous_apply (lyEnd L0 i j lyNB (lyNA G) 3)).continuousAt hlim
      refine ⟨c, hc, fun n => ?_⟩
      have hn := hcn n
      rw [lyExtBM_scalar_eval] at hn
      simpa [lyBaseScalarE, TerminalExpression.eval] using hn
  have hB0 : b ∈ lyExtB0 G L0 i j hthr lib := by
    change 0 < (lyBaseScalarE G L0 i j hthr lib 0).eval b ∧ _
    exact ⟨hκs, hEnds⟩
  have hρ0m : ∀ ι, 0 < (ballM (fun _ : Fin 1 => lyRhoE G L0 i j hthr lib 0)
      (fun _ => 0) (1 / 2) ι).eval b := by
    intro ι
    exact pos_of_limit (ballM_contAt _ _ _ b (fun _ => lyRhoE_reg G L0 i j hthr lib b hκ 0) ι)
      hlim (hm (.inl ι))
  have hρ0 : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval b) ∈
      ball (fun _ => 0) (1 / 2) :=
    (ballM_iff _ _ (by norm_num) b).mp hρ0m
  have hB1 : b ∈ lyExtB1 G L0 i j hthr lib := ⟨hB0, hρ0⟩
  have hρ2m : ∀ ι, 0 < (ballM (fun _ : Fin 1 => lyRhoE G L0 i j hthr lib 2)
      (fun _ => 0) (1 / 2) ι).eval b := by
    intro ι
    exact pos_of_limit (ballM_contAt _ _ _ b (fun _ => lyRhoE_reg G L0 i j hthr lib b hκ 2) ι)
      hlim (hm (.inr (.inl ι)))
  have hρ2 : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval b) ∈
      ball (fun _ => 0) (1 / 2) :=
    (ballM_iff _ _ (by norm_num) b).mp hρ2m
  have hB2 : b ∈ lyExtB2 G L0 i j hthr lib := ⟨hB1, hρ2⟩
  have hread0m : ∀ ι, 0 < (ballM (lyReadE G L0 i j hthr lib 0)
      (readCenter G.ω₀) (G.K.ρ₁ / 2) ι).eval b := by
    intro ι
    exact pos_of_limit (ballM_contAt _ _ _ b (lyReadE_reg G L0 i j hthr lib 0 b) ι)
      hlim (hm (.inr (.inr (.inl ι))) )
  have hread0 : (fun m => (lyReadE G L0 i j hthr lib 0 m).eval b) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2) :=
    (ballM_iff _ _ (half_pos G.K.ρ₁_pos) b).mp hread0m
  have hB3 : b ∈ lyExtB3 G L0 i j hthr lib := ⟨hB2, hread0⟩
  have hread2m : ∀ ι, 0 < (ballM (lyReadE G L0 i j hthr lib 2)
      (readCenter G.ω₀) (G.K.ρ₁ / 2) ι).eval b := by
    intro ι
    exact pos_of_limit (ballM_contAt _ _ _ b (lyReadE_reg G L0 i j hthr lib 2 b) ι)
      hlim (hm (.inr (.inr (.inr (.inl ι)))) )
  have hread2 : (fun m => (lyReadE G L0 i j hthr lib 2 m).eval b) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2) :=
    (ballM_iff _ _ (half_pos G.K.ρ₁_pos) b).mp hread2m
  have hB4 : b ∈ lyExtB4 G L0 i j hthr lib := ⟨hB3, hread2⟩
  have hρ0r := lyRhoE_reg G L0 i j hthr lib b hκ 0
  have htrim0m : ∀ ι, 0 < (ballM (lyReadTrimE G L0 i j hthr lib 0
      (lyRhoE G L0 i j hthr lib 0)) (readCenter G.ω₀) (G.K.ρ₁ / 2) ι).eval b := by
    intro ι
    exact pos_of_limit (ballM_contAt _ _ _ b
      (fun m => lyReadTrimE_reg G L0 i j hthr lib 0 (lyRhoE G L0 i j hthr lib 0)
        b hρ0r hρ0 m) ι) hlim (hm (.inr (.inr (.inr (.inr (.inl ι))))) )
  have htrim0 : (fun m => (lyReadTrimE G L0 i j hthr lib 0
      (lyRhoE G L0 i j hthr lib 0) m).eval b) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) :=
    (ballM_iff _ _ (half_pos G.K.ρ₁_pos) b).mp htrim0m
  have hB5 : b ∈ lyExtB5 G L0 i j hthr lib := ⟨hB4, htrim0⟩
  have hρ2r := lyRhoE_reg G L0 i j hthr lib b hκ 2
  have htrim2m : ∀ ι, 0 < (ballM (lyReadTrimE G L0 i j hthr lib 2
      (lyRhoE G L0 i j hthr lib 2)) (readCenter G.ω₀) (G.K.ρ₁ / 2) ι).eval b := by
    intro ι
    exact pos_of_limit (ballM_contAt _ _ _ b
      (fun m => lyReadTrimE_reg G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2)
        b hρ2r hρ2 m) ι) hlim (hm (.inr (.inr (.inr (.inr (.inr (.inl ι)))))) )
  have htrim2 : (fun m => (lyReadTrimE G L0 i j hthr lib 2
      (lyRhoE G L0 i j hthr lib 2) m).eval b) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2) :=
    (ballM_iff _ _ (half_pos G.K.ρ₁_pos) b).mp htrim2m
  have hB6 : b ∈ lyExtB6 G L0 i j hthr lib := ⟨hB5, htrim2⟩
  have hargFreg : ∀ m, (lyTrimArgsE G L0 i j hthr lib 0 1
      (lyRhoE G L0 i j hthr lib 0) m).RegularAt b := by
    intro m
    exact lyTrimArgsE_reg G L0 i j hthr lib 0 1 (lyRhoE G L0 i j hthr lib 0)
      b hEnds hρ0r m
  have hargFm : ∀ ι, 0 < (ballM (lyTrimArgsE G L0 i j hthr lib 0 1
      (lyRhoE G L0 i j hthr lib 0)) G.opF.center G.opF.radius ι).eval b := by
    intro ι
    exact pos_of_limit (ballM_contAt _ _ _ b hargFreg ι) hlim
      (hm (lyExtBArgFIdx ι))
  have hargF : (fun m => (lyTrimArgsE G L0 i j hthr lib 0 1
      (lyRhoE G L0 i j hthr lib 0) m).eval b) ∈ ball G.opF.center G.opF.radius :=
    (ballM_iff _ _ G.opF.radius_positive b).mp hargFm
  have hB7 : b ∈ lyExtB7 G L0 i j hthr lib := ⟨hB6, hargF⟩
  have hargBreg : ∀ m, (lyTrimArgsE G L0 i j hthr lib 2 3
      (lyRhoE G L0 i j hthr lib 2) m).RegularAt b := by
    intro m
    exact lyTrimArgsE_reg G L0 i j hthr lib 2 3 (lyRhoE G L0 i j hthr lib 2)
      b hEnds hρ2r m
  have hargBm : ∀ ι, 0 < (ballM (lyTrimArgsE G L0 i j hthr lib 2 3
      (lyRhoE G L0 i j hthr lib 2)) G.opB.center G.opB.radius ι).eval b := by
    intro ι
    exact pos_of_limit (ballM_contAt _ _ _ b hargBreg ι) hlim
      (hm (lyExtBArgBIdx ι))
  have hargB : (fun m => (lyTrimArgsE G L0 i j hthr lib 2 3
      (lyRhoE G L0 i j hthr lib 2) m).eval b) ∈ ball G.opB.center G.opB.radius :=
    (ballM_iff _ _ G.opB.radius_positive b).mp hargBm
  have hB8 : b ∈ lyExtB8 G L0 i j hthr lib := ⟨hB7, hargB⟩
  have hW1r := lyW1E_reg G L0 i j hthr lib b hκ hρ0 htrim0
  have hW1 : 0 < (lyW1E G L0 i j hthr lib).eval b := by
    obtain ⟨c, hc, hcn⟩ := hm (lyExtBScalarIdx 5)
    apply pos_of_limit (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ hW1r).continuousAt hlim
    refine ⟨c, hc, fun n => ?_⟩
    have hn := hcn n
    rw [lyExtBM_scalar_eval] at hn
    simpa [lyBaseScalarE, TerminalExpression.eval] using hn
  have hB9 : b ∈ lyExtB9 G L0 i j hthr lib := ⟨hB8, hW1⟩
  have hW2r := lyW2E_reg G L0 i j hthr lib b hκ hρ2 htrim2
  have hW2 : 0 < (lyW2E G L0 i j hthr lib).eval b := by
    obtain ⟨c, hc, hcn⟩ := hm (lyExtBScalarIdx 6)
    apply pos_of_limit (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ hW2r).continuousAt hlim
    refine ⟨c, hc, fun n => ?_⟩
    have hn := hcn n
    rw [lyExtBM_scalar_eval] at hn
    simpa [lyBaseScalarE, TerminalExpression.eval] using hn
  have hB10 : b ∈ lyExtB10 G L0 i j hthr lib := ⟨hB9, hW2⟩
  have hlenr := lyLenE_reg G L0 i j hthr lib b hκ hρ0 hρ2 hread0 htrim0 htrim2
  have hlen : 0 < (lyLenE G L0 i j hthr lib).eval b := by
    obtain ⟨c, hc, hcn⟩ := hm (lyExtBScalarIdx 7)
    apply pos_of_limit (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ hlenr).continuousAt hlim
    refine ⟨c, hc, fun n => ?_⟩
    have hn := hcn n
    rw [lyExtBM_scalar_eval] at hn
    simpa [lyBaseScalarE, TerminalExpression.eval] using hn
  have hB11 : b ∈ lyExtB11 G L0 i j hthr lib := ⟨hB10, hlen⟩
  have houterr := lyOuterE_reg G L0 i j hthr lib b hκ hρ0 hρ2 hread0 htrim0 htrim2
  have houter : 0 < (lyOuterE G L0 i j hthr lib).eval b := by
    obtain ⟨c, hc, hcn⟩ := hm (lyExtBScalarIdx 8)
    apply pos_of_limit (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ houterr).continuousAt hlim
    refine ⟨c, hc, fun n => ?_⟩
    have hn := hcn n
    rw [lyExtBM_scalar_eval] at hn
    simpa [lyBaseScalarE, TerminalExpression.eval] using hn
  exact ⟨hB11, houter⟩

private theorem lyExt_complete (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (zs : ℕ → Space (lyDA G L0 i j hthr lib)) (b : Space (lyDA G L0 i j hthr lib))
    (hmem : ∀ n, zs n ∈ lyExt G L0 i j hthr lib)
    (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ q : lyMI rP kO, ∃ c : ℝ, 0 < c ∧
      ∀ n, c ≤ (lyM G L0 i j hthr lib q).eval (zs n)) : b ∈ lyExt G L0 i j hthr lib := by
  have hmemB : ∀ n, zs n ∈ lyExtB G L0 i j hthr lib := by
    intro n
    exact (lyExtG4_unpack G L0 i j hthr lib (zs n) (hmem n)).1
  have hB := lyExtB_complete G L0 i j hthr lib zs b hmemB hlim
    (fun q => hm (.inl q))
  have hρ0m : ∀ ι, 0 < (ballM (fun _ : Fin 1 =>
      (.coordinate (lyB L0 i j (lyNA G) 0) : TerminalExpression (lyP0 G L0 i j hthr lib)))
      (fun _ => 0) (1 / 2) ι).eval b := by
    intro ι
    exact pos_of_limit (ballM_contAt _ _ _ b
      (fun _ => by simp [TerminalExpression.RegularAt]) ι) hlim
      (hm (.inr (.inl ι)))
  have hρ0 : (fun _ : Fin 1 => b (lyB L0 i j (lyNA G) 0)) ∈ ball (fun _ => 0) (1 / 2) :=
    (ballM_iff _ _ (by norm_num) b).mp hρ0m
  have hG0 : b ∈ lyExtG0 G L0 i j hthr lib := ⟨hB, hρ0⟩
  have hρ1m : ∀ ι, 0 < (ballM (fun _ : Fin 1 =>
      (.coordinate (lyB L0 i j (lyNA G) 1) : TerminalExpression (lyP0 G L0 i j hthr lib)))
      (fun _ => 0) (1 / 2) ι).eval b := by
    intro ι
    exact pos_of_limit (ballM_contAt _ _ _ b
      (fun _ => by simp [TerminalExpression.RegularAt]) ι) hlim
      (hm (.inr (.inr (.inl ι))))
  have hρ1 : (fun _ : Fin 1 => b (lyB L0 i j (lyNA G) 1)) ∈ ball (fun _ => 0) (1 / 2) :=
    (ballM_iff _ _ (by norm_num) b).mp hρ1m
  have hG1 : b ∈ lyExtG1 G L0 i j hthr lib := ⟨hG0, hρ1⟩
  let ρ0 : TerminalExpression (lyP0 G L0 i j hthr lib) :=
    .coordinate (lyB L0 i j (lyNA G) 0)
  have hρ0' : (fun _ : Fin 1 => ρ0.eval b) ∈ ball (fun _ => 0) (1 / 2) := by
    simpa [ρ0, TerminalExpression.eval] using hρ0
  have htrim0reg : ∀ m, (lyReadTrimE G L0 i j hthr lib 0 ρ0 m).RegularAt b := by
    intro m
    exact lyReadTrimE_reg G L0 i j hthr lib 0 ρ0 b trivial hρ0' m
  have htrim0m : ∀ ι, 0 < (ballM (lyReadTrimE G L0 i j hthr lib 0 ρ0)
      (readCenter G.ω₀) (G.K.ρ₁ / 2) ι).eval b := by
    intro ι
    exact pos_of_limit (ballM_contAt _ _ _ b htrim0reg ι) hlim
      (hm (.inr (.inr (.inr (.inl ι)))))
  have htrim0 : (fun m => (lyReadTrimE G L0 i j hthr lib 0 ρ0 m).eval b) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2) :=
    (ballM_iff _ _ (half_pos G.K.ρ₁_pos) b).mp htrim0m
  have hG2 : b ∈ lyExtG2 G L0 i j hthr lib := ⟨hG1, htrim0⟩
  let ρ1 : TerminalExpression (lyP0 G L0 i j hthr lib) :=
    .coordinate (lyB L0 i j (lyNA G) 1)
  have hρ1' : (fun _ : Fin 1 => ρ1.eval b) ∈ ball (fun _ => 0) (1 / 2) := by
    simpa [ρ1, TerminalExpression.eval] using hρ1
  have htrim1reg : ∀ m, (lyReadTrimE G L0 i j hthr lib 2 ρ1 m).RegularAt b := by
    intro m
    exact lyReadTrimE_reg G L0 i j hthr lib 2 ρ1 b trivial hρ1' m
  have htrim1m : ∀ ι, 0 < (ballM (lyReadTrimE G L0 i j hthr lib 2 ρ1)
      (readCenter G.ω₀) (G.K.ρ₁ / 2) ι).eval b := by
    intro ι
    exact pos_of_limit (ballM_contAt _ _ _ b htrim1reg ι) hlim
      (hm (.inr (.inr (.inr (.inr (.inl ι))))) )
  have htrim1 : (fun m => (lyReadTrimE G L0 i j hthr lib 2 ρ1 m).eval b) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2) :=
    (ballM_iff _ _ (half_pos G.K.ρ₁_pos) b).mp htrim1m
  have hG3 : b ∈ lyExtG3 G L0 i j hthr lib := ⟨hG2, htrim1⟩
  have h9 : 0 < b (lyB L0 i j (lyNA G) 9) := by
    obtain ⟨c, hc, hcn⟩ := hm (.inr (lyExtGScalarIdx 0))
    apply pos_of_limit (continuous_apply (lyB L0 i j (lyNA G) 9)).continuousAt hlim
    refine ⟨c, hc, fun n => ?_⟩
    have hn := hcn n
    simpa [lyM, lyExtGScalarIdx, lyExtGM, TerminalExpression.eval] using hn
  have h10 : 0 < b (lyB L0 i j (lyNA G) 10) := by
    obtain ⟨c, hc, hcn⟩ := hm (.inr (lyExtGScalarIdx 1))
    apply pos_of_limit (continuous_apply (lyB L0 i j (lyNA G) 10)).continuousAt hlim
    refine ⟨c, hc, fun n => ?_⟩
    have hn := hcn n
    simpa [lyM, lyExtGScalarIdx, lyExtGM, TerminalExpression.eval] using hn
  exact ⟨hG3, h9, h10⟩

private def lyAdm (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Set (Space (lyDA G L0 i j hthr lib)) :=
  {z | ∀ ι : LRoomIdx G.spec, 0 <
    (lroomM (Qc := lyP0 G L0 i j hthr lib) (lyArgIdx G L0 i j (lyNA G)) G.R ι).eval z}

private theorem lyAdm_iff (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) :
    z ∈ lyAdm G L0 i j hthr lib ↔ (fun q => z (lyArgIdx G L0 i j (lyNA G) q)) ∈ G.R.domain := by
  exact lroomM_iff (Qc := lyP0 G L0 i j hthr lib) (lyArgIdx G L0 i j (lyNA G)) G.R z

private theorem lyAdm_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    IsOpen (lyAdm G L0 i j hthr lib) := by
  have hcont : Continuous (fun z : Space (lyDA G L0 i j hthr lib) =>
      fun q => z (lyArgIdx G L0 i j (lyNA G) q)) := by
    apply continuous_pi
    intro q
    exact continuous_apply (lyArgIdx G L0 i j (lyNA G) q)
  have heq : lyAdm G L0 i j hthr lib =
      (fun z => fun q => z (lyArgIdx G L0 i j (lyNA G) q)) ⁻¹' G.R.domain := by
    ext z
    simpa only [Set.mem_preimage] using (lyAdm_iff G L0 i j hthr lib z)
  rw [heq]
  exact G.R.domain_open.preimage hcont

private theorem lyAM_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (ι : LRoomIdx G.spec) :
    (lroomM (Qc := lyP0 G L0 i j hthr lib) (lyArgIdx G L0 i j (lyNA G)) G.R ι).RegularAt z :=
  lroomM_regular (lyArgIdx G L0 i j (lyNA G)) G.R z ι

private theorem lyAM_pos (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyAdm G L0 i j hthr lib)
    (ι : LRoomIdx G.spec) :
    0 < (lroomM (Qc := lyP0 G L0 i j hthr lib) (lyArgIdx G L0 i j (lyNA G)) G.R ι).eval z :=
  hz ι

private theorem lyAdm_complete (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (zs : ℕ → Space (lyDA G L0 i j hthr lib)) (b : Space (lyDA G L0 i j hthr lib))
    (hmem : ∀ n, zs n ∈ lyAdm G L0 i j hthr lib) (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι : LRoomIdx G.spec, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤
      (lroomM (Qc := lyP0 G L0 i j hthr lib) (lyArgIdx G L0 i j (lyNA G)) G.R ι).eval (zs n)) :
    b ∈ lyAdm G L0 i j hthr lib := by
  change ∀ ι : LRoomIdx G.spec, 0 <
    (lroomM (Qc := lyP0 G L0 i j hthr lib) (lyArgIdx G L0 i j (lyNA G)) G.R ι).eval b
  intro ι
  obtain ⟨c, hc, hcn⟩ := hm ι
  exact pos_of_limit ((lroomM_cont (Qc := lyP0 G L0 i j hthr lib)
    (lyArgIdx G L0 i j (lyNA G)) G.R ι).continuousAt) hlim ⟨c, hc, hcn⟩

private theorem lyInnerWE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hB : 0 < sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G)))
    (hρ0 : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hρ2 : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval z) ∈ ball (fun _ => 0) (1 / 2))
    (htrim0 : (fun m => (lyReadTrimE G L0 i j hthr lib 0
      (lyRhoE G L0 i j hthr lib 0) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2))
    (htrim2 : (fun m => (lyReadTrimE G L0 i j hthr lib 2
      (lyRhoE G L0 i j hthr lib 2) m).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
    (lyInnerWE G L0 i j hthr lib).RegularAt z := by
  cases hs : G.σ
  · simpa [lyInnerWE, hs] using lyW2E_reg G L0 i j hthr lib z hB hρ2 htrim2
  · simpa [lyInnerWE, hs] using lyW1E_reg G L0 i j hthr lib z hB hρ0 htrim0

private theorem lyRatio1E_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExtB G L0 i j hthr lib) :
    (lyRatio1E G L0 i j hthr lib).RegularAt z := by
  obtain ⟨hB0, hρ0, hρ2, hread0, _, htrim0, htrim2, _, _, hw1, hw2, hlen, houter⟩ :=
    lyExtB12_unpack G L0 i j hthr lib z hz
  have hW1 := lyW1E_reg G L0 i j hthr lib z hB0.1 hρ0 htrim0
  have houterr := lyOuterE_reg G L0 i j hthr lib z hB0.1 hρ0 hρ2 hread0 htrim0 htrim2
  simp only [lyRatio1E]
  exact ⟨houterr, ⟨hW1, (ne_of_gt hw1)⟩⟩

private theorem lyRatio2E_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExtB G L0 i j hthr lib) :
    (lyRatio2E G L0 i j hthr lib).RegularAt z := by
  obtain ⟨hB0, hρ0, hρ2, hread0, _, htrim0, htrim2, _, _, hw1, hw2, hlen, houter⟩ :=
    lyExtB12_unpack G L0 i j hthr lib z hz
  have hW2 := lyW2E_reg G L0 i j hthr lib z hB0.1 hρ2 htrim2
  have houterr := lyOuterE_reg G L0 i j hthr lib z hB0.1 hρ0 hρ2 hread0 htrim0 htrim2
  simp only [lyRatio2E]
  exact ⟨houterr, ⟨hW2, (ne_of_gt hw2)⟩⟩

private theorem lyDeltaRatioE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExtB G L0 i j hthr lib) :
    (lyDeltaRatioE G L0 i j hthr lib).RegularAt z := by
  obtain ⟨hB0, hρ0, hρ2, hread0, _, htrim0, htrim2, _, _, hw1, hw2, hlen, houter⟩ :=
    lyExtB12_unpack G L0 i j hthr lib z hz
  have hγ := lyGammaE_reg G L0 i j hthr lib z hread0
  have hinner := lyInnerWE_reg G L0 i j hthr lib z hB0.1 hρ0 hρ2 htrim0 htrim2
  have hinnerpos : 0 < (lyInnerWE G L0 i j hthr lib).eval z := by
    cases hs : G.σ
    · simpa [lyInnerWE, hs] using hw2
    · simpa [lyInnerWE, hs] using hw1
  simp only [lyDeltaRatioE]
  exact ⟨hγ, ⟨hinner, (ne_of_gt hinnerpos)⟩⟩

private theorem lyLenRatioE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExtB G L0 i j hthr lib) :
    (lyLenRatioE G L0 i j hthr lib).RegularAt z := by
  obtain ⟨hB0, hρ0, hρ2, hread0, _, htrim0, htrim2, _, _, hw1, hw2, hlen, houter⟩ :=
    lyExtB12_unpack G L0 i j hthr lib z hz
  have hlenr := lyLenE_reg G L0 i j hthr lib z hB0.1 hρ0 hρ2 hread0 htrim0 htrim2
  have hinner := lyInnerWE_reg G L0 i j hthr lib z hB0.1 hρ0 hρ2 htrim0 htrim2
  have hinnerpos : 0 < (lyInnerWE G L0 i j hthr lib).eval z := by
    cases hs : G.σ
    · simpa [lyInnerWE, hs] using hw2
    · simpa [lyInnerWE, hs] using hw1
  simp only [lyLenRatioE]
  exact ⟨hlenr, ⟨hinner, (ne_of_gt hinnerpos)⟩⟩

private def lyOutIdx (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Fin (lyDA G L0 i j hthr lib) :=
  tgS2 L0 i j (lpDim L0 rP kO) lyNB (lyNA G) (Fin.natAdd (lyNA G) 0)

private def lyT0 (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    TerminalExpression (lyP0 G L0 i j hthr lib) :=
  .add (.coordinate (lyOutIdx G L0 i j hthr lib))
    (.mul (.constant (-1)) (.primitive 0 []))

private theorem lyT0_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (_hext : z ∈ lyExt G L0 i j hthr lib)
    (hadm : z ∈ lyAdm G L0 i j hthr lib) : (lyT0 G L0 i j hthr lib).RegularAt z := by
  refine ⟨trivial, ⟨trivial, ?_⟩⟩
  exact (lyAdm_iff G L0 i j hthr lib z).mp hadm

private theorem lyT0_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j))
    (lg : Space 4) (v : Space lyNB) (w : Space (lyNA G + 1)) :
    (lyT0 G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      w (Fin.natAdd (lyNA G) 0) - G.R.kernel.transfer (fun q => w (Fin.castAdd 1 q)) := by
  simp only [lyT0, TerminalExpression.eval, lyOutIdx, tgPt_s2, independentJet]
  show _ + -1 * G.R.kernel.transfer (fun q => tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G)
    xp e bi bj lg v w (lyArgIdx G L0 i j (lyNA G) q)) = _
  simp only [lyArgIdx, tgPt_s2]
  rw [neg_one_mul, ← sub_eq_add_neg]

private theorem lyKernel_adm (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j))
    (lg : Space 4) (v : Space lyNB) (w : Space (lyNA G + 1))
    (hadm : tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w ∈ lyAdm G L0 i j hthr lib) :
    (fun q => w (Fin.castAdd 1 q)) ∈ G.R.domain := by
  have h := (lyAdm_iff G L0 i j hthr lib
    (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)).mp hadm
  simpa [lyArgIdx, tgPt_s2] using h

private theorem lyψB_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExtB G L0 i j hthr lib)
    (q : Fin lyNB) : (lyψB G L0 i j hthr lib q).RegularAt z := by
  obtain ⟨hB0, hρ0, hρ2, hread0, _, htrim0, htrim2, hargF, hargB, hw1, hw2,
      hlen, houter⟩ := lyExtB12_unpack G L0 i j hthr lib z hz
  have hB := hB0.1
  have hρ0r := lyRhoE_reg G L0 i j hthr lib z hB 0
  have hρ2r := lyRhoE_reg G L0 i j hthr lib z hB 2
  have hA1 := lyA1E_reg G L0 i j hthr lib z hB hρ0 hread0 htrim0
  have hA2 := lyA2E_reg G L0 i j hthr lib z hB hρ2 hread0 htrim2
  have hW1 := lyW1E_reg G L0 i j hthr lib z hB hρ0 htrim0
  have hW2 := lyW2E_reg G L0 i j hthr lib z hB hρ2 htrim2
  have hγ := lyGammaE_reg G L0 i j hthr lib z hread0
  have hlenr := lyLenE_reg G L0 i j hthr lib z hB hρ0 hρ2 hread0 htrim0 htrim2
  have houterr := lyOuterE_reg G L0 i j hthr lib z hB hρ0 hρ2 hread0 htrim0 htrim2
  have hratio1 := lyRatio1E_reg G L0 i j hthr lib z hz
  have hratio2 := lyRatio2E_reg G L0 i j hthr lib z hz
  have hδratio := lyDeltaRatioE_reg G L0 i j hthr lib z hz
  have hμratio := lyLenRatioE_reg G L0 i j hthr lib z hz
  have htrimOpF := lyTrimOpFE_reg G L0 i j hthr lib z hB0.2 hρ0r hargF
  have htrimOpB := lyTrimOpBE_reg G L0 i j hthr lib z hB0.2 hρ2r hargB
  fin_cases q
  · change (lyRhoE G L0 i j hthr lib 0).RegularAt z
    exact hρ0r
  · change (lyRhoE G L0 i j hthr lib 2).RegularAt z
    exact hρ2r
  · change (lyA1E G L0 i j hthr lib).RegularAt z
    exact hA1
  · change (lyA2E G L0 i j hthr lib).RegularAt z
    exact hA2
  · change (lyW1E G L0 i j hthr lib).RegularAt z
    exact hW1
  · change (lyW2E G L0 i j hthr lib).RegularAt z
    exact hW2
  · change (lyGammaE G L0 i j hthr lib).RegularAt z
    exact hγ
  · change (lyLenE G L0 i j hthr lib).RegularAt z
    exact hlenr
  · change (lyOuterE G L0 i j hthr lib).RegularAt z
    exact houterr
  · change (lyRatio1E G L0 i j hthr lib).RegularAt z
    exact hratio1
  · change (lyRatio2E G L0 i j hthr lib).RegularAt z
    exact hratio2
  · change (lyDeltaRatioE G L0 i j hthr lib).RegularAt z
    exact hδratio
  · change (lyLenRatioE G L0 i j hthr lib).RegularAt z
    exact hμratio
  · change (lyTrimOpFE G L0 i j hthr lib).RegularAt z
    exact htrimOpF
  · change (lyTrimOpBE G L0 i j hthr lib).RegularAt z
    exact htrimOpB

private theorem lyOrdArgRaw_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hρ0 : (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 0)) ∈ ball (fun _ => 0) (1 / 2))
    (hρ1 : (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 1)) ∈ ball (fun _ => 0) (1 / 2))
    (htrim0 : (fun l => (lyReadTrimE G L0 i j hthr lib 0
      (.coordinate (lyB L0 i j (lyNA G) 0)) l).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2))
    (htrim1 : (fun l => (lyReadTrimE G L0 i j hthr lib 2
      (.coordinate (lyB L0 i j (lyNA G) 1)) l).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2))
    (q : Fin (lyDim kO rP)) : (lyOrdArgRaw G L0 i j hthr lib q).RegularAt z := by
  have hslot1 : ∀ m : Fin rP, (lySlot1E G L0 i j hthr lib m).RegularAt z := by
    intro m
    exact lySlot1E_reg G L0 i j hthr lib z m hρ0 htrim0
  have hslot2 : ∀ m : Fin rP, (lySlot2E G L0 i j hthr lib m).RegularAt z := by
    intro m
    exact lySlot2E_reg G L0 i j hthr lib z m hρ1 htrim1
  refine Fin.addCases (fun q => ?_) (fun _ => ?_) q
  · refine Fin.addCases (fun _ => ?_) (fun q => ?_) q
    · simp [lyOrdArgRaw, TerminalExpression.RegularAt]
    refine Fin.addCases (fun m => ?_) (fun _ => ?_) q
    · simp only [lyOrdArgRaw, Fin.append_left, Fin.append_right]
      change (lyPureArgE G L0 i j hthr lib m).RegularAt z
      unfold lyPureArgE
      by_cases hstate : N.profiles.statePower m = 0
      · simp only [if_pos hstate]
        by_cases hσ : G.σ = true
        · simpa [hσ] using hslot1 m
        · simpa [hσ] using hslot2 m
      · simp only [if_neg hstate, TerminalExpression.RegularAt]
    · simp [lyOrdArgRaw, TerminalExpression.RegularAt]
  · simp [lyOrdArgRaw, TerminalExpression.RegularAt]

private theorem lyOrdArgE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib))
    (hρ0 : (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 0)) ∈ ball (fun _ => 0) (1 / 2))
    (hρ1 : (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 1)) ∈ ball (fun _ => 0) (1 / 2))
    (htrim0 : (fun l => (lyReadTrimE G L0 i j hthr lib 0
      (.coordinate (lyB L0 i j (lyNA G) 0)) l).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2))
    (htrim1 : (fun l => (lyReadTrimE G L0 i j hthr lib 2
      (.coordinate (lyB L0 i j (lyNA G) 1)) l).eval z) ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2))
    (q : Fin G.spec.ordinaryDimension) : (lyOrdArgE G L0 i j hthr lib q).RegularAt z := by
  exact lyOrdArgRaw_reg G L0 i j hthr lib z hρ0 hρ1 htrim0 htrim1
    (Fin.cast (lySpecOrdDim G) q)

private theorem lyKargE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExt G L0 i j hthr lib)
    (q : Fin (lyNA G)) : (lyKargE G L0 i j hthr lib q).RegularAt z := by
  obtain ⟨hB, hρ0, hρ1, htrim0, htrim1, h9, h10⟩ :=
    lyExtG4_unpack G L0 i j hthr lib z hz
  have hleft : G.spec.left.count = rP := by simp [LyLetterData.spec, LyRoom.spec, residCharges]
  have hright : G.spec.right.count = rP := by simp [LyLetterData.spec, LyRoom.spec, residCharges]
  have hOrd : G.spec.ordinaryDimension = lyDim kO rP := by rfl
  have hslot1 : ∀ m : Fin G.spec.left.count,
      (lySlot1E G L0 i j hthr lib (Fin.cast hleft m)).RegularAt z := by
    intro m
    exact lySlot1E_reg G L0 i j hthr lib z (Fin.cast hleft m) hρ0 htrim0
  have hslot2 : ∀ m : Fin G.spec.right.count,
      (lySlot2E G L0 i j hthr lib (Fin.cast hright m)).RegularAt z := by
    intro m
    exact lySlot2E_reg G L0 i j hthr lib z (Fin.cast hright m) hρ1 htrim1
  refine Fin.addCases (fun _ => ?_) (fun q => ?_) q
  · simp only [lyKargE, Fin.append_left]
    simp [TerminalExpression.RegularAt]
  simp only [lyKargE, Fin.append_right]
  refine Fin.addCases (fun m => ?_) (fun q => ?_) q
  · simp only [lyKargE, Fin.append_left, Fin.append_right]
    exact lyLeftArgE_reg G L0 i j hthr lib z m (hslot1 m) h9
  simp only [lyKargE, Fin.append_right]
  refine Fin.addCases (fun m => ?_) (fun q => ?_) q
  · simp only [lyKargE, Fin.append_left, Fin.append_right]
    exact lyRightArgE_reg G L0 i j hthr lib z m (hslot2 m) h10
  simp only [lyKargE, Fin.append_right]
  refine Fin.addCases (fun _ => ?_) (fun q => ?_) q
  · simp [lyKargE, TerminalExpression.RegularAt]
  simp only [lyKargE, Fin.append_right]
  exact lyOrdArgE_reg G L0 i j hthr lib z hρ0 hρ1 htrim0 htrim1 q

private theorem lyOrdArgRaw_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space lyNB)
    (w w' : Space (lyNA G + 1)) (q : Fin (lyDim kO rP)) :
    (lyOrdArgRaw G L0 i j hthr lib q).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyOrdArgRaw G L0 i j hthr lib q).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w') := by
  refine Fin.addCases (fun q => ?_) (fun q => ?_) q
  · refine Fin.addCases (fun _ => ?_) (fun q => ?_) q
    · simp [lyOrdArgRaw, TerminalExpression.eval, lyOc, lyP, tgPt_p, Fin.append_left]
    refine Fin.addCases (fun m => ?_) (fun _ => ?_) q
    · simp only [lyOrdArgRaw, Fin.append_left, Fin.append_right]
      exact lyPureArgE_w_inv G L0 i j hthr lib xp e bi bj lg v w w' m
    · simp [lyOrdArgRaw, TerminalExpression.eval, lyB, tgPt_b, Fin.append_left, Fin.append_right]
  · simp [lyOrdArgRaw, TerminalExpression.eval, lyB, tgPt_b, Fin.append_right]

private theorem lyOrdArgE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space lyNB)
    (w w' : Space (lyNA G + 1)) (q : Fin G.spec.ordinaryDimension) :
    (lyOrdArgE G L0 i j hthr lib q).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyOrdArgE G L0 i j hthr lib q).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w') := by
  exact lyOrdArgRaw_w_inv G L0 i j hthr lib xp e bi bj lg v w w' (Fin.cast (lySpecOrdDim G) q)

private theorem lyKargE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space lyNB)
    (w w' : Space (lyNA G + 1)) (q : Fin (lyNA G)) :
    (lyKargE G L0 i j hthr lib q).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyKargE G L0 i j hthr lib q).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w') := by
  refine Fin.addCases (fun _ => ?_) (fun q => ?_) q
  · simp only [lyKargE, Fin.append_left, TerminalExpression.eval, lyB, tgPt_b]
  simp only [lyKargE, Fin.append_right]
  refine Fin.addCases (fun m => ?_) (fun q => ?_) q
  · simp only [lyKargE, Fin.append_left, Fin.append_right]
    exact lyLeftArgE_w_inv G L0 i j hthr lib xp e bi bj lg v w w' m
  simp only [lyKargE, Fin.append_right]
  refine Fin.addCases (fun m => ?_) (fun q => ?_) q
  · simp only [lyKargE, Fin.append_left, Fin.append_right]
    exact lyRightArgE_w_inv G L0 i j hthr lib xp e bi bj lg v w w' m
  simp only [lyKargE, Fin.append_right]
  refine Fin.addCases (fun _ => ?_) (fun q => ?_) q
  · simp [lyKargE, TerminalExpression.eval, lyB, tgPt_b]
  simp only [lyKargE, Fin.append_right]
  exact lyOrdArgE_w_inv G L0 i j hthr lib xp e bi bj lg v w w' q

@[simp] private theorem lyReadE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (xp : Space (lpDim L0 rP kO)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v v' : Space lyNB) (w w' : Space (lyNA G + 1)) :
    (fun m => (lyReadE G L0 i j hthr lib t m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
    (fun m => (lyReadE G L0 i j hthr lib t m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')) := by
  rw [lyReadE_eval, lyReadE_eval]

@[simp] private theorem lyReadTrimE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1))
    (hρ : ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')) :
    (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
    (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')) := by
  funext m
  refine Fin.addCases (fun m => ?_) (fun m => ?_) m
  · simp [lyReadTrimE, TerminalExpression.eval, lyOc, lyP, tgPt_p]
  · simp only [lyReadTrimE, Fin.append_right]
    split_ifs with hs
    · have hsum :
          (∑ x, supp1 (lyT L0 i j lyNB (lyNA G) t) (N.profiles.clockPower m : ℝ) x *
              tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w x) =
          ∑ x, supp1 (lyT L0 i j lyNB (lyNA G) t) (N.profiles.clockPower m : ℝ) x *
              tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w' x := by
        rw [supp1_sum, supp1_sum]
        simp [lyT, tgPt_tie]
      simp only [TerminalExpression.eval]
      rw [hsum]
      simp [lyCc, lyP, lyT, lyOpPow, tgPt_p, tgPt_tie, hρ]
    · simp [TerminalExpression.eval, lyCc, lyP, lyT, tgPt_p, tgPt_tie]

@[simp] private theorem lyReadOpE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (xp : Space (lpDim L0 rP kO)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v v' : Space lyNB) (w w' : Space (lyNA G + 1)) :
    (lyReadOpE G L0 i j hthr lib t).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyReadOpE G L0 i j hthr lib t).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  change G.W.Rd.actRe (fun m => (lyReadE G L0 i j hthr lib t m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
    G.W.Rd.actRe (fun m => (lyReadE G L0 i j hthr lib t m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w'))
  rw [lyReadE_w_inv]

@[simp] private theorem lyReadRestE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (xp : Space (lpDim L0 rP kO)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v v' : Space lyNB) (w w' : Space (lyNA G + 1)) :
    (lyReadRestE G L0 i j hthr lib t).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyReadRestE G L0 i j hthr lib t).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  change G.W.Rd.restRe (fun m => (lyReadE G L0 i j hthr lib t m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
    G.W.Rd.restRe (fun m => (lyReadE G L0 i j hthr lib t m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w'))
  rw [lyReadE_w_inv]

@[simp] private theorem lyReadLogE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (xp : Space (lpDim L0 rP kO)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v v' : Space lyNB) (w w' : Space (lyNA G + 1)) :
    (lyReadLogE G L0 i j hthr lib t).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyReadLogE G L0 i j hthr lib t).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  change G.W.Rd.logActRe (fun m => (lyReadE G L0 i j hthr lib t m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
    G.W.Rd.logActRe (fun m => (lyReadE G L0 i j hthr lib t m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w'))
  rw [lyReadE_w_inv]

@[simp] private theorem lyTrimActE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1))
    (hρ : ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')) :
    (lyTrimActE G L0 i j hthr lib t ρ).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyTrimActE G L0 i j hthr lib t ρ).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  change G.W.Rd.actRe (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
    G.W.Rd.actRe (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w'))
  rw [lyReadTrimE_w_inv G L0 i j hthr lib t ρ xp e bi bj lg v v' w w' hρ]

@[simp] private theorem lyTrimRestE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1))
    (hρ : ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')) :
    (lyTrimRestE G L0 i j hthr lib t ρ).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyTrimRestE G L0 i j hthr lib t ρ).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  change G.W.Rd.restRe (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
    G.W.Rd.restRe (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w'))
  rw [lyReadTrimE_w_inv G L0 i j hthr lib t ρ xp e bi bj lg v v' w w' hρ]

@[simp] private theorem lyTrimLogE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1))
    (hρ : ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')) :
    (lyTrimLogE G L0 i j hthr lib t ρ).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyTrimLogE G L0 i j hthr lib t ρ).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  change G.W.Rd.logActRe (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
    G.W.Rd.logActRe (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w'))
  rw [lyReadTrimE_w_inv G L0 i j hthr lib t ρ xp e bi bj lg v v' w w' hρ]

@[simp] private theorem lyWtE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1))
    (hρ : ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')) :
    (lyWtE G L0 i j hthr lib t ρ).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyWtE G L0 i j hthr lib t ρ).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  have htrim := lyTrimActE_w_inv G L0 i j hthr lib t ρ xp e bi bj lg v v' w w' hρ
  simp only [lyWtE, TerminalExpression.eval, lyT, lyBc, tgPt_p, tgPt_tie, supp1_sum]
  rw [hρ, htrim]

@[simp] private theorem lyW0E_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    (lyW0E G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyW0E G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  have hread := lyReadOpE_w_inv G L0 i j hthr lib 0 xp e bi bj lg v v' w w'
  simp only [lyW0E, TerminalExpression.eval, lyT, lyBc, tgPt_p, tgPt_tie, supp1_sum]
  rw [hread]

@[simp] private theorem lyGammaE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    (lyGammaE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyGammaE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  have hread := lyReadRestE_w_inv G L0 i j hthr lib 0 xp e bi bj lg v v' w w'
  simp only [lyGammaE, TerminalExpression.eval, lyT, lyBc, tgPt_p, tgPt_tie, supp1_sum]
  rw [hread]

private theorem lyTrimArgsE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) (tl tu : Fin 4)
    (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (hρ : ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')) :
    (fun q => (lyTrimArgsE G L0 i j hthr lib tl tu ρ q).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
    (fun q => (lyTrimArgsE G L0 i j hthr lib tl tu ρ q).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')) := by
  funext q
  refine Fin.addCases (fun q => ?_) (fun q => ?_) q
  · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · fin_cases q
      · simp only [lyTrimArgsE, Fin.append_left, Fin.append_right]
        change (TerminalExpression.mul
          (.coordinate (lyBc G L0 i j lyNB (lyNA G)))
          (.add (.mul (.affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) tl) 1))
              (.add (.constant 1) ρ))
            (.mul (.constant (-1))
              (.affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) tl) 1))))).eval
          (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
        (TerminalExpression.mul
          (.coordinate (lyBc G L0 i j lyNB (lyNA G)))
          (.add (.mul (.affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) tl) 1))
              (.add (.constant 1) ρ))
            (.mul (.constant (-1))
              (.affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) tl) 1))))).eval
          (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')
        simp [TerminalExpression.eval, lyP, lyT, lyBc, supp1_sum, tgPt_p, tgPt_tie, hρ]
      · simp only [lyTrimArgsE, Fin.append_left, Fin.append_right]
        change (TerminalExpression.mul
          (.mul (.affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) tl) 1))
            (.add (.constant 1) ρ))
          (.rationalPower (lyEnd L0 i j lyNB (lyNA G) tl) (-1))).eval
          (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
        (TerminalExpression.mul
          (.mul (.affineExponential 0 (supp1 (lyT L0 i j lyNB (lyNA G) tl) 1))
            (.add (.constant 1) ρ))
          (.rationalPower (lyEnd L0 i j lyNB (lyNA G) tl) (-1))).eval
          (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')
        simp [TerminalExpression.eval, lyP, lyT, lyEnd, supp1_sum, tgPt_p, tgPt_tie, hρ]
    · simp [lyTrimArgsE, TerminalExpression.eval, lyP, lyT, lyBc, lyCc, lyOc, lyEnd,
        tgPt_p, tgPt_tie, Fin.append, Fin.append_left, Fin.append_right]
  ·
    simp [lyTrimArgsE, TerminalExpression.eval, lyP, lyT, lyBc, lyCc, lyOc, lyEnd,
      tgPt_p, tgPt_tie, Fin.append, Fin.append_left, Fin.append_right]

@[simp] private theorem lyRhoE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) (t : Fin 4) :
    (lyRhoE G L0 i j hthr lib t).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyRhoE G L0 i j hthr lib t).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  have hcoord : (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)
      (lyBc G L0 i j lyNB (lyNA G)) =
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')
        (lyBc G L0 i j lyNB (lyNA G)) := by
    simp [lyBc, tgPt_p]
  have hsum :
      (∑ x, supp1 (lyT L0 i j lyNB (lyNA G) t) (-1) x *
        tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w x) =
      ∑ x, supp1 (lyT L0 i j lyNB (lyNA G) t) (-1) x *
        tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w' x := by
    rw [supp1_sum, supp1_sum]
    simp [lyT, tgPt_tie]
  simp only [lyRhoE, TerminalExpression.eval]
  rw [hcoord, hsum]

@[simp] private theorem lyTrimOpFE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    (lyTrimOpFE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyTrimOpFE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  have hρ : (lyRhoE G L0 i j hthr lib 0).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      (lyRhoE G L0 i j hthr lib 0).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
    exact lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0
  change G.opF.value (fun q => (lyTrimArgsE G L0 i j hthr lib 0 1
      (lyRhoE G L0 i j hthr lib 0) q).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
    G.opF.value (fun q => (lyTrimArgsE G L0 i j hthr lib 0 1
      (lyRhoE G L0 i j hthr lib 0) q).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w'))
  rw [lyTrimArgsE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0 1
    (lyRhoE G L0 i j hthr lib 0) hρ]

@[simp] private theorem lyTrimOpBE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    (lyTrimOpBE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyTrimOpBE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  have hρ : (lyRhoE G L0 i j hthr lib 2).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      (lyRhoE G L0 i j hthr lib 2).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
    exact lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 2
  change G.opB.value (fun q => (lyTrimArgsE G L0 i j hthr lib 2 3
      (lyRhoE G L0 i j hthr lib 2) q).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
    G.opB.value (fun q => (lyTrimArgsE G L0 i j hthr lib 2 3
      (lyRhoE G L0 i j hthr lib 2) q).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w'))
  rw [lyTrimArgsE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 2 3
    (lyRhoE G L0 i j hthr lib 2) hρ]

private theorem lyIncE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1))
    (hρ : ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')) :
    (lyIncE G L0 i j hthr lib t ρ).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyIncE G L0 i j hthr lib t ρ).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  have htrimAct := lyTrimActE_w_inv G L0 i j hthr lib t ρ xp e bi bj lg v v' w w' hρ
  have htrimLog := lyTrimLogE_w_inv G L0 i j hthr lib t ρ xp e bi bj lg v v' w w' hρ
  have hreadOp := lyReadOpE_w_inv G L0 i j hthr lib 0 xp e bi bj lg v v' w w'
  have hreadRest := lyReadRestE_w_inv G L0 i j hthr lib 0 xp e bi bj lg v v' w w'
  have hreadLog := lyReadLogE_w_inv G L0 i j hthr lib 0 xp e bi bj lg v v' w w'
  have hwt : (lyWtE G L0 i j hthr lib t ρ).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      (lyWtE G L0 i j hthr lib t ρ).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
    simp only [lyWtE, TerminalExpression.eval, lyT, lyBc, tgPt_p, tgPt_tie, supp1_sum]
    rw [hρ, htrimAct]
  have hw0 : (lyW0E G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      (lyW0E G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
    simp only [lyW0E, TerminalExpression.eval, lyT, lyBc, tgPt_p, tgPt_tie, supp1_sum]
    rw [hreadOp]
  have hgamma : (lyGammaE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      (lyGammaE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
    simp only [lyGammaE, TerminalExpression.eval, lyT, lyBc, tgPt_p, tgPt_tie, supp1_sum]
    rw [hreadRest]
  have hlog : Real.log (1 + ρ.eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) =
      Real.log (1 + ρ.eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')) := by
    rw [hρ]
  change ((lyWtE G L0 i j hthr lib t ρ).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) +
      -1 * (lyW0E G L0 i j hthr lib).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) +
      (lyGammaE G L0 i j hthr lib).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) *
      (Real.log (1 + ρ.eval
          (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)) +
        ((lyTrimLogE G L0 i j hthr lib t ρ).eval
            (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) +
          -1 * (lyReadLogE G L0 i j hthr lib 0).eval
            (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w))) =
    ((lyWtE G L0 i j hthr lib t ρ).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') +
      -1 * (lyW0E G L0 i j hthr lib).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')) +
      (lyGammaE G L0 i j hthr lib).eval
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') *
      (Real.log (1 + ρ.eval
          (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')) +
        ((lyTrimLogE G L0 i j hthr lib t ρ).eval
            (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') +
          -1 * (lyReadLogE G L0 i j hthr lib 0).eval
            (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')))
  rw [hwt, hw0, hgamma, hlog, htrimLog, hreadLog]

private theorem lyA2E_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    (lyA2E G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyA2E G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  let ρ := lyRhoE G L0 i j hthr lib 2
  have hρ : ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      ρ.eval (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
    exact lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 2
  have hinc := lyIncE_w_inv G L0 i j hthr lib 2 ρ xp e bi bj lg v v' w w' hρ
  have hreadRest := lyReadRestE_w_inv G L0 i j hthr lib 0 xp e bi bj lg v v' w w'
  have hgamma : (lyGammaE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      (lyGammaE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
    simp only [lyGammaE, TerminalExpression.eval, lyT, lyBc, tgPt_p, tgPt_tie, supp1_sum]
    rw [hreadRest]
  have hties :
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)
          (lyT L0 i j lyNB (lyNA G) 2) -
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w)
          (lyT L0 i j lyNB (lyNA G) 0) =
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')
          (lyT L0 i j lyNB (lyNA G) 2) -
        (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w')
          (lyT L0 i j lyNB (lyNA G) 0) := by
    simp [lyT, tgPt_tie]
  have hform (z : Space (lyDA G L0 i j hthr lib)) :
      (lyA2E G L0 i j hthr lib).eval z =
        (lyIncE G L0 i j hthr lib 2 ρ).eval z +
          (lyGammaE G L0 i j hthr lib).eval z *
            (z (lyT L0 i j lyNB (lyNA G) 2) - z (lyT L0 i j lyNB (lyNA G) 0)) := by
    simp only [lyA2E, lyIncE, TerminalExpression.eval]
    ring
  rw [hform, hform, hinc, hgamma, hties]

@[simp] private theorem lyLenE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    (lyLenE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyLenE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  have hA1 := lyIncE_w_inv G L0 i j hthr lib 0
    (lyRhoE G L0 i j hthr lib 0) xp e bi bj lg v v' w w'
    (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0)
  have hA2 := lyA2E_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  simp only [lyLenE, lyA1E, TerminalExpression.eval]
  rw [hA2, hA1]

@[simp] private theorem lyOuterE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    (lyOuterE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyOuterE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  have hlen := lyLenE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  have hinner : (lyInnerWE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
      (lyInnerWE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
    by_cases hσ : G.σ
    · simpa [lyInnerWE, hσ, lyW1E] using lyWtE_w_inv G L0 i j hthr lib 0
        (lyRhoE G L0 i j hthr lib 0) xp e bi bj lg v v' w w'
        (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0)
    · simpa [lyInnerWE, hσ, lyW2E] using lyWtE_w_inv G L0 i j hthr lib 2
        (lyRhoE G L0 i j hthr lib 2) xp e bi bj lg v v' w w'
        (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 2)
  simp only [lyOuterE, TerminalExpression.eval]
  rw [hinner, hlen]

@[simp] private theorem lyRatio1E_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    (lyRatio1E G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyRatio1E G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  have houter := lyOuterE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  have hweight := lyWtE_w_inv G L0 i j hthr lib 0
    (lyRhoE G L0 i j hthr lib 0) xp e bi bj lg v v' w w'
    (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0)
  simp only [lyRatio1E, lyW1E, TerminalExpression.eval]
  rw [houter, hweight]

@[simp] private theorem lyRatio2E_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    (lyRatio2E G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyRatio2E G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  have houter := lyOuterE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  have hweight := lyWtE_w_inv G L0 i j hthr lib 2
    (lyRhoE G L0 i j hthr lib 2) xp e bi bj lg v v' w w'
    (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 2)
  simp only [lyRatio2E, lyW2E, TerminalExpression.eval]
  rw [houter, hweight]

@[simp] private theorem lyInnerWE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    (lyInnerWE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyInnerWE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  by_cases hσ : G.σ
  · simpa [lyInnerWE, hσ, lyW1E] using lyWtE_w_inv G L0 i j hthr lib 0
      (lyRhoE G L0 i j hthr lib 0) xp e bi bj lg v v' w w'
      (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0)
  · simpa [lyInnerWE, hσ, lyW2E] using lyWtE_w_inv G L0 i j hthr lib 2
      (lyRhoE G L0 i j hthr lib 2) xp e bi bj lg v v' w w'
      (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 2)

@[simp] private theorem lyDeltaRatioE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    (lyDeltaRatioE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyDeltaRatioE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  have hγ := lyGammaE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  have hin := lyInnerWE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  simp only [lyDeltaRatioE, TerminalExpression.eval]
  rw [hγ, hin]

@[simp] private theorem lyLenRatioE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    (lyLenRatioE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyLenRatioE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  have hlen := lyLenE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  have hin := lyInnerWE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  simp only [lyLenRatioE, TerminalExpression.eval]
  rw [hlen, hin]

private theorem lyψB_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) (q : Fin lyNB) :
    (lyψB G L0 i j hthr lib q).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyψB G L0 i j hthr lib q).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w') := by
  fin_cases q
  case «0» =>
    simpa [lyψB] using lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0
  case «1» =>
    simpa [lyψB] using lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 2
  case «2» =>
    simpa [lyψB, lyA1E] using lyIncE_w_inv G L0 i j hthr lib 0
      (lyRhoE G L0 i j hthr lib 0) xp e bi bj lg v v' w w'
      (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0)
  case «3» =>
    simpa [lyψB, lyA2E] using lyA2E_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  case «4» =>
    simpa [lyψB, lyW1E] using lyWtE_w_inv G L0 i j hthr lib 0
      (lyRhoE G L0 i j hthr lib 0) xp e bi bj lg v v' w w'
      (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0)
  case «5» =>
    simpa [lyψB, lyW2E] using lyWtE_w_inv G L0 i j hthr lib 2
      (lyRhoE G L0 i j hthr lib 2) xp e bi bj lg v v' w w'
      (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 2)
  case «6» =>
    simpa [lyψB] using lyGammaE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  case «7» =>
    simpa [lyψB] using lyLenE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  case «8» =>
    simpa [lyψB] using lyOuterE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  case «9» =>
    simpa [lyψB] using lyRatio1E_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  case «10» =>
    simpa [lyψB] using lyRatio2E_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  case «11» =>
    simpa [lyψB] using lyDeltaRatioE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  case «12» =>
    simpa [lyψB] using lyLenRatioE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  case «13» =>
    simpa [lyψB] using lyTrimOpFE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  case «14» =>
    simpa [lyψB] using lyTrimOpBE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'

@[simp] private theorem lyOutE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    (lyOutE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyOutE G L0 i j hthr lib).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w') := by
  simp [lyOutE, TerminalExpression.eval, lyT, lyB, tgPt_tie, tgPt_b]

private theorem lyψE_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space lyNB)
    (w w' : Space (lyNA G + 1)) (q : Fin (lyNA G + 1)) :
    (lyψE G L0 i j hthr lib q).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w) =
    (lyψE G L0 i j hthr lib q).eval
      (tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w') := by
  refine Fin.addCases (fun q => ?_) (fun _ => ?_) q
  · simp only [lyψE, Fin.append_left]
    exact lyKargE_w_inv G L0 i j hthr lib xp e bi bj lg v w w' q
  · simp only [lyψE, Fin.append_right]
    exact lyOutE_w_inv G L0 i j hthr lib xp e bi bj lg v w w'

private theorem lyExtB_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w ∈
        lyExtB G L0 i j hthr lib →
      tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w' ∈
        lyExtB G L0 i j hthr lib := by
  intro hz
  let z := tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w
  let z' := tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v' w'
  obtain ⟨hB0, hρ0, hρ2, hread0, hread2, htrim0, htrim2, hargF, hargB,
    hW1, hW2, hlen, houter⟩ := lyExtB12_unpack G L0 i j hthr lib z hz
  dsimp [z, z'] at hB0 hρ0 hρ2 hread0 hread2 htrim0 htrim2 hargF hargB hW1 hW2 hlen houter
  have hρ0eq : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval z) =
      (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval z') := by
    funext q
    exact lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0
  have hρ2eq : (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval z) =
      (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval z') := by
    funext q
    exact lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 2
  have hread0eq := lyReadE_w_inv G L0 i j hthr lib 0 xp e bi bj lg v v' w w'
  have hread2eq := lyReadE_w_inv G L0 i j hthr lib 2 xp e bi bj lg v v' w w'
  have htrim0eq := lyReadTrimE_w_inv G L0 i j hthr lib 0
    (lyRhoE G L0 i j hthr lib 0) xp e bi bj lg v v' w w' (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0)
  have htrim2eq := lyReadTrimE_w_inv G L0 i j hthr lib 2
    (lyRhoE G L0 i j hthr lib 2) xp e bi bj lg v v' w w' (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 2)
  have hargFeq := lyTrimArgsE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0 1
    (lyRhoE G L0 i j hthr lib 0) (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0)
  have hargBeq := lyTrimArgsE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 2 3
    (lyRhoE G L0 i j hthr lib 2) (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 2)
  have hW1eq := lyWtE_w_inv G L0 i j hthr lib 0 (lyRhoE G L0 i j hthr lib 0)
    xp e bi bj lg v v' w w' (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 0)
  have hW2eq := lyWtE_w_inv G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2)
    xp e bi bj lg v v' w w' (lyRhoE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w' 2)
  have hleneq := lyLenE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  have houtereq := lyOuterE_w_inv G L0 i j hthr lib xp e bi bj lg v v' w w'
  have hB0' : z' ∈ lyExtB0 G L0 i j hthr lib := by
    dsimp [z']
    rcases hB0 with ⟨hs, he⟩
    change 0 < (lyBaseScalarE G L0 i j hthr lib 0).eval z' ∧
      ∀ t : Fin 4, 0 < z' (lyEnd L0 i j lyNB (lyNA G) t)
    constructor
    · have hsEq : (lyBaseScalarE G L0 i j hthr lib 0).eval z =
          (lyBaseScalarE G L0 i j hthr lib 0).eval z' := by
        simp [z, z', lyBaseScalarE, TerminalExpression.eval, lyBc, lyP, tgPt_p]
      rw [← hsEq]
      exact hs
    · intro t
      have heq : z (lyEnd L0 i j lyNB (lyNA G) t) =
          z' (lyEnd L0 i j lyNB (lyNA G) t) := by
        simp [z, z', lyEnd, tgPt_e]
      rw [← heq]
      exact he t
  have hB1' : z' ∈ lyExtB1 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtB0 G L0 i j hthr lib ∧
      (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 0).eval z') ∈ ball (fun _ => 0) (1 / 2)
    exact ⟨hB0', by rw [← hρ0eq]; exact hρ0⟩
  have hB2' : z' ∈ lyExtB2 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtB1 G L0 i j hthr lib ∧
      (fun _ : Fin 1 => (lyRhoE G L0 i j hthr lib 2).eval z') ∈ ball (fun _ => 0) (1 / 2)
    exact ⟨hB1', by rw [← hρ2eq]; exact hρ2⟩
  have hB3' : z' ∈ lyExtB3 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtB2 G L0 i j hthr lib ∧
      (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z') ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)
    exact ⟨hB2', by rw [← hread0eq]; exact hread0⟩
  have hB4' : z' ∈ lyExtB4 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtB3 G L0 i j hthr lib ∧
      (fun m => (lyReadE G L0 i j hthr lib 2 m).eval z') ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)
    exact ⟨hB3', by rw [← hread2eq]; exact hread2⟩
  have hB5' : z' ∈ lyExtB5 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtB4 G L0 i j hthr lib ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 0
        (lyRhoE G L0 i j hthr lib 0) m).eval z') ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)
    exact ⟨hB4', by rw [← htrim0eq]; exact htrim0⟩
  have hB6' : z' ∈ lyExtB6 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtB5 G L0 i j hthr lib ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 2
        (lyRhoE G L0 i j hthr lib 2) m).eval z') ∈ ball (readCenter G.ω₀) (G.K.ρ₁ / 2)
    exact ⟨hB5', by rw [← htrim2eq]; exact htrim2⟩
  have hB7' : z' ∈ lyExtB7 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtB6 G L0 i j hthr lib ∧
      (fun q => (lyTrimArgsE G L0 i j hthr lib 0 1
        (lyRhoE G L0 i j hthr lib 0) q).eval z') ∈ ball G.opF.center G.opF.radius
    exact ⟨hB6', by rw [← hargFeq]; exact hargF⟩
  have hB8' : z' ∈ lyExtB8 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtB7 G L0 i j hthr lib ∧
      (fun q => (lyTrimArgsE G L0 i j hthr lib 2 3
        (lyRhoE G L0 i j hthr lib 2) q).eval z') ∈ ball G.opB.center G.opB.radius
    exact ⟨hB7', by rw [← hargBeq]; exact hargB⟩
  have hB9' : z' ∈ lyExtB9 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtB8 G L0 i j hthr lib ∧
      0 < (lyWtE G L0 i j hthr lib 0 (lyRhoE G L0 i j hthr lib 0)).eval z'
    exact ⟨hB8', by rw [← hW1eq]; exact hW1⟩
  have hB10' : z' ∈ lyExtB10 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtB9 G L0 i j hthr lib ∧
      0 < (lyWtE G L0 i j hthr lib 2 (lyRhoE G L0 i j hthr lib 2)).eval z'
    exact ⟨hB9', by rw [← hW2eq]; exact hW2⟩
  have hB11' : z' ∈ lyExtB11 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtB10 G L0 i j hthr lib ∧
      0 < (lyLenE G L0 i j hthr lib).eval z'
    exact ⟨hB10', by rw [← hleneq]; exact hlen⟩
  change z' ∈ lyExtB12 G L0 i j hthr lib
  dsimp [z']
  change z' ∈ lyExtB11 G L0 i j hthr lib ∧
    0 < (lyOuterE G L0 i j hthr lib).eval z'
  exact ⟨hB11', by rw [← houtereq]; exact houter⟩

private theorem lyExt_w_inv (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 rP kO)) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space lyNB)
    (w w' : Space (lyNA G + 1)) :
    tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w ∈
        lyExt G L0 i j hthr lib →
      tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w' ∈
        lyExt G L0 i j hthr lib := by
  intro hz
  let z := tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w
  let z' := tgPt L0 i j (lpDim L0 rP kO) lyNB (lyNA G) xp e bi bj lg v w'
  obtain ⟨hB, hρ0, hρ1, htrim0, htrim1, h9, h10⟩ :=
    lyExtG4_unpack G L0 i j hthr lib z hz
  have hB' := lyExtB_w_inv G L0 i j hthr lib xp e bi bj lg v v w w' hB
  have hρ0eq : (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 0)) =
      (fun _ : Fin 1 => z' (lyB L0 i j (lyNA G) 0)) := by
    funext q
    simp [z, z', lyB, tgPt_b]
  have hρ1eq : (fun _ : Fin 1 => z (lyB L0 i j (lyNA G) 1)) =
      (fun _ : Fin 1 => z' (lyB L0 i j (lyNA G) 1)) := by
    funext q
    simp [z, z', lyB, tgPt_b]
  have htrim0eq :
      (fun m => (lyReadTrimE G L0 i j hthr lib 0
        (.coordinate (lyB L0 i j (lyNA G) 0)) m).eval z) =
      (fun m => (lyReadTrimE G L0 i j hthr lib 0
        (.coordinate (lyB L0 i j (lyNA G) 0)) m).eval z') := by
    funext m
    exact lyReadTrimCoord_w_inv G L0 i j hthr lib xp e bi bj lg v w w' 0 0 m
  have htrim1eq :
      (fun m => (lyReadTrimE G L0 i j hthr lib 2
        (.coordinate (lyB L0 i j (lyNA G) 1)) m).eval z) =
      (fun m => (lyReadTrimE G L0 i j hthr lib 2
        (.coordinate (lyB L0 i j (lyNA G) 1)) m).eval z') := by
    funext m
    exact lyReadTrimCoord_w_inv G L0 i j hthr lib xp e bi bj lg v w w' 2 1 m
  have h9eq : z (lyB L0 i j (lyNA G) 9) = z' (lyB L0 i j (lyNA G) 9) := by
    simp [z, z', lyB, tgPt_b]
  have h10eq : z (lyB L0 i j (lyNA G) 10) = z' (lyB L0 i j (lyNA G) 10) := by
    simp [z, z', lyB, tgPt_b]
  have hG0' : z' ∈ lyExtG0 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtB G L0 i j hthr lib ∧
      (fun _ : Fin 1 => z' (lyB L0 i j (lyNA G) 0)) ∈ ball (fun _ => 0) (1 / 2)
    exact ⟨hB', by rw [← hρ0eq]; exact hρ0⟩
  have hG1' : z' ∈ lyExtG1 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtG0 G L0 i j hthr lib ∧
      (fun _ : Fin 1 => z' (lyB L0 i j (lyNA G) 1)) ∈ ball (fun _ => 0) (1 / 2)
    exact ⟨hG0', by rw [← hρ1eq]; exact hρ1⟩
  have hG2' : z' ∈ lyExtG2 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtG1 G L0 i j hthr lib ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 0
        (.coordinate (lyB L0 i j (lyNA G) 0)) m).eval z') ∈
          ball (readCenter G.ω₀) (G.K.ρ₁ / 2)
    exact ⟨hG1', by rw [← htrim0eq]; exact htrim0⟩
  have hG3' : z' ∈ lyExtG3 G L0 i j hthr lib := by
    dsimp [z']
    change z' ∈ lyExtG2 G L0 i j hthr lib ∧
      (fun m => (lyReadTrimE G L0 i j hthr lib 2
        (.coordinate (lyB L0 i j (lyNA G) 1)) m).eval z') ∈
          ball (readCenter G.ω₀) (G.K.ρ₁ / 2)
    exact ⟨hG2', by rw [← htrim1eq]; exact htrim1⟩
  change z' ∈ lyExtG4 G L0 i j hthr lib
  dsimp [z']
  change z' ∈ lyExtG3 G L0 i j hthr lib ∧
    0 < z' (lyB L0 i j (lyNA G) 9) ∧ 0 < z' (lyB L0 i j (lyNA G) 10)
  exact ⟨hG3', ⟨by rw [← h9eq]; exact h9, by rw [← h10eq]; exact h10⟩⟩

private theorem lyBaseCharts (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (x : Space (lpDim L0 rP kO + 4))
    (hx : x ∈ (G.presentation L0 i j).arguments.base) :
    tgChL L0 (lpι L0 rP kO) x ∈ (L0.chart i).graph.base ∧
      tgChR L0 (lpι L0 rP kO) x ∈ (L0.chart j).graph.base ∧
      ∀ t, tgTie L0 i j (lyTie L0 i j) t
        (Fin.append x (Fin.append (tgBI L0 i (lpι L0 rP kO) x)
          (tgBJ L0 j (lpι L0 rP kO) x))) ∈ stageRange ((lyTie L0 i j).kind t) := by
  have hbase : x ∈ G.base L0 i j := by
    simpa [LyLetterData.presentation, explicitGraph] using hx
  have hpre : x ∈ G.preSet L0 i j := hbase.1
  have hpos : x ∈ LongLetterData.posSet L0 (r := rP) (k := kO) i j := hpre.1
  refine ⟨hpos.1.1, hpos.1.2, fun t => ?_⟩
  have hp := hpos.2
  fin_cases t
  · simpa [lyTie, stageRange, tgTie_val, rdClockL, tgBI] using hp.1
  · simpa [lyTie, stageRange, tgTie_val, rdStateL, tgBI] using hp.2.1
  · simpa [lyTie, stageRange, tgTie_val, rdClockR, tgBJ] using hp.2.2.1
  · simpa [lyTie, stageRange, tgTie_val, rdStateR, tgBJ] using hp.2.2.2

private theorem lyOutE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) : (lyOutE G L0 i j hthr lib).RegularAt z := by
  simp [lyOutE, TerminalExpression.RegularAt]

private theorem lyψE_reg (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (hz : z ∈ lyExt G L0 i j hthr lib)
    (q : Fin (lyNA G + 1)) : (lyψE G L0 i j hthr lib q).RegularAt z := by
  refine Fin.addCases (fun q => ?_) (fun _ => ?_) q
  · simp only [lyψE, Fin.append_left]
    exact lyKargE_reg G L0 i j hthr lib z hz q
  · simp only [lyψE, Fin.append_right]
    exact lyOutE_reg G L0 i j hthr lib z

private theorem lyTrimArgsE_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (tl tu : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (z : Space (lyDA G L0 i j hthr lib)) :
    (fun q => (lyTrimArgsE G L0 i j hthr lib tl tu ρ q).eval z) =
      clockPar
        (z (lyBc G L0 i j lyNB (lyNA G)) *
          (Real.exp (z (lyT L0 i j lyNB (lyNA G) tl)) * (1 + ρ.eval z) -
            Real.exp (z (lyT L0 i j lyNB (lyNA G) tl))))
        (Real.exp (z (lyT L0 i j lyNB (lyNA G) tl)) * (1 + ρ.eval z) *
          Real.rpow (z (lyEnd L0 i j lyNB (lyNA G) tl)) (-1 : ℝ))
        (fun m => z (lyCc G L0 i j lyNB (lyNA G) m) *
          Real.rpow (z (lyEnd L0 i j lyNB (lyNA G) tl)) (N.profiles.clockPower m : ℝ) *
          Real.rpow (z (lyEnd L0 i j lyNB (lyNA G) tu)) (N.profiles.statePower m : ℝ))
        (fun m => z (lyOc G L0 i j lyNB (lyNA G) m)) := by
  funext q
  refine Fin.addCases (fun q => ?_) (fun l => ?_) q
  · refine Fin.addCases (fun q => ?_) (fun m => ?_) q
    · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · simp only [lyTrimArgsE, clockPar, Fin.append_left, Fin.append_right]
        fin_cases q
        simp only [lyTrimArgsE, TerminalExpression.eval, clockPar, Fin.append_left,
          Fin.append_right, supp1_sum, zero_add, one_mul]
        ring
      · simp only [lyTrimArgsE, clockPar, Fin.append_left, Fin.append_right]
        fin_cases q
        simp only [lyTrimArgsE, TerminalExpression.eval, clockPar, Fin.append_left,
          Fin.append_right, supp1_sum, zero_add, one_mul]
        ring
    · simp only [lyTrimArgsE, TerminalExpression.eval, clockPar, Fin.append_left,
        Fin.append_right]
      ring
  · simp only [lyTrimArgsE, TerminalExpression.eval, clockPar, Fin.append_left,
      Fin.append_right]

private theorem lyTrimArgsE_graph (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (x : Space (lpDim L0 rP kO + 4)) (z : Space (lyDA G L0 i j hthr lib))
    (tl tu : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (T0 u0 Ttrim : ℝ)
    (hT0 : 0 < T0)
    (hTie : z (lyT L0 i j lyNB (lyNA G) tl) = Real.log T0)
    (hEndL : z (lyEnd L0 i j lyNB (lyNA G) tl) = T0)
    (hEndU : z (lyEnd L0 i j lyNB (lyNA G) tu) = u0)
    (hB : z (lyBc G L0 i j lyNB (lyNA G)) = rdB L0 rP kO x)
    (hC : ∀ m, z (lyCc G L0 i j lyNB (lyNA G) m) = rdC L0 rP kO x m)
    (hO : ∀ m, z (lyOc G L0 i j lyNB (lyNA G) m) = rdO L0 rP kO x m)
    (hclock : T0 * (1 + ρ.eval z) = Ttrim) :
    (fun q => (lyTrimArgsE G L0 i j hthr lib tl tu ρ q).eval z) =
      lgArgsRaw N.profiles.clockPower N.profiles.statePower
        (rdB L0 rP kO x) (rdC L0 rP kO x) (rdO L0 rP kO x) T0 u0 Ttrim := by
  rw [lyTrimArgsE_eval]
  rw [hB, hTie, hEndL, hEndU]
  have hfirst : rdB L0 rP kO x *
      (Real.exp (Real.log T0) * (1 + ρ.eval z) - Real.exp (Real.log T0)) =
      rdB L0 rP kO x * (Ttrim - T0) := by
    rw [Real.exp_log hT0, hclock]
  have hratio : Real.exp (Real.log T0) * (1 + ρ.eval z) *
      Real.rpow T0 (-1 : ℝ) = Ttrim * Real.rpow T0 (-1 : ℝ) := by
    rw [Real.exp_log hT0, hclock]
  have hprof : (fun m => z (lyCc G L0 i j lyNB (lyNA G) m) *
      Real.rpow (z (lyEnd L0 i j lyNB (lyNA G) tl)) (N.profiles.clockPower m : ℝ) *
      Real.rpow (z (lyEnd L0 i j lyNB (lyNA G) tu)) (N.profiles.statePower m : ℝ)) =
      fun m => rdC L0 rP kO x m * Real.rpow T0 (N.profiles.clockPower m : ℝ) *
        Real.rpow u0 (N.profiles.statePower m : ℝ) := by
    funext m
    rw [hC m, hEndL, hEndU]
  have hOrd : (fun m => z (lyOc G L0 i j lyNB (lyNA G) m)) = rdO L0 rP kO x := by
    funext m
    exact hO m
  apply clockPar_ext
  · simpa [lgArgsRaw, Real.exp_log hT0, hclock] using hfirst
  · simpa [lgArgsRaw, Real.exp_log hT0, hclock] using hratio
  · simpa [lgArgsRaw, hEndL, hEndU] using hprof
  · simpa [lgArgsRaw] using hOrd

private theorem lyWtE_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (z : Space (lyDA G L0 i j hthr lib))
    (hρ : (fun _ : Fin 1 => ρ.eval z) ∈ ball (fun _ => 0) (1 / 2)) :
    (lyWtE G L0 i j hthr lib t ρ).eval z =
      (sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G))) *
        Real.exp (z (lyT L0 i j lyNB (lyNA G) t)) * (1 + ρ.eval z) *
          G.W.Rd.actRe (fun m =>
            (lyReadTrimE G L0 i j hthr lib t ρ m).eval z) := by
  simp [lyWtE, lyTrimActE, lyOpAct, TerminalExpression.eval, supp1_sum]
  rw [lyReadTrimE_eval G L0 i j hthr lib t ρ z hρ]
  ring

private theorem lyW0E_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) :
    (lyW0E G L0 i j hthr lib).eval z =
      (sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G))) *
        Real.exp (z (lyT L0 i j lyNB (lyNA G) 0)) *
          G.W.Rd.actRe (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) := by
  simp [lyW0E, lyReadOpE, lyOpAct, TerminalExpression.eval, supp1_sum]
  ring

private theorem lyGammaE_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) :
    (lyGammaE G L0 i j hthr lib).eval z =
      (sgnB G.κ * z (lyBc G L0 i j lyNB (lyNA G))) *
        Real.exp (z (lyT L0 i j lyNB (lyNA G) 0)) *
          G.W.Rd.restRe (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) := by
  simp [lyGammaE, lyReadRestE, lyOpRest, TerminalExpression.eval, supp1_sum]
  ring

private theorem lyTrimLogE_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (z : Space (lyDA G L0 i j hthr lib)) :
    (lyTrimLogE G L0 i j hthr lib t ρ).eval z =
      G.W.Rd.logActRe (fun m => (lyReadTrimE G L0 i j hthr lib t ρ m).eval z) := by
  simp [lyTrimLogE, lyReadLogE, lyOpLogAct, TerminalExpression.eval]

private theorem lyReadLogE_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (z : Space (lyDA G L0 i j hthr lib)) :
    (lyReadLogE G L0 i j hthr lib t).eval z =
      G.W.Rd.logActRe (fun m => (lyReadE G L0 i j hthr lib t m).eval z) := by
  simp [lyReadLogE, lyOpLogAct, TerminalExpression.eval]

private theorem lyIncE_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (t : Fin 4) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (z : Space (lyDA G L0 i j hthr lib)) :
    (lyIncE G L0 i j hthr lib t ρ).eval z =
      (lyWtE G L0 i j hthr lib t ρ).eval z - (lyW0E G L0 i j hthr lib).eval z +
        (lyGammaE G L0 i j hthr lib).eval z *
          (Real.log (1 + ρ.eval z) +
            (lyTrimLogE G L0 i j hthr lib t ρ).eval z -
              (lyReadLogE G L0 i j hthr lib 0).eval z) := by
  simp [lyIncE, TerminalExpression.eval, lyOpLog1p]
  ring

private theorem lyA1E_graph_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (B : ℝ) (C : Space rP) (O : Space kO)
    (TL T1 : ℝ) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (hB : z (lyBc G L0 i j lyNB (lyNA G)) = B)
    (hTie : z (lyT L0 i j lyNB (lyNA G) 0) = Real.log TL)
    (hρ : (fun _ : Fin 1 => ρ.eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hread0 : (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) =
      readIn N O C (Real.log TL))
    (htrim1 : (fun m => (lyReadTrimE G L0 i j hthr lib 0 ρ m).eval z) =
      readIn N O C (Real.log T1))
    (hclock : TL * (1 + ρ.eval z) = T1)
    (hden : 0 < sgnB G.κ * B) (hTL : 0 < TL) (hT1 : 0 < T1)
    (hact0 : 0 < G.W.Rd.actRe (readIn N O C (Real.log TL)))
    (hact1 : 0 < G.W.Rd.actRe (readIn N O C (Real.log T1))) :
    (lyIncE G L0 i j hthr lib 0 ρ).eval z = G.incE B C O TL T1 := by
  have hwt0 : (lyW0E G L0 i j hthr lib).eval z = G.wE B C O TL := by
    rw [lyW0E_eval, hB, hTie, hread0]
    simp only [LyLetterData.wE, AnnularResidual.actE]
  have hwt1 : (lyWtE G L0 i j hthr lib 0 ρ).eval z = G.wE B C O T1 := by
    rw [lyWtE_eval G L0 i j hthr lib 0 ρ z hρ, hB, hTie, htrim1]
    simp only [LyLetterData.wE, AnnularResidual.actE]
    calc
      (sgnB G.κ * B) * Real.exp (Real.log TL) * (1 + ρ.eval z) *
          G.W.Rd.actRe (readIn N O C (Real.log T1)) =
        (sgnB G.κ * B) * (TL * (1 + ρ.eval z)) *
          G.W.Rd.actRe (readIn N O C (Real.log T1)) := by
            rw [Real.exp_log hTL]
            ring
      _ = (sgnB G.κ * B) * T1 *
          G.W.Rd.actRe (readIn N O C (Real.log T1)) := by rw [hclock]
      _ = (sgnB G.κ * B) * Real.exp (Real.log T1) *
          G.W.Rd.actRe (readIn N O C (Real.log T1)) := by
            exact congrArg (fun u => (sgnB G.κ * B) * u *
              G.W.Rd.actRe (readIn N O C (Real.log T1))) (Real.exp_log hT1).symm
  have hgamma : (lyGammaE G L0 i j hthr lib).eval z = G.gE B C O TL := by
    rw [lyGammaE_eval, hB, hTie, hread0]
    simp only [LyLetterData.gE, AnnularResidual.gamE]
  have htimeRatio : T1 / TL = 1 + ρ.eval z := by
    rw [← hclock]
    field_simp [ne_of_gt hTL]
  have hwr : G.wE B C O T1 / G.wE B C O TL =
      (T1 / TL) *
        (G.W.Rd.actRe (readIn N O C (Real.log T1)) /
          G.W.Rd.actRe (readIn N O C (Real.log TL))) := by
    simp only [LyLetterData.wE, AnnularResidual.actE]
    let K : ℝ := sgnB G.κ * B
    have hK : K ≠ 0 := ne_of_gt hden
    change (K * Real.exp (Real.log T1) * G.W.Rd.actRe (readIn N O C (Real.log T1))) /
        (K * Real.exp (Real.log TL) * G.W.Rd.actRe (readIn N O C (Real.log TL))) = _
    rw [Real.exp_log hT1, Real.exp_log hTL]
    field_simp [hK, ne_of_gt hTL, hact0.ne']
  have hlogw : Real.log (G.wE B C O T1 / G.wE B C O TL) =
      Real.log (1 + ρ.eval z) +
        G.W.Rd.logActRe (readIn N O C (Real.log T1)) -
          G.W.Rd.logActRe (readIn N O C (Real.log TL)) := by
    rw [hwr, Real.log_mul (ne_of_gt (div_pos hT1 hTL))
      (ne_of_gt (div_pos hact1 hact0)), htimeRatio, Real.log_div hact1.ne' hact0.ne']
    simp [AnnularResidual.logActRe]
    ring
  rw [lyIncE_eval, lyTrimLogE_eval, lyReadLogE_eval, htrim1, hread0]
  simp only [LyLetterData.incE]
  rw [hwt1, hwt0, hgamma, hlogw]

private theorem lyA2E_graph_eval (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (z : Space (lyDA G L0 i j hthr lib)) (B : ℝ) (C : Space rP) (O : Space kO)
    (TL TR T2 : ℝ) (ρ : TerminalExpression (lyP0 G L0 i j hthr lib))
    (hρeq : ρ = lyRhoE G L0 i j hthr lib 2)
    (hB : z (lyBc G L0 i j lyNB (lyNA G)) = B)
    (hTieL : z (lyT L0 i j lyNB (lyNA G) 0) = Real.log TL)
    (hTieR : z (lyT L0 i j lyNB (lyNA G) 2) = Real.log TR)
    (hρ : (fun _ : Fin 1 => ρ.eval z) ∈ ball (fun _ => 0) (1 / 2))
    (hread0 : (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z) =
      readIn N O C (Real.log TL))
    (htrim2 : (fun m => (lyReadTrimE G L0 i j hthr lib 2 ρ m).eval z) =
      readIn N O C (Real.log T2))
    (hclock : TR * (1 + ρ.eval z) = T2)
    (hden : 0 < sgnB G.κ * B) (hTL : 0 < TL) (hTR : 0 < TR) (hT2 : 0 < T2)
    (hact0 : 0 < G.W.Rd.actRe (readIn N O C (Real.log TL)))
    (hact2 : 0 < G.W.Rd.actRe (readIn N O C (Real.log T2))) :
    (lyA2E G L0 i j hthr lib).eval z = G.incE B C O TL T2 := by
  have hwt0 : (lyW0E G L0 i j hthr lib).eval z = G.wE B C O TL := by
    rw [lyW0E_eval, hB, hTieL, hread0]
    simp only [LyLetterData.wE, AnnularResidual.actE]
  have hwt2 : (lyWtE G L0 i j hthr lib 2 ρ).eval z = G.wE B C O T2 := by
    rw [lyWtE_eval G L0 i j hthr lib 2 ρ z hρ, hB, hTieR, htrim2]
    simp only [LyLetterData.wE, AnnularResidual.actE]
    calc
      (sgnB G.κ * B) * Real.exp (Real.log TR) * (1 + ρ.eval z) *
          G.W.Rd.actRe (readIn N O C (Real.log T2)) =
        (sgnB G.κ * B) * (TR * (1 + ρ.eval z)) *
          G.W.Rd.actRe (readIn N O C (Real.log T2)) := by
            rw [Real.exp_log hTR]
            ring
      _ = (sgnB G.κ * B) * T2 *
          G.W.Rd.actRe (readIn N O C (Real.log T2)) := by rw [hclock]
      _ = (sgnB G.κ * B) * Real.exp (Real.log T2) *
          G.W.Rd.actRe (readIn N O C (Real.log T2)) := by
            exact congrArg (fun u => (sgnB G.κ * B) * u *
              G.W.Rd.actRe (readIn N O C (Real.log T2))) (Real.exp_log hT2).symm
  have hgamma : (lyGammaE G L0 i j hthr lib).eval z = G.gE B C O TL := by
    rw [lyGammaE_eval, hB, hTieL, hread0]
    simp only [LyLetterData.gE, AnnularResidual.gamE]
  have htimeRatio : T2 / TL = (TR / TL) * (1 + ρ.eval z) := by
    rw [← hclock]
    field_simp [ne_of_gt hTL]
  have hwr : G.wE B C O T2 / G.wE B C O TL =
      (T2 / TL) *
        (G.W.Rd.actRe (readIn N O C (Real.log T2)) /
          G.W.Rd.actRe (readIn N O C (Real.log TL))) := by
    simp only [LyLetterData.wE, AnnularResidual.actE]
    let K : ℝ := sgnB G.κ * B
    have hK : K ≠ 0 := ne_of_gt hden
    change (K * Real.exp (Real.log T2) * G.W.Rd.actRe (readIn N O C (Real.log T2))) /
        (K * Real.exp (Real.log TL) * G.W.Rd.actRe (readIn N O C (Real.log TL))) = _
    rw [Real.exp_log hT2, Real.exp_log hTL]
    field_simp [hK, ne_of_gt hTL, hact0.ne']
  have hρpos : 0 < 1 + ρ.eval z := by
    have heq : 1 + ρ.eval z = T2 / TR := by
      field_simp [ne_of_gt hTR]
      nlinarith [hclock]
    rw [heq]
    exact div_pos hT2 hTR
  have hlogw : Real.log (G.wE B C O T2 / G.wE B C O TL) =
      (Real.log TR - Real.log TL) + Real.log (1 + ρ.eval z) +
        G.W.Rd.logActRe (readIn N O C (Real.log T2)) -
          G.W.Rd.logActRe (readIn N O C (Real.log TL)) := by
    rw [hwr, htimeRatio,
      Real.log_mul (ne_of_gt (mul_pos (div_pos hTR hTL) hρpos))
        (ne_of_gt (div_pos hact2 hact0)),
      Real.log_mul (ne_of_gt (div_pos hTR hTL)) hρpos.ne',
      Real.log_div hTR.ne' hTL.ne', Real.log_div hact2.ne' hact0.ne']
    simp [AnnularResidual.logActRe]
    ring
  have hwt2' := hwt2
  have htrim2' := htrim2
  have hlogw' := hlogw
  rw [hρeq] at hwt2' htrim2' hlogw'
  simp only [lyA2E, TerminalExpression.eval, lyOpLog1p]
  rw [hwt2', hwt0, hgamma, hTieR, hTieL, lyTrimLogE_eval, lyReadLogE_eval,
    htrim2', hread0]
  simp only [LyLetterData.incE]
  rw [hlogw']
  ring

end LyLetterData

/- Proof sketch. Templates: Long/LongSystem.lean (`lgInput`/`lgSystem`: tie spec `logTie`, kernel
row with the one call `lgQ` built from `G.R.admitted hthr lib`, `T0 = out - primitive`, margins
`ballM`) and the proof of `AnnularResidual.exists_addSystem` (Additive/Pending/LetterSystem.lean; its
definitions `readArgE`, `opActRe`, `opRestRe`, `opLogActRe`, `opShPowRe`, `opPow`, `addActE`, `addGamE` and
their lemmas can be copied into this file with the layer letter's readings;
graph variables at `tgB`, bounded analytic operations of reading arguments). Ties: `logTie`
(`l_L, v_L, l_R, v_R` = logs of the four chart slots). Write `κB = sgnB κ · B`,
`ρ = σ Δ (κB)⁻¹ e^{-l_L}` and `ρ' = σ Δ (κB)⁻¹ e^{-l_R}`; on the admitted set `|ρ|, |ρ'| < 1/2`
(the weight cuts and `G.Δ_cut` give `κB T_L > Cw ≥ 2Δ`, `κB T_R > Cw ≥ 2Δ`, and `0 < Δ` is `G.Δ_pos`). Graph variables (`ψB`, functions of
ties and parameters only): `l₁ = l_L + Lg(1 + ρ)`, `l₂ = l_R + Lg(1 - ρ')` with
`Lg : BoundedAnalyticOperation 1` the logarithm on `ball 1 (1/2)` (so `l₁ = log T₁`,
`l₂ = log T₂`), then `A₁`, `A₂` (the action increments `incE` written with `κB e^{l}` times
operations `actRe`, `restRe`, `logActRe` of the reading arguments at `l_L, l₁, l₂`, the log split as
in `AnnularResidual.outerE`), and `yF = opF.value(argsF)`, `yB = opB.value(argsB)` (`.analytic` of
`lgArgsRaw` written in the ties: `T = e^{l}`, `T^{c} = e^{c l}`, `u^{b} = e^{b v}`;
`T₁ = e^{l_L}(1 + ρ)`). `ψE`: the kernel arguments in the order of `layerEquiv` (rate
`σ (A₂ - A₁) / D`; amplitudes `C_j e^{a_j l_t + b_j v_L} op[shPowRe a_j](l_t) e^{κ b_j A_t}`
via `affineExponential` on the coordinates `l_t, v_L, A_t`, times `opPow a_j` of `Q / w(T_t)` on
the outer side; input `yF - κ A₁`; parameter `O`, the pure slots at the inner clock, `γ / w_in`,
`σ (A₂ - A₁) / w_in`) and the output `v_R + yB - v_L - κ A₂`. `Ext`: the pre-base conditions
as positive margins (`ballM` for the eight ball conditions, coordinate margins for `κB`, the cuts,
the order and `σ (A₂ - A₁)`); `Adm`: `layerAdmitted` margins (`R.thr`, `R.amp`, `R.inRad`,
`R.pSlack`; `pi_norm_lt_iff`). `act_ext`, `arg_id`, `out_id`: at actual points the graph
variables are the values above (`logTie_lgv`; `Real.exp_log`, `Real.log_mul`, `Real.rpow_def`),
so `ψE` evaluates to `G.kargs` and `G.output`. -/
namespace LyLetterData

private def lyRename {Dm calls : ℕ} {Qc : Fin calls → PrimitiveCall Dm}
    (f : Fin Dm → Fin Dm) : TerminalExpression Qc → TerminalExpression Qc
  | .constant c => .constant c
  | .coordinate q => .coordinate (f q)
  | .primitive q w => .primitive q w
  | .affineExponential c a =>
      .affineExponential c (fun q => ∑ t, if f t = q then a t else 0)
  | .rationalPower q a => .rationalPower (f q) a
  | .add E F => .add (lyRename f E) (lyRename f F)
  | .mul E F => .mul (lyRename f E) (lyRename f F)
  | .inv E => .inv (lyRename f E)
  | .analytic n op args => .analytic n op (fun q => lyRename f (args q))

private theorem lyRename_eval {Dm calls : ℕ} {Qc : Fin calls → PrimitiveCall Dm}
    (f : Fin Dm → Fin Dm) (hf : ∀ q t, f ((Qc q).slot t) = (Qc q).slot t)
    (E : TerminalExpression Qc) (z : Space Dm) :
    (lyRename f E).eval z = E.eval (fun q => z (f q)) := by
  induction E with
  | constant c => rfl
  | coordinate q => rfl
  | primitive q w =>
      change independentJet w (Qc q).primitive.kernel.transfer
        (fun t => z ((Qc q).slot t)) = independentJet w (Qc q).primitive.kernel.transfer
          (fun t => z (f ((Qc q).slot t)))
      simp only [hf]
  | affineExponential c a =>
      simp only [lyRename, TerminalExpression.eval]
      congr 2
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      ext t
      simp [ite_mul]
  | rationalPower q a => rfl
  | add E F hE hF => simp only [lyRename, TerminalExpression.eval, hE, hF]
  | mul E F hE hF => simp only [lyRename, TerminalExpression.eval, hE, hF]
  | inv E hE => simp only [lyRename, TerminalExpression.eval, hE]
  | analytic n op args h =>
      simp only [lyRename, TerminalExpression.eval, h]

private theorem lyRename_reg {Dm calls : ℕ} {Qc : Fin calls → PrimitiveCall Dm}
    (f : Fin Dm → Fin Dm) (hf : ∀ q t, f ((Qc q).slot t) = (Qc q).slot t)
    (E : TerminalExpression Qc) (z : Space Dm) :
    (lyRename f E).RegularAt z ↔ E.RegularAt (fun q => z (f q)) := by
  induction E with
  | constant c => rfl
  | coordinate q => rfl
  | primitive q w =>
      change (fun t => z ((Qc q).slot t)) ∈ (Qc q).primitive.kernel.domain ↔
        (fun t => z (f ((Qc q).slot t))) ∈ (Qc q).primitive.kernel.domain
      simp only [hf]
  | affineExponential c a => rfl
  | rationalPower q a => rfl
  | add E F hE hF => simp only [lyRename, TerminalExpression.RegularAt, hE, hF]
  | mul E F hE hF => simp only [lyRename, TerminalExpression.RegularAt, hE, hF]
  | inv E hE =>
      simp only [lyRename, TerminalExpression.RegularAt, hE, lyRename_eval f hf]
  | analytic n op args h =>
      simp only [lyRename, TerminalExpression.RegularAt, h, lyRename_eval f hf]

private def lySlotSub (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count) :
    Fin (tgDim L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) lyNB (lyNA G)) →
      Fin (tgDim L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) lyNB (lyNA G)) :=
  Fin.addCases (tgP L0 i j _ _ _)
    (Fin.addCases
      (fun t => ![tgCL L0 i j _ _ _ (L0.clockSlot i),
        tgCL L0 i j _ _ _ (L0.stateSlot i),
        tgCR L0 i j _ _ _ (L0.clockSlot j),
        tgCR L0 i j _ _ _ (L0.stateSlot j)] t)
      (fun t => Fin.natAdd _ (Fin.natAdd 4 t)))

private theorem lySlotSub_slot (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (q : Fin 1) (t : Fin ((lyQ G L0 i j hthr lib q).argumentCount)) :
    lySlotSub G L0 i j ((lyQ G L0 i j hthr lib q).slot t) =
      (lyQ G L0 i j hthr lib q).slot t := by
  change lySlotSub G L0 i j (lyArgIdx G L0 i j (lyNA G) t) =
    lyArgIdx G L0 i j (lyNA G) t
  simp [lySlotSub, lyArgIdx, tgS2]

private theorem lySlotSub_pt (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4)
    (v : Space lyNB) (w : Space (lyNA G + 1)) :
    (fun q => tgPt L0 i j _ lyNB (lyNA G) xp e bi bj lg v w (lySlotSub G L0 i j q)) =
      tgPt L0 i j _ lyNB (lyNA G) xp
        ![bi (L0.clockSlot i), bi (L0.stateSlot i),
          bj (L0.clockSlot j), bj (L0.stateSlot j)] bi bj lg v w := by
  funext q
  refine Fin.addCases (fun t => ?_) (fun t => ?_) q
  · simp [lySlotSub, tgPt, tgP]
  · refine Fin.addCases (fun t => ?_) (fun t => ?_) t
    · fin_cases t <;> simp [lySlotSub, tgPt, tgCL, tgCR]
    · simp [lySlotSub, tgPt]

private theorem lySlotSub_cont (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count) :
    Continuous (fun z : Space (tgDim L0 i j
      (lpDim L0 N.profiles.count N.factor.ordinaryCount) lyNB (lyNA G)) =>
        fun q => z (lySlotSub G L0 i j q)) :=
  continuous_pi (fun q => continuous_apply _)

private def lyNormPt (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4)
    (v : Space lyNB) (w : Space (lyNA G + 1)) :
    Space (tgDim L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount) lyNB (lyNA G)) :=
  let x := Fin.append xp e
  tgPt L0 i j _ lyNB (lyNA G) xp
    ![rdClockL L0 N.profiles.count N.factor.ordinaryCount i x,
      rdStateL L0 N.profiles.count N.factor.ordinaryCount i x,
      rdClockR L0 N.profiles.count N.factor.ordinaryCount j x,
      rdStateR L0 N.profiles.count N.factor.ordinaryCount j x]
    (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) x)
    (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) x)
    (tgLgv L0 i j (lyTie L0 i j) (lpι L0 N.profiles.count N.factor.ordinaryCount) x) v w

set_option maxHeartbeats 1000000 in
private theorem lyGraph_values (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr)))
    (xp : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount)) (e : Space 4)
    (hx : Fin.append xp e ∈ (G.presentation L0 i j).arguments.base) :
    let z0 := lyNormPt G L0 i j xp e 0 0
    let v : Space lyNB := fun q => (lyψB G L0 i j hthr lib q).eval z0
    let z := lyNormPt G L0 i j xp e v 0
    z ∈ lyExt G L0 i j hthr lib ∧
      (∀ q, (lyψE G L0 i j hthr lib (Fin.castAdd 1 q)).eval z =
        G.kargs L0 i j (Fin.append xp e) q) ∧
      (lyψE G L0 i j hthr lib (Fin.natAdd (lyNA G) 0)).eval z =
        G.output L0 i j (Fin.append xp e) := by
  let x := Fin.append xp e
  have hbase : x ∈ G.base L0 i j := by
    simpa [x, LyLetterData.presentation, explicitGraph] using hx
  rcases hbase.1 with ⟨hposSet, hpre⟩
  rcases hposSet.2 with ⟨hTLpos, hULpos, hTRpos, hURpos⟩
  rcases hpre with
    ⟨hden, hcutL, hcutR, horder, hreadL, hreadR, hreadT1, hreadT2,
      hargsF, hargsB, hlen⟩
  let B := rdB L0 N.profiles.count N.factor.ordinaryCount x
  let C := rdC L0 N.profiles.count N.factor.ordinaryCount x
  let O := rdO L0 N.profiles.count N.factor.ordinaryCount x
  let TL := rdClockL L0 N.profiles.count N.factor.ordinaryCount i x
  let UL := rdStateL L0 N.profiles.count N.factor.ordinaryCount i x
  let TR := rdClockR L0 N.profiles.count N.factor.ordinaryCount j x
  let UR := rdStateR L0 N.profiles.count N.factor.ordinaryCount j x
  let T1 := G.T₁ B TL
  let T2 := G.T₂ B TR
  let bi := tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) x
  let bj := tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) x
  let lg := tgLgv L0 i j (lyTie L0 i j)
    (lpι L0 N.profiles.count N.factor.ordinaryCount) x
  let es : Space 4 := ![TL, UL, TR, UR]
  let z0 := tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
    lyNB (lyNA G) xp es bi bj lg 0 0
  let ρ0 := lyRhoE G L0 i j hthr lib 0
  let ρ2 := lyRhoE G L0 i j hthr lib 2
  have hTLslot : tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount)
      x (L0.clockSlot i) = TL := rfl
  have hTRslot : tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount)
      x (L0.clockSlot j) = TR := rfl
  have hcutL' : 2 * G.Δ < (sgnB G.κ * B) * TL := by
    have := G.Δ_cut
    linarith [hcutL]
  have hcutR' : 2 * G.Δ < (sgnB G.κ * B) * TR := by
    have := G.Δ_cut
    linarith [hcutR]
  have hrho0 : ρ0.eval z0 =
      sgnB G.σ * G.Δ / ((sgnB G.κ * B) * TL) := by
    rw [lyRhoE_graph_eval G L0 i j hthr lib 0 xp es bi bj lg 0 0]
    simp [ρ0, lg, lyTie_lgv, B, rdB, x, TL, Real.exp_neg,
      Real.exp_log hTLpos]
    field_simp [ne_of_gt hden, ne_of_gt hTLpos]
  have hrho2 : ρ2.eval z0 =
      -(sgnB G.σ * G.Δ) / ((sgnB G.κ * B) * TR) := by
    rw [lyRhoE_graph_eval G L0 i j hthr lib 2 xp es bi bj lg 0 0]
    simp [ρ2, lg, lyTie_lgv, B, rdB, x, TR, Real.exp_neg,
      Real.exp_log hTRpos]
    field_simp [ne_of_gt hden, ne_of_gt hTRpos]
  have hnumabs : |sgnB G.σ * G.Δ| = G.Δ := by
    have hs : |sgnB G.σ| = 1 := by
      cases G.σ <;> norm_num [sgnB]
    rw [abs_mul, hs, abs_of_pos G.Δ_pos, one_mul]
  have hsmall0 : |ρ0.eval z0| < 1 / 2 := by
    rw [hrho0, abs_div, hnumabs, abs_of_pos (mul_pos hden hTLpos)]
    apply (div_lt_iff₀ (mul_pos hden hTLpos)).2
    nlinarith [hcutL']
  have hsmall2 : |ρ2.eval z0| < 1 / 2 := by
    rw [hrho2, abs_div, abs_neg, hnumabs, abs_of_pos (mul_pos hden hTRpos)]
    apply (div_lt_iff₀ (mul_pos hden hTRpos)).2
    nlinarith [hcutR']
  have hρ0ball : (fun _ : Fin 1 => ρ0.eval z0) ∈ ball (fun _ => 0) (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm,
      pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)]
    intro q
    fin_cases q
    simpa [Real.norm_eq_abs] using hsmall0
  have hρ2ball : (fun _ : Fin 1 => ρ2.eval z0) ∈ ball (fun _ => 0) (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm,
      pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)]
    intro q
    fin_cases q
    simpa [Real.norm_eq_abs] using hsmall2
  have hρ0plus : 0 < 1 + ρ0.eval z0 := lyRho_positive _ hρ0ball
  have hρ2plus : 0 < 1 + ρ2.eval z0 := lyRho_positive _ hρ2ball
  have hcancelL : TL * (sgnB G.σ * G.Δ / ((sgnB G.κ * B) * TL)) =
      sgnB G.σ * G.Δ / (sgnB G.κ * B) := by
    rw [← div_div]
    rw [mul_comm TL ((sgnB G.σ * G.Δ / (sgnB G.κ * B)) / TL)]
    exact div_mul_cancel₀ _ hTLpos.ne'
  have hcancelR : TR * (sgnB G.σ * G.Δ / ((sgnB G.κ * B) * TR)) =
      sgnB G.σ * G.Δ / (sgnB G.κ * B) := by
    rw [← div_div]
    rw [mul_comm TR ((sgnB G.σ * G.Δ / (sgnB G.κ * B)) / TR)]
    exact div_mul_cancel₀ _ hTRpos.ne'
  have hclock1 : TL * (1 + ρ0.eval z0) = T1 := by
    calc
      TL * (1 + ρ0.eval z0) = TL *
          (1 + sgnB G.σ * G.Δ / ((sgnB G.κ * B) * TL)) := by rw [hrho0]
      _ = TL + TL * (sgnB G.σ * G.Δ / ((sgnB G.κ * B) * TL)) := by ring
      _ = TL + sgnB G.σ * G.Δ / (sgnB G.κ * B) := by rw [hcancelL]
      _ = T1 := by simp [T1, LyLetterData.T₁]
  have hclock2 : TR * (1 + ρ2.eval z0) = T2 := by
    calc
      TR * (1 + ρ2.eval z0) = TR *
          (1 + -(sgnB G.σ * G.Δ) / ((sgnB G.κ * B) * TR)) := by rw [hrho2]
      _ = TR - TR * (sgnB G.σ * G.Δ / ((sgnB G.κ * B) * TR)) := by ring
      _ = TR - sgnB G.σ * G.Δ / (sgnB G.κ * B) := by rw [hcancelR]
      _ = T2 := by simp [T2, LyLetterData.T₂]
  have hlog1 : Real.log TL + Real.log (1 + ρ0.eval z0) = Real.log T1 := by
    rw [← Real.log_mul hTLpos.ne' hρ0plus.ne', hclock1]
  have hlog2 : Real.log TR + Real.log (1 + ρ2.eval z0) = Real.log T2 := by
    rw [← Real.log_mul hTRpos.ne' hρ2plus.ne', hclock2]
  have hBz : z0 (lyBc G L0 i j lyNB (lyNA G)) = B := by
    simp [z0, lyBc, lyP, B, rdB, x, tgPt_p]
  have hCz : ∀ m, z0 (lyCc G L0 i j lyNB (lyNA G) m) = C m := by
    intro m
    simp [z0, lyCc, lyP, C, rdC, x, tgPt_p]
  have hOz : ∀ m, z0 (lyOc G L0 i j lyNB (lyNA G) m) = O m := by
    intro m
    simp [z0, lyOc, lyP, O, rdO, x, tgPt_p]
  have hCxp (e' : Space 4) : rdC L0 N.profiles.count N.factor.ordinaryCount
      (Fin.append xp e') = C := by
    funext m
    simp [rdC, C, x]
  have hOxp (e' : Space 4) : rdO L0 N.profiles.count N.factor.ordinaryCount
      (Fin.append xp e') = O := by
    funext m
    simp [rdO, O, x]
  have hTie0 : z0 (lyT L0 i j lyNB (lyNA G) 0) = Real.log TL := by
    simp only [z0, lyT, tgPt_tie]
    have h := congrFun (lyTie_lgv L0 i j x) 0
    simpa [lg, TL] using h
  have hTie1 : z0 (lyT L0 i j lyNB (lyNA G) 1) = Real.log UL := by
    simp only [z0, lyT, tgPt_tie]
    have h := congrFun (lyTie_lgv L0 i j x) 1
    simpa [lg, UL] using h
  have hTie2 : z0 (lyT L0 i j lyNB (lyNA G) 2) = Real.log TR := by
    simp only [z0, lyT, tgPt_tie]
    have h := congrFun (lyTie_lgv L0 i j x) 2
    simpa [lg, TR] using h
  have hTie3 : z0 (lyT L0 i j lyNB (lyNA G) 3) = Real.log UR := by
    simp only [z0, lyT, tgPt_tie]
    have h := congrFun (lyTie_lgv L0 i j x) 3
    simpa [lg, UR] using h
  have hlg0 : lg 0 = Real.log TL := by
    simpa only [z0, lyT, tgPt_tie] using hTie0
  have hlg1 : lg 1 = Real.log UL := by
    simpa only [z0, lyT, tgPt_tie] using hTie1
  have hlg2 : lg 2 = Real.log TR := by
    simpa only [z0, lyT, tgPt_tie] using hTie2
  have hlg3 : lg 3 = Real.log UR := by
    simpa only [z0, lyT, tgPt_tie] using hTie3
  have hT1pos : 0 < T1 := by rw [← hclock1]; exact mul_pos hTLpos hρ0plus
  have hT2pos : 0 < T2 := by rw [← hclock2]; exact mul_pos hTRpos hρ2plus
  have hEnd : ∀ t, z0 (lyEnd L0 i j lyNB (lyNA G) t) = es t := by
    intro t
    simp [z0, lyEnd]
  have hread0 : (fun m => (lyReadE G L0 i j hthr lib 0 m).eval z0) =
      readIn N O C (Real.log TL) := by
    rw [lyReadE_eval]
    rw [hOxp, hCxp]
    simp [lg, lyTie_lgv, TL]
  have hread2 : (fun m => (lyReadE G L0 i j hthr lib 2 m).eval z0) =
      readIn N O C (Real.log TR) := by
    rw [lyReadE_eval]
    rw [hOxp, hCxp]
    simp [lg, lyTie_lgv, TR]
  have htrim1 : (fun m => (lyReadTrimE G L0 i j hthr lib 0 ρ0 m).eval z0) =
      readIn N O C (Real.log T1) := by
    rw [lyReadTrimE_eval G L0 i j hthr lib 0 ρ0 z0 hρ0ball, hTie0, hlog1]
    simp only [hOz, hCz]
  have htrim2 : (fun m => (lyReadTrimE G L0 i j hthr lib 2 ρ2 m).eval z0) =
      readIn N O C (Real.log T2) := by
    rw [lyReadTrimE_eval G L0 i j hthr lib 2 ρ2 z0 hρ2ball, hTie2, hlog2]
    simp only [hOz, hCz]
  have hact (T : ℝ) (hm : readIn N O C (Real.log T) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2)) :
      0 < G.W.Rd.actRe (readIn N O C (Real.log T)) := by
    have hb := G.W.Rd.read_analytic.1 _
      (ball_subset_ball (by linarith [G.K.ρ₁_pos]) hm)
    linarith
  have hact0 := hact TL hreadL
  have hact1 := hact T1 hreadT1
  have hact2 := hact T2 hreadT2
  have hargF : (fun q => (lyTrimArgsE G L0 i j hthr lib 0 1 ρ0 q).eval z0) =
      G.argsF L0 i x := by
    exact lyTrimArgsE_graph G L0 i j hthr lib x z0 0 1 ρ0 TL UL T1 hTLpos hTie0
      (by simpa [es] using hEnd 0) (by simpa [es] using hEnd 1) hBz hCz hOz hclock1
  have hargB : (fun q => (lyTrimArgsE G L0 i j hthr lib 2 3 ρ2 q).eval z0) =
      G.argsB L0 j x := by
    exact lyTrimArgsE_graph G L0 i j hthr lib x z0 2 3 ρ2 TR UR T2 hTRpos hTie2
      (by simpa [es] using hEnd 2) (by simpa [es] using hEnd 3) hBz hCz hOz hclock2
  have hA1 : (lyA1E G L0 i j hthr lib).eval z0 = G.inc₁ B C O TL :=
    lyA1E_graph_eval G L0 i j hthr lib z0 B C O TL T1 ρ0 hBz hTie0 hρ0ball
      hread0 htrim1 hclock1 hden hTLpos hT1pos hact0 hact1
  have hA2 : (lyA2E G L0 i j hthr lib).eval z0 = G.inc₂ B C O TL TR :=
    lyA2E_graph_eval G L0 i j hthr lib z0 B C O TL TR T2 ρ2 rfl hBz hTie0 hTie2
      hρ2ball hread0 htrim2 hclock2 hden hTLpos hTRpos hT2pos hact0 hact2
  have hW1 : (lyW1E G L0 i j hthr lib).eval z0 = G.wE B C O T1 := by
    rw [lyW1E, lyWtE_eval G L0 i j hthr lib 0 ρ0 z0 hρ0ball, hBz, hTie0, htrim1]
    simp only [LyLetterData.wE, AnnularResidual.actE]
    rw [Real.exp_log (x := TL) hTLpos, Real.exp_log hT1pos,
      mul_assoc (sgnB G.κ * B) TL, hclock1]
  have hW2 : (lyW2E G L0 i j hthr lib).eval z0 = G.wE B C O T2 := by
    rw [lyW2E, lyWtE_eval G L0 i j hthr lib 2 ρ2 z0 hρ2ball, hBz, hTie2, htrim2]
    simp only [LyLetterData.wE, AnnularResidual.actE]
    rw [Real.exp_log (x := TR) hTRpos, Real.exp_log hT2pos,
      mul_assoc (sgnB G.κ * B) TR, hclock2]
  have hGamma : (lyGammaE G L0 i j hthr lib).eval z0 = G.gE B C O TL := by
    rw [lyGammaE_eval, hBz, hTie0, hread0]
    rfl
  have hLen : (lyLenE G L0 i j hthr lib).eval z0 = G.lenE B C O TL TR := by
    simp only [lyLenE, TerminalExpression.eval, hA1, hA2, LyLetterData.lenE]
    ring
  have hInner : (lyInnerWE G L0 i j hthr lib).eval z0 = G.winE B C O TL TR := by
    cases hσ : G.σ <;> simp [lyInnerWE, LyLetterData.winE, LyLetterData.TinE, hσ, hW1, hW2, T1, T2]
  have hOuter : (lyOuterE G L0 i j hthr lib).eval z0 = G.QE B C O TL TR := by
    simp only [lyOuterE, TerminalExpression.eval, hInner, hLen, LyLetterData.QE]
  have hw1pos : 0 < G.wE B C O T1 := by
    exact mul_pos (mul_pos hden (Real.exp_pos _)) hact1
  have hw2pos : 0 < G.wE B C O T2 := by
    exact mul_pos (mul_pos hden (Real.exp_pos _)) hact2
  have hwinpos : 0 < G.winE B C O TL TR := by
    cases hσ : G.σ
    · simpa [LyLetterData.winE, LyLetterData.TinE, hσ, T2] using hw2pos
    · simpa [LyLetterData.winE, LyLetterData.TinE, hσ, T1] using hw1pos
  have houterpos : 0 < G.QE B C O TL TR := add_pos hwinpos hlen
  have hz0 : z0 ∈ lyExtB G L0 i j hthr lib := by
    simp only [lyExtB, lyExtB12, lyExtB11, lyExtB10, lyExtB9, lyExtB8, lyExtB7,
      lyExtB6, lyExtB5, lyExtB4, lyExtB3, lyExtB2, lyExtB1,
      Set.mem_inter_iff, Set.mem_setOf_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, hρ0ball⟩, hρ2ball⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · refine ⟨?_, fun t => ?_⟩
      · simpa [lyBaseScalarE, TerminalExpression.eval, hBz] using hden
      · rw [hEnd]
        fin_cases t <;> assumption
    · rw [hread0]; exact hreadL
    · rw [hread2]; exact hreadR
    · rw [htrim1]; exact hreadT1
    · rw [htrim2]; exact hreadT2
    · rw [hargF]; exact hargsF
    · rw [hargB]; exact hargsB
    · rw [hW1]; exact hw1pos
    · rw [hW2]; exact hw2pos
    · rw [hLen]; exact hlen
    · rw [hOuter]; exact houterpos
  let v : Space lyNB := fun q => (lyψB G L0 i j hthr lib q).eval z0
  let z := tgPt L0 i j (lpDim L0 N.profiles.count N.factor.ordinaryCount)
    lyNB (lyNA G) xp es bi bj lg v 0
  have hv0 : v 0 = ρ0.eval z0 := rfl
  have hv1 : v 1 = ρ2.eval z0 := rfl
  have hv2 : v 2 = G.inc₁ B C O TL := hA1
  have hv3 : v 3 = G.inc₂ B C O TL TR := hA2
  have hv9 : v 9 = G.QE B C O TL TR / G.wE B C O T1 := by
    change (lyRatio1E G L0 i j hthr lib).eval z0 = _
    simp only [lyRatio1E, TerminalExpression.eval, hOuter, hW1, div_eq_mul_inv]
  have hv10 : v 10 = G.QE B C O TL TR / G.wE B C O T2 := by
    change (lyRatio2E G L0 i j hthr lib).eval z0 = _
    simp only [lyRatio2E, TerminalExpression.eval, hOuter, hW2, div_eq_mul_inv]
  have hv11 : v 11 = G.gE B C O TL / G.winE B C O TL TR := by
    change (lyDeltaRatioE G L0 i j hthr lib).eval z0 = _
    simp only [lyDeltaRatioE, TerminalExpression.eval, hGamma, hInner, div_eq_mul_inv]
  have hv12 : v 12 = G.lenE B C O TL TR / G.winE B C O TL TR := by
    change (lyLenRatioE G L0 i j hthr lib).eval z0 = _
    simp only [lyLenRatioE, TerminalExpression.eval, hLen, hInner, div_eq_mul_inv]
  have hv13 : v 13 = G.opF.value (G.argsF L0 i x) := by
    change (lyTrimOpFE G L0 i j hthr lib).eval z0 = _
    exact congrArg G.opF.value hargF
  have hv14 : v 14 = G.opB.value (G.argsB L0 j x) := by
    change (lyTrimOpBE G L0 i j hthr lib).eval z0 = _
    exact congrArg G.opB.value hargB
  have hv9pos : 0 < v 9 := by rw [hv9]; exact div_pos houterpos hw1pos
  have hv10pos : 0 < v 10 := by rw [hv10]; exact div_pos houterpos hw2pos
  have hCzz (m) : z (lyCc G L0 i j lyNB (lyNA G) m) = C m := by
    simpa only [z, z0, lyCc, tgPt_p] using hCz m
  have hOzz (m) : z (lyOc G L0 i j lyNB (lyNA G) m) = O m := by
    simpa only [z, z0, lyOc, tgPt_p] using hOz m
  have hρ0z : (fun _ : Fin 1 =>
      (TerminalExpression.coordinate (lyB L0 i j (lyNA G) 0) :
        TerminalExpression (lyP0 G L0 i j hthr lib)).eval z) ∈ ball (fun _ => 0) (1 / 2) := by
    simpa only [TerminalExpression.eval, z, lyB, tgPt_b, hv0] using hρ0ball
  have hρ2z : (fun _ : Fin 1 =>
      (TerminalExpression.coordinate (lyB L0 i j (lyNA G) 1) :
        TerminalExpression (lyP0 G L0 i j hthr lib)).eval z) ∈ ball (fun _ => 0) (1 / 2) := by
    simpa only [TerminalExpression.eval, z, lyB, tgPt_b, hv1] using hρ2ball
  have htrim1z : (fun m => (lyReadTrimE G L0 i j hthr lib 0
      (.coordinate (lyB L0 i j (lyNA G) 0)) m).eval z) =
      readIn N O C (Real.log T1) := by
    rw [lyReadTrimE_eval G L0 i j hthr lib 0 _ z hρ0z]
    simp only [hOzz, hCzz, z, lyT, lyB, tgPt_tie, tgPt_b, TerminalExpression.eval]
    change readIn N O C (lg 0 + Real.log (1 + v 0)) = _
    rw [hv0, hlg0, hlog1]
  have htrim2z : (fun m => (lyReadTrimE G L0 i j hthr lib 2
      (.coordinate (lyB L0 i j (lyNA G) 1)) m).eval z) =
      readIn N O C (Real.log T2) := by
    rw [lyReadTrimE_eval G L0 i j hthr lib 2 _ z hρ2z]
    simp only [hOzz, hCzz, z, lyT, lyB, tgPt_tie, tgPt_b, TerminalExpression.eval]
    change readIn N O C (lg 2 + Real.log (1 + v 1)) = _
    rw [hv1, hlg2, hlog2]
  have hzB : z ∈ lyExtB G L0 i j hthr lib :=
    lyExtB_w_inv G L0 i j hthr lib xp es bi bj lg 0 v 0 0 hz0
  have hz : z ∈ lyExt G L0 i j hthr lib := by
    simp only [lyExt, lyExtG4, lyExtG3, lyExtG2, lyExtG1, lyExtG0,
      Set.mem_inter_iff, Set.mem_setOf_eq]
    refine ⟨⟨⟨⟨⟨hzB, hρ0z⟩, hρ2z⟩, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [htrim1z]; exact hreadT1
    · rw [htrim2z]; exact hreadT2
    · simpa only [z, lyB, tgPt_b] using hv9pos
    · simpa only [z, lyB, tgPt_b] using hv10pos
  have hslot1 (m : Fin N.profiles.count) :
      (lySlot1E G L0 i j hthr lib m).eval z =
        G.W.Rd.slotE C O (Real.log T1) (Real.log UL) m := by
    simp only [lySlot1E, TerminalExpression.eval, lyOpSh, lyOpPow, lySupp2_sum,
      zero_add, htrim1z]
    rw [hCzz m]
    simp only [z, lyT, lyB, tgPt_tie, tgPt_b]
    change C m * (Real.exp ((N.profiles.clockPower m : ℝ) * lg 0 +
        (N.profiles.statePower m : ℝ) * lg 1) *
      ((1 + v 0) ^ (N.profiles.clockPower m : ℝ) *
        G.W.Rd.shPowRe (N.profiles.clockPower m) (readIn N O C (Real.log T1)))) = _
    rw [hv0, hlg0,
      hlg1, Real.rpow_def_of_pos hρ0plus]
    unfold AnnularResidual.slotE
    rw [mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add]
    congr 2
    rw [← hlog1]
    congr 1
    ring
  have hslot2 (m : Fin N.profiles.count) :
      (lySlot2E G L0 i j hthr lib m).eval z =
        G.W.Rd.slotE C O (Real.log T2) (Real.log UL) m := by
    simp only [lySlot2E, TerminalExpression.eval, lyOpSh, lyOpPow, lySupp2_sum,
      zero_add, htrim2z]
    rw [hCzz m]
    simp only [z, lyT, lyB, tgPt_tie, tgPt_b]
    change C m * (Real.exp ((N.profiles.clockPower m : ℝ) * lg 2 +
        (N.profiles.statePower m : ℝ) * lg 1) *
      ((1 + v 1) ^ (N.profiles.clockPower m : ℝ) *
        G.W.Rd.shPowRe (N.profiles.clockPower m) (readIn N O C (Real.log T2)))) = _
    rw [hv1, hlg2,
      hlg1, Real.rpow_def_of_pos hρ2plus]
    unfold AnnularResidual.slotE
    rw [mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add]
    congr 2
    rw [← hlog2]
    congr 1
    ring
  have hleft (m : Fin G.spec.left.count) :
      (lyLeftArgE G L0 i j hthr lib m).eval z = G.leftE B C O TL UL TR m := by
    change Fin N.profiles.count at m
    have hm : Fin.cast (lySpecLeftCount G) m = m := by ext; rfl
    simp only [lyLeftArgE, hm]
    by_cases hs : leftSide (sgnB G.κ * sgnB G.σ) N.profiles.statePower m
    · simp only [LyLetterData.leftE, hs, ↓reduceIte]
      cases hσ : G.σ <;>
        simp only [hσ, Bool.false_eq_true, ↓reduceIte, TerminalExpression.eval,
          hslot1, supp1_sum, zero_add, lyB, z, tgPt_b, hv2, hv9,
          LyLetterData.leftE, hs, T1, mul_one]
      all_goals ring
    · simp only [hs, ↓reduceIte, TerminalExpression.eval, LyLetterData.leftE]
  have hright (m : Fin G.spec.right.count) :
      (lyRightArgE G L0 i j hthr lib m).eval z = G.rightE B C O TL UL TR m := by
    change Fin N.profiles.count at m
    have hm : Fin.cast (lySpecRightCount G) m = m := by ext; rfl
    simp only [lyRightArgE, hm]
    by_cases hs : rightSide (sgnB G.κ * sgnB G.σ) N.profiles.statePower m
    · simp only [LyLetterData.rightE, hs, ↓reduceIte]
      cases hσ : G.σ <;>
        simp only [hσ, Bool.false_eq_true, ↓reduceIte, TerminalExpression.eval,
          hslot2, supp1_sum, zero_add, lyB, z, tgPt_b, hv3, hv10,
          LyLetterData.rightE, hs, T2, mul_one]
      all_goals ring
    · simp only [hs, ↓reduceIte, TerminalExpression.eval, LyLetterData.rightE]
  have hpure (m : Fin N.profiles.count) :
      (lyPureArgE G L0 i j hthr lib m).eval z =
        (if N.profiles.statePower m = 0 then
          G.W.Rd.slotE C O (Real.log (G.TinE B TL TR)) (Real.log UL) m else 0) := by
    by_cases hs : N.profiles.statePower m = 0
    · cases hσ : G.σ <;> simp only [lyPureArgE, hs, hσ, ↓reduceIte, Bool.false_eq_true,
        hslot1, hslot2, LyLetterData.TinE, T1, T2]
    · simp only [lyPureArgE, hs, ↓reduceIte, TerminalExpression.eval]
  have hord (m : Fin G.spec.ordinaryDimension) :
      (lyOrdArgE G L0 i j hthr lib m).eval z = G.paramE B C O TL UL TR m := by
    change (lyOrdArgRaw G L0 i j hthr lib m).eval z = _
    refine Fin.addCases (fun q => ?_) (fun q => ?_) m
    · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · simp only [lyOrdArgRaw, Fin.append_left, lyOc, TerminalExpression.eval, z, tgPt_p]
        simp [LyLetterData.paramE, mkArg, O, rdO, x]
      · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
        · simp only [lyOrdArgRaw, Fin.append_left, Fin.append_right, hpure,
            LyLetterData.paramE, mkArg, Fin.snoc_eq_append]
        · simp only [lyOrdArgRaw, Fin.append_left, Fin.append_right, TerminalExpression.eval,
            lyB, z, tgPt_b, hv11, LyLetterData.paramE, mkArg, Fin.snoc_eq_append]
          fin_cases q
          rfl
    · simp only [lyOrdArgRaw, Fin.append_right, TerminalExpression.eval, lyB, z,
        tgPt_b, hv12, LyLetterData.paramE, mkArg, Fin.append_right]
  have hkargs : G.kargs L0 i j x = Fin.append
      (fun _ : Fin 1 => G.lenE B C O TL TR / G.D)
      (Fin.append (fun m : Fin G.spec.left.count => G.leftE B C O TL UL TR m)
        (Fin.append (fun m : Fin G.spec.right.count => G.rightE B C O TL UL TR m)
          (Fin.append (fun _ : Fin 1 => G.zinE B C O TL (G.opF.value (G.argsF L0 i x)))
            (fun m : Fin G.spec.ordinaryDimension => G.paramE B C O TL UL TR m)))) := rfl
  change z ∈ lyExt G L0 i j hthr lib ∧ _
  refine ⟨hz, ?_, ?_⟩
  · intro q
    simp only [lyψE, Fin.append_left]
    change (lyKargE G L0 i j hthr lib q).eval z = G.kargs L0 i j x q
    rw [hkargs]
    refine Fin.addCases (fun q => ?_) (fun q => ?_) q
    · fin_cases q
      simp only [lyKargE, TerminalExpression.eval, Fin.append_left, lyB, z, tgPt_b,
        hv2, hv3]
      change (sgnB G.σ / G.D) * (G.inc₂ B C O TL TR + -1 * G.inc₁ B C O TL) =
        G.lenE B C O TL TR / G.D
      unfold LyLetterData.lenE
      ring
    · refine Fin.addCases (fun m => ?_) (fun q => ?_) q
      · simp only [lyKargE, Fin.append_left, Fin.append_right, hleft]
      · refine Fin.addCases (fun m => ?_) (fun q => ?_) q
        · simp only [lyKargE, Fin.append_left, Fin.append_right, hright]
        · refine Fin.addCases (fun q => ?_) (fun m => ?_) q
          · fin_cases q
            simp only [lyKargE, TerminalExpression.eval, Fin.append_left, Fin.append_right,
              lyB, z, tgPt_b, hv13, hv2]
            change G.opF.value (G.argsF L0 i x) + -sgnB G.κ * G.inc₁ B C O TL =
              G.zinE B C O TL (G.opF.value (G.argsF L0 i x))
            unfold LyLetterData.zinE
            ring
          · simp only [lyKargE, Fin.append_left, Fin.append_right, hord]
  · simp only [lyψE, Fin.append_right]
    change (lyOutE G L0 i j hthr lib).eval z = G.output L0 i j x
    simp only [lyOutE, TerminalExpression.eval, lyT, lyB, z, tgPt_tie, tgPt_b,
      hv14, hv3]
    rw [hlg3, hlg1]
    change Real.log UR + G.opB.value (G.argsB L0 j x) +
        (-1 * Real.log UL + -sgnB G.κ * G.inc₂ B C O TL TR) =
      G.outRaw B C O TL UL TR UR (G.opB.value (G.argsB L0 j x))
    unfold LyLetterData.outRaw
    ring

end LyLetterData

/-- Every residual layer letter has a finite expression system. -/
theorem LyLetterData.exists_lySystem (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (hthr : 0 < G.R.thr) (lib : RetestablePrimitiveLibrary (.layer G.spec (G.R.certificate hthr))) :
    Nonempty (TerminalLetterSystem (G.presentation L0 i j)) := by
  let f := lySlotSub G L0 i j
  let R := fun z : Space (lyDA G L0 i j hthr lib) => fun q => z (f q)
  let E := lyRename (Qc := lyP0 G L0 i j hthr lib) f
  have hf : ∀ q t, f ((lyQ G L0 i j hthr lib q).slot t) =
      (lyQ G L0 i j hthr lib q).slot t := lySlotSub_slot G L0 i j hthr lib
  have heval (F : TerminalExpression (lyP0 G L0 i j hthr lib)) (z) :
      (E F).eval z = F.eval (R z) := lyRename_eval f hf F z
  have hreg (F : TerminalExpression (lyP0 G L0 i j hthr lib)) (z) :
      (E F).RegularAt z ↔ F.RegularAt (R z) := lyRename_reg f hf F z
  have hpt (xp e bi bj lg v w) :
      R (tgPt L0 i j _ lyNB (lyNA G) xp e bi bj lg v w) =
      tgPt L0 i j _ lyNB (lyNA G) xp
        ![bi (L0.clockSlot i), bi (L0.stateSlot i),
          bj (L0.clockSlot j), bj (L0.stateSlot j)] bi bj lg v w :=
    lySlotSub_pt G L0 i j xp e bi bj lg v w
  have hactual (xp e v w) :
      R (tgPt L0 i j _ lyNB (lyNA G) xp e
        (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
        (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
        (tgLgv L0 i j (lyTie L0 i j) (lpι L0 N.profiles.count N.factor.ordinaryCount)
          (Fin.append xp e)) v w) = lyNormPt G L0 i j xp e v w := by
    rw [hpt]
    rfl
  have hv (xp e) :
      (fun q => (E (lyψB G L0 i j hthr lib q)).eval
        (tgPt L0 i j _ lyNB (lyNA G) xp e
          (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
          (tgLgv L0 i j (lyTie L0 i j) (lpι L0 N.profiles.count N.factor.ordinaryCount)
            (Fin.append xp e)) 0 0)) =
      (fun q => (lyψB G L0 i j hthr lib q).eval (lyNormPt G L0 i j xp e 0 0)) := by
    funext q
    rw [heval, hactual]
  let I : TGInput L0 i j (lyTie L0 i j) lyNB (lyNA G)
      (lpι L0 N.profiles.count N.factor.ordinaryCount) (G.presentation L0 i j) := {
    cc := 1,
    Qc := lyQ G L0 i j hthr lib,
    ExtB := R ⁻¹' lyExtB G L0 i j hthr lib,
    ExtB_open := (lyExtB_open G L0 i j hthr lib).preimage (lySlotSub_cont G L0 i j),
    Ext := R ⁻¹' lyExt G L0 i j hthr lib,
    Ext_open := (lyExt_open G L0 i j hthr lib).preimage (lySlotSub_cont G L0 i j),
    Ext_sub := fun z hz => (lyExtG4_unpack G L0 i j hthr lib (R z) hz).1,
    ψB := fun q => E (lyψB G L0 i j hthr lib q),
    ψE := fun q => E (lyψE G L0 i j hthr lib q),
    ψB_reg := fun z hz q => (hreg _ z).mpr (lyψB_reg G L0 i j hthr lib (R z) hz q),
    ψ_reg := fun z hz q => (hreg _ z).mpr (lyψE_reg G L0 i j hthr lib (R z) hz q),
    ψB_inv := fun xp e bi bj lg v w v' w' q => by
      rw [heval, heval, hpt, hpt]
      exact lyψB_w_inv G L0 i j hthr lib xp _ bi bj lg v v' w w' q,
    ψ_inv := fun xp e bi bj lg v w w' q => by
      rw [heval, heval, hpt, hpt]
      exact lyψE_w_inv G L0 i j hthr lib xp _ bi bj lg v w w' q,
    ExtB_inv := fun xp e bi bj lg v w v' w' hz => by
      change R _ ∈ lyExtB G L0 i j hthr lib at hz ⊢
      rw [hpt] at hz ⊢
      exact lyExtB_w_inv G L0 i j hthr lib xp _ bi bj lg v v' w w' hz,
    Ext_inv := fun xp e bi bj lg v w w' hz => by
      change R _ ∈ lyExt G L0 i j hthr lib at hz ⊢
      rw [hpt] at hz ⊢
      exact lyExt_w_inv G L0 i j hthr lib xp _ bi bj lg v w w' hz,
    Adm := lyAdm G L0 i j hthr lib,
    Adm_open := lyAdm_open G L0 i j hthr lib,
    T0 := lyT0 G L0 i j hthr lib,
    T0_reg := fun z _ hadm =>
      ⟨trivial, ⟨trivial, (lyAdm_iff G L0 i j hthr lib z).mp hadm⟩⟩,
    T0_eval := fun xp e bi bj lg v w _ _ =>
      lyT0_eval G L0 i j hthr lib xp e bi bj lg v w,
    kernel_adm := lyKernel_adm G L0 i j hthr lib,
    mCount := Fintype.card (LyLetterData.lyMI N.profiles.count N.factor.ordinaryCount),
    m := fun q => E (lyM G L0 i j hthr lib
      ((Fintype.equivFin (LyLetterData.lyMI N.profiles.count N.factor.ordinaryCount)).symm q)),
    m_reg := fun z hz q => (hreg _ z).mpr (lyM_reg G L0 i j hthr lib (R z) hz _),
    m_pos := fun z hz q => by
      rw [heval]
      exact lyM_pos G L0 i j hthr lib (R z) hz _,
    complete := fun zs b hmem hlim hm => by
      apply lyExt_complete G L0 i j hthr lib (fun n => R (zs n)) (R b) hmem
        (((lySlotSub_cont G L0 i j).tendsto b).comp hlim)
      intro q
      obtain ⟨c, hcpos, hc⟩ := hm
        (Fintype.equivFin (LyLetterData.lyMI N.profiles.count N.factor.ordinaryCount) q)
      refine ⟨c, hcpos, fun n => ?_⟩
      simpa only [heval, Equiv.symm_apply_apply] using hc n,
    aCount := Fintype.card (LRoomIdx G.spec),
    am := fun q => lroomM (Qc := lyP0 G L0 i j hthr lib)
      (lyArgIdx G L0 i j (lyNA G)) G.R ((Fintype.equivFin (LRoomIdx G.spec)).symm q),
    am_reg := fun z hz q => lyAM_reg G L0 i j hthr lib z _,
    am_pos := fun z hz q => lyAM_pos G L0 i j hthr lib z hz _,
    am_complete := fun zs b hmem hlim hm => by
      apply lyAdm_complete G L0 i j hthr lib zs b hmem hlim
      intro q
      obtain ⟨c, hcpos, hc⟩ := hm (Fintype.equivFin (LRoomIdx G.spec) q)
      exact ⟨c, hcpos, fun n => by simpa using hc n⟩,
    base_charts := lyBaseCharts G L0 i j,
    act_ext := fun xp e hx => by
      change R _ ∈ lyExt G L0 i j hthr lib
      rw [hactual, hv]
      exact (lyGraph_values G L0 i j hthr lib xp e hx).1,
    act_adm := fun xp e hx => by
      rw [lyAdm_iff]
      have ha := (lyGraph_values G L0 i j hthr lib xp e hx).2.1
      have hid : (fun q => (E (lyψE G L0 i j hthr lib (Fin.castAdd 1 q))).eval
          (tgPt L0 i j _ lyNB (lyNA G) xp e
            (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
            (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
            (tgLgv L0 i j (lyTie L0 i j) (lpι L0 N.profiles.count N.factor.ordinaryCount)
              (Fin.append xp e))
            (fun t => (E (lyψB G L0 i j hthr lib t)).eval
              (tgPt L0 i j _ lyNB (lyNA G) xp e
                (tgBI L0 i (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
                (tgBJ L0 j (lpι L0 N.profiles.count N.factor.ordinaryCount) (Fin.append xp e))
                (tgLgv L0 i j (lyTie L0 i j) (lpι L0 N.profiles.count N.factor.ordinaryCount)
                  (Fin.append xp e)) 0 0)) 0)) = G.kargs L0 i j (Fin.append xp e) := by
        funext q
        rw [heval, hactual, hv]
        exact ha q
      simp only [lyArgIdx, tgPt_s2]
      rw [hid]
      exact (show Fin.append xp e ∈ G.base L0 i j from hx).2,
    arg_id := fun xp e hx q => by
      rw [heval, hactual, hv]
      exact (lyGraph_values G L0 i j hthr lib xp e hx).2.1 q,
    out_id := fun xp e hx => by
      rw [heval, hactual, hv]
      exact (lyGraph_values G L0 i j hthr lib xp e hx).2.2
  }
  exact ⟨tgSystem L0 i j (lyTie L0 i j) lyNB (lyNA G)
    (lpι L0 N.profiles.count N.factor.ordinaryCount) I⟩

end Hilbert16.PowerAnnuli
