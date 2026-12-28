import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Additive.Pending.ReadAnalytic
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.Large.LargePresentation
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.LetterData
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-!
# Residual layer letters: `lyLetter_analytic`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB rdB rdC rdO rdClockL rdStateL rdClockR rdStateR lpDim ClockPar)
open Hilbert16.BoxKernels (rdB_analytic rdC_analytic rdO_analytic rdClockL_analytic
  rdStateL_analytic rdClockR_analytic rdStateR_analytic)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε}

/-! ### Elementary analyticity of the readings -/

private theorem rpow_analyticAt_of_pos {t : ℝ} (ht : 0 < t) (q : ℝ) :
    AnalyticAt ℝ (fun x => Real.rpow x q) t := by
  have ha : AnalyticAt ℝ (fun x => Real.exp (Real.log x * q)) t :=
    analyticAt_rexp.comp ((analyticAt_log ht).mul analyticAt_const)
  apply ha.congr
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact (Real.rpow_def_of_pos hx q).symm

private theorem ball_half_subset_ball {α : Type*} [PseudoMetricSpace α] (c : α) {r : ℝ} :
    ball c (r / 2) ⊆ ball c r := by
  intro y hy
  rw [mem_ball] at hy ⊢
  linarith [dist_nonneg (x := y) (y := c)]

private theorem log_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x : X} (hf : AnalyticAt ℝ f x) (hpos : 0 < f x) :
    AnalyticAt ℝ (fun y => Real.log (f y)) x :=
  AnalyticAt.comp (g := Real.log) (f := f) (analyticAt_log hpos) hf

private theorem readIn_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : X → Space N.factor.ordinaryCount} {Cf : X → Space N.profiles.count}
    {lg : X → ℝ} {x : X}
    (hO : ∀ l, AnalyticAt ℝ (fun y => O y l) x)
    (hC : ∀ j, AnalyticAt ℝ (fun y => Cf y j) x) (hlg : AnalyticAt ℝ lg x) :
    AnalyticAt ℝ (fun y => readIn N (O y) (Cf y) (lg y)) x := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun l => ?_) (fun j' => ?_) idx
  · simp only [readIn, Fin.append_left]
    exact hO l
  · simp only [readIn, Fin.append_right, pureY]
    split_ifs
    · exact (hC j').mul (analyticAt_rexp.comp (analyticAt_const.mul hlg))
    · exact analyticAt_const

private theorem actE_analytic {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : X → ℝ} {Cf : X → Space N.profiles.count} {O : X → Space N.factor.ordinaryCount}
    {lg : X → ℝ} {x : X}
    (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun y => Cf y j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun y => O y l) x) (hlg : AnalyticAt ℝ lg x)
    (hmem : readIn N (O x) (Cf x) (lg x) ∈ ball (readCenter ω₀) ρ₁) :
    AnalyticAt ℝ (fun y => Rd.actE κ (B y) (Cf y) (O y) (lg y)) x := by
  have h1 : AnalyticAt ℝ (fun y => κ * B y) x := analyticAt_const.mul hB
  have h2 : AnalyticAt ℝ (fun y => Real.exp (lg y)) x := analyticAt_rexp.comp hlg
  have h3 : AnalyticAt ℝ (fun y => Rd.actRe (readIn N (O y) (Cf y) (lg y))) x :=
    AnalyticAt.comp (g := Rd.actRe) (Rd.read_analytic.2.1 _ hmem) (readIn_analytic hO hC hlg)
  exact (h1.mul h2).mul h3

private theorem gamE_analytic {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : X → ℝ} {Cf : X → Space N.profiles.count} {O : X → Space N.factor.ordinaryCount}
    {lg : X → ℝ} {x : X}
    (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun y => Cf y j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun y => O y l) x) (hlg : AnalyticAt ℝ lg x)
    (hmem : readIn N (O x) (Cf x) (lg x) ∈ ball (readCenter ω₀) ρ₁) :
    AnalyticAt ℝ (fun y => Rd.gamE κ (B y) (Cf y) (O y) (lg y)) x := by
  have h1 : AnalyticAt ℝ (fun y => κ * B y) x := analyticAt_const.mul hB
  have h2 : AnalyticAt ℝ (fun y => Real.exp (lg y)) x := analyticAt_rexp.comp hlg
  have h3 : AnalyticAt ℝ (fun y => Rd.restRe (readIn N (O y) (Cf y) (lg y))) x :=
    AnalyticAt.comp (g := Rd.restRe) (Rd.read_analytic.2.2.1 _ hmem) (readIn_analytic hO hC hlg)
  exact (h1.mul h2).mul h3

private theorem slotE_analytic {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Cf : X → Space N.profiles.count} {O : X → Space N.factor.ordinaryCount}
    {lg lv : X → ℝ} {x : X}
    (hC : ∀ j, AnalyticAt ℝ (fun y => Cf y j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun y => O y l) x)
    (hlg : AnalyticAt ℝ lg x) (hlv : AnalyticAt ℝ lv x)
    (hmem : readIn N (O x) (Cf x) (lg x) ∈ ball (readCenter ω₀) ρ₁) (j' : Fin N.profiles.count) :
    AnalyticAt ℝ (fun y => Rd.slotE (Cf y) (O y) (lg y) (lv y) j') x := by
  have h1 : AnalyticAt ℝ (fun y => Cf y j') x := hC j'
  have h2 : AnalyticAt ℝ (fun y => Real.exp ((N.profiles.clockPower j' : ℝ) * lg y +
      (N.profiles.statePower j' : ℝ) * lv y)) x :=
    analyticAt_rexp.comp ((analyticAt_const.mul hlg).add (analyticAt_const.mul hlv))
  have h3 : AnalyticAt ℝ (fun y => Rd.shPowRe (N.profiles.clockPower j')
      (readIn N (O y) (Cf y) (lg y))) x :=
    AnalyticAt.comp (g := Rd.shPowRe (N.profiles.clockPower j'))
      (Rd.read_analytic.2.2.2.2 (N.profiles.clockPower j') _ hmem) (readIn_analytic hO hC hlg)
  exact (h1.mul h2).mul h3

private theorem actE_pos {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
    (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) {κ B lg : ℝ}
    {Cf : Space N.profiles.count} {O : Space N.factor.ordinaryCount}
    (hB : 0 < κ * B)
    (hmem : readIn N O Cf lg ∈ ball (readCenter ω₀) ρ₁) :
    0 < Rd.actE κ B Cf O lg := by
  have h1 : 0 < Rd.actRe (readIn N O Cf lg) := by
    have := Rd.read_analytic.1 _ hmem
    linarith
  show 0 < κ * B * Real.exp lg * Rd.actRe (readIn N O Cf lg)
  exact mul_pos (mul_pos hB (Real.exp_pos lg)) h1

private theorem wE_pos (G : LyLetterData N) {B : ℝ} {Cf : Space N.profiles.count}
    {O : Space N.factor.ordinaryCount} {T : ℝ}
    (hB : 0 < sgnB G.κ * B)
    (hmem : readIn N O Cf (Real.log T) ∈ ball (readCenter G.ω₀) G.K.ρ₁) :
    0 < G.wE B Cf O T :=
  actE_pos G.W.Rd hB hmem

private theorem wE_analytic (G : LyLetterData N)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : X → ℝ} {Cf : X → Space N.profiles.count} {O : X → Space N.factor.ordinaryCount}
    {T : X → ℝ} {x : X}
    (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun y => Cf y j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun y => O y l) x)
    (hT : AnalyticAt ℝ T x) (hTpos : 0 < T x)
    (hmem : readIn N (O x) (Cf x) (Real.log (T x)) ∈ ball (readCenter G.ω₀) G.K.ρ₁) :
    AnalyticAt ℝ (fun y => G.wE (B y) (Cf y) (O y) (T y)) x :=
  actE_analytic G.W.Rd (sgnB G.κ) hB hC hO (log_analytic hT hTpos) hmem

private theorem gE_analytic (G : LyLetterData N)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : X → ℝ} {Cf : X → Space N.profiles.count} {O : X → Space N.factor.ordinaryCount}
    {T : X → ℝ} {x : X}
    (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun y => Cf y j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun y => O y l) x)
    (hT : AnalyticAt ℝ T x) (hTpos : 0 < T x)
    (hmem : readIn N (O x) (Cf x) (Real.log (T x)) ∈ ball (readCenter G.ω₀) G.K.ρ₁) :
    AnalyticAt ℝ (fun y => G.gE (B y) (Cf y) (O y) (T y)) x :=
  gamE_analytic G.W.Rd (sgnB G.κ) hB hC hO (log_analytic hT hTpos) hmem

private theorem incE_analytic (G : LyLetterData N)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : X → ℝ} {Cf : X → Space N.profiles.count} {O : X → Space N.factor.ordinaryCount}
    {TL T : X → ℝ} {x : X}
    (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun y => Cf y j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun y => O y l) x)
    (hTL : AnalyticAt ℝ TL x) (hT : AnalyticAt ℝ T x)
    (hBpos : 0 < sgnB G.κ * B x)
    (hTLpos : 0 < TL x) (hTpos : 0 < T x)
    (hmemL : readIn N (O x) (Cf x) (Real.log (TL x)) ∈ ball (readCenter G.ω₀) G.K.ρ₁)
    (hmemT : readIn N (O x) (Cf x) (Real.log (T x)) ∈ ball (readCenter G.ω₀) G.K.ρ₁) :
    AnalyticAt ℝ (fun y => G.incE (B y) (Cf y) (O y) (TL y) (T y)) x := by
  have hwT : AnalyticAt ℝ (fun y => G.wE (B y) (Cf y) (O y) (T y)) x :=
    wE_analytic G hB hC hO hT hTpos hmemT
  have hwL : AnalyticAt ℝ (fun y => G.wE (B y) (Cf y) (O y) (TL y)) x :=
    wE_analytic G hB hC hO hTL hTLpos hmemL
  have hgL : AnalyticAt ℝ (fun y => G.gE (B y) (Cf y) (O y) (TL y)) x :=
    gE_analytic G hB hC hO hTL hTLpos hmemL
  have hwTpos : 0 < G.wE (B x) (Cf x) (O x) (T x) := wE_pos G hBpos hmemT
  have hwLpos : 0 < G.wE (B x) (Cf x) (O x) (TL x) := wE_pos G hBpos hmemL
  have hratio : AnalyticAt ℝ
      (fun y => G.wE (B y) (Cf y) (O y) (T y) / G.wE (B y) (Cf y) (O y) (TL y)) x :=
    hwT.div hwL (ne_of_gt hwLpos)
  have hlog : AnalyticAt ℝ
      (fun y => Real.log (G.wE (B y) (Cf y) (O y) (T y) / G.wE (B y) (Cf y) (O y) (TL y))) x := by
    exact log_analytic hratio (div_pos hwTpos hwLpos)
  exact (hwT.sub hwL).add (hgL.mul hlog)

private theorem trimClock_analytic (G : LyLetterData N)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B TL : X → ℝ} {x : X}
    (hB : AnalyticAt ℝ B x) (hTL : AnalyticAt ℝ TL x) (hBne : sgnB G.κ * B x ≠ 0) :
    AnalyticAt ℝ (fun y => G.T₁ (B y) (TL y)) x := by
  show AnalyticAt ℝ (fun y => TL y + sgnB G.σ * G.Δ / (sgnB G.κ * B y)) x
  exact hTL.add (analyticAt_const.div (analyticAt_const.mul hB) hBne)

private theorem trimClock₂_analytic (G : LyLetterData N)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B TR : X → ℝ} {x : X}
    (hB : AnalyticAt ℝ B x) (hTR : AnalyticAt ℝ TR x) (hBne : sgnB G.κ * B x ≠ 0) :
    AnalyticAt ℝ (fun y => G.T₂ (B y) (TR y)) x := by
  show AnalyticAt ℝ (fun y => TR y - sgnB G.σ * G.Δ / (sgnB G.κ * B y)) x
  exact hTR.sub (analyticAt_const.div (analyticAt_const.mul hB) hBne)

/-- The two trim clocks are positive when the weight is positive, both ends
are positive and the action increases along the orientation. -/
private theorem trimClocks_pos {s c B TL TR Δ : ℝ} (hs : s = 1 ∨ s = -1)
    (hc : c = 1 ∨ c = -1) (hB : 0 < c * B) (hΔ : 0 < Δ) (hL : 0 < TL) (hR : 0 < TR)
    (hord : 2 * Δ < s * (c * B) * (TR - TL)) :
    0 < TL + s * Δ / (c * B) ∧ 0 < TR - s * Δ / (c * B) := by
  have hp : 0 < c * B := hB
  have hdiv : 0 < Δ / (c * B) := div_pos hΔ hp
  rcases hs with rfl | rfl
  · rw [one_mul] at hord ⊢
    have h1 : Δ / (c * B) < TR - TL := by
      rw [div_lt_iff₀ hp]; linarith
    constructor <;> linarith
  · rw [neg_one_mul] at hord ⊢
    have h2 : Δ / (c * B) < TL - TR := by
      rw [div_lt_iff₀ hp]; linarith
    have e1 : TL + -Δ / (c * B) = TL - Δ / (c * B) := by ring
    have e2 : TR - -Δ / (c * B) = TR + Δ / (c * B) := by ring
    rw [e1, e2]
    constructor <;> linarith

private theorem sgnB_cases (b : Bool) : sgnB b = 1 ∨ sgnB b = -1 := by
  cases b <;> simp [sgnB]

section Letter

variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

local notation "LP" => Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)

private theorem t1_analytic_at {G : LyLetterData N} {x : LP}
    (hS0 : x ∈ LongLetterData.posSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j)
    (hb : 0 < sgnB G.κ * rdB L0 N.profiles.count N.factor.ordinaryCount x) :
    AnalyticAt ℝ (fun y => G.T₁ (rdB L0 N.profiles.count N.factor.ordinaryCount y)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y)) x :=
  trimClock_analytic G (rdB_analytic L0 N.profiles.count N.factor.ordinaryCount x)
    (rdClockL_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1) (ne_of_gt hb)

private theorem t2_analytic_at {G : LyLetterData N} {x : LP}
    (hS0 : x ∈ LongLetterData.posSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j)
    (hb : 0 < sgnB G.κ * rdB L0 N.profiles.count N.factor.ordinaryCount x) :
    AnalyticAt ℝ (fun y => G.T₂ (rdB L0 N.profiles.count N.factor.ordinaryCount y)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j y)) x :=
  trimClock₂_analytic G (rdB_analytic L0 N.profiles.count N.factor.ordinaryCount x)
    (rdClockR_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1) (ne_of_gt hb)

private theorem gL_analytic_at {x : LP}
    (hS0 : x ∈ LongLetterData.posSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j) :
    AnalyticAt ℝ (fun y => readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount y)
      (rdC L0 N.profiles.count N.factor.ordinaryCount y)
      (Real.log (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y))) x :=
  readIn_analytic (fun l => rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x)
    (fun j' => rdC_analytic L0 N.profiles.count N.factor.ordinaryCount j' x)
    (log_analytic (rdClockL_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1)
      hS0.2.1)

private theorem gR_analytic_at {x : LP}
    (hS0 : x ∈ LongLetterData.posSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j) :
    AnalyticAt ℝ (fun y => readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount y)
      (rdC L0 N.profiles.count N.factor.ordinaryCount y)
      (Real.log (rdClockR L0 N.profiles.count N.factor.ordinaryCount j y))) x :=
  readIn_analytic (fun l => rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x)
    (fun j' => rdC_analytic L0 N.profiles.count N.factor.ordinaryCount j' x)
    (log_analytic (rdClockR_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1)
      hS0.2.2.2.1)

private theorem g1_analytic_at {G : LyLetterData N} {x : LP}
    (hS0 : x ∈ LongLetterData.posSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j)
    (hb : 0 < sgnB G.κ * rdB L0 N.profiles.count N.factor.ordinaryCount x)
    (hord : 2 * G.Δ < sgnB G.σ * (sgnB G.κ * rdB L0 N.profiles.count N.factor.ordinaryCount x) *
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x -
        rdClockL L0 N.profiles.count N.factor.ordinaryCount i x)) :
    AnalyticAt ℝ (fun y => readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount y)
      (rdC L0 N.profiles.count N.factor.ordinaryCount y)
      (Real.log (G.T₁ (rdB L0 N.profiles.count N.factor.ordinaryCount y)
        (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y)))) x := by
  have hpos : 0 < G.T₁ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x) :=
    (trimClocks_pos (sgnB_cases G.σ) (sgnB_cases G.κ) hb G.Δ_pos hS0.2.1 hS0.2.2.2.1 hord).1
  exact readIn_analytic (fun l => rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x)
    (fun j' => rdC_analytic L0 N.profiles.count N.factor.ordinaryCount j' x)
    (log_analytic (t1_analytic_at L0 i j hS0 hb) hpos)

private theorem g2_analytic_at {G : LyLetterData N} {x : LP}
    (hS0 : x ∈ LongLetterData.posSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j)
    (hb : 0 < sgnB G.κ * rdB L0 N.profiles.count N.factor.ordinaryCount x)
    (hord : 2 * G.Δ < sgnB G.σ * (sgnB G.κ * rdB L0 N.profiles.count N.factor.ordinaryCount x) *
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x -
        rdClockL L0 N.profiles.count N.factor.ordinaryCount i x)) :
    AnalyticAt ℝ (fun y => readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount y)
      (rdC L0 N.profiles.count N.factor.ordinaryCount y)
      (Real.log (G.T₂ (rdB L0 N.profiles.count N.factor.ordinaryCount y)
        (rdClockR L0 N.profiles.count N.factor.ordinaryCount j y)))) x := by
  have hpos : 0 < G.T₂ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x) :=
    (trimClocks_pos (sgnB_cases G.σ) (sgnB_cases G.κ) hb G.Δ_pos hS0.2.1 hS0.2.2.2.1 hord).2
  exact readIn_analytic (fun l => rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x)
    (fun j' => rdC_analytic L0 N.profiles.count N.factor.ordinaryCount j' x)
    (log_analytic (t2_analytic_at L0 i j hS0 hb) hpos)

private theorem aF_analytic_at {G : LyLetterData N} {x : LP}
    (hS0 : x ∈ LongLetterData.posSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j)
    (hb : 0 < sgnB G.κ * rdB L0 N.profiles.count N.factor.ordinaryCount x) :
    AnalyticAt ℝ (fun y => G.argsF L0 i y) x := by
  dsimp only [LyLetterData.argsF, LyLetterData.argsFRaw]
  exact lgArgsRaw_analytic N.profiles.clockPower N.profiles.statePower
    (rdB_analytic L0 N.profiles.count N.factor.ordinaryCount x)
    (fun j' => rdC_analytic L0 N.profiles.count N.factor.ordinaryCount j' x)
    (fun l => rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x)
    (rdClockL_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1)
    (rdStateL_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1)
    (t1_analytic_at L0 i j hS0 hb) hS0.2.1 hS0.2.2.1

private theorem aB_analytic_at {G : LyLetterData N} {x : LP}
    (hS0 : x ∈ LongLetterData.posSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j)
    (hb : 0 < sgnB G.κ * rdB L0 N.profiles.count N.factor.ordinaryCount x) :
    AnalyticAt ℝ (fun y => G.argsB L0 j y) x := by
  dsimp only [LyLetterData.argsB, LyLetterData.argsBRaw]
  exact lgArgsRaw_analytic N.profiles.clockPower N.profiles.statePower
    (rdB_analytic L0 N.profiles.count N.factor.ordinaryCount x)
    (fun j' => rdC_analytic L0 N.profiles.count N.factor.ordinaryCount j' x)
    (fun l => rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x)
    (rdClockR_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1)
    (rdStateR_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1)
    (t2_analytic_at L0 i j hS0 hb) hS0.2.2.2.1 hS0.2.2.2.2

private theorem lE_analytic_at {G : LyLetterData N} {x : LP}
    (hS0 : x ∈ LongLetterData.posSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j)
    (hb : 0 < sgnB G.κ * rdB L0 N.profiles.count N.factor.ordinaryCount x)
    (hord : 2 * G.Δ < sgnB G.σ * (sgnB G.κ * rdB L0 N.profiles.count N.factor.ordinaryCount x) *
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x -
        rdClockL L0 N.profiles.count N.factor.ordinaryCount i x))
    (hmemL : readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x)
      (Real.log (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x)) ∈
      ball (readCenter G.ω₀) G.K.ρ₁)
    (hmemR : readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x)
      (Real.log (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x)) ∈
      ball (readCenter G.ω₀) G.K.ρ₁)
    (hmem1 : readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x)
      (Real.log (G.T₁ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
        (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x))) ∈
      ball (readCenter G.ω₀) G.K.ρ₁)
    (hmem2 : readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x)
      (Real.log (G.T₂ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
        (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x))) ∈
      ball (readCenter G.ω₀) G.K.ρ₁) :
    AnalyticAt ℝ (fun y => G.lenE (rdB L0 N.profiles.count N.factor.ordinaryCount y)
      (rdC L0 N.profiles.count N.factor.ordinaryCount y)
      (rdO L0 N.profiles.count N.factor.ordinaryCount y)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j y)) x := by
  have hpos := trimClocks_pos (sgnB_cases G.σ) (sgnB_cases G.κ) hb G.Δ_pos hS0.2.1 hS0.2.2.2.1 hord
  have hinc1 : AnalyticAt ℝ (fun y => G.inc₁ (rdB L0 N.profiles.count N.factor.ordinaryCount y)
      (rdC L0 N.profiles.count N.factor.ordinaryCount y)
      (rdO L0 N.profiles.count N.factor.ordinaryCount y)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y)) x :=
    incE_analytic G (rdB_analytic L0 N.profiles.count N.factor.ordinaryCount x)
      (fun j' => rdC_analytic L0 N.profiles.count N.factor.ordinaryCount j' x)
      (fun l => rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x)
      (rdClockL_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1)
      (t1_analytic_at (G := G) L0 i j hS0 hb) hb hS0.2.1 hpos.1 hmemL hmem1
  have hinc2 : AnalyticAt ℝ (fun y => G.inc₂ (rdB L0 N.profiles.count N.factor.ordinaryCount y)
      (rdC L0 N.profiles.count N.factor.ordinaryCount y)
      (rdO L0 N.profiles.count N.factor.ordinaryCount y)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j y)) x :=
    incE_analytic G (rdB_analytic L0 N.profiles.count N.factor.ordinaryCount x)
      (fun j' => rdC_analytic L0 N.profiles.count N.factor.ordinaryCount j' x)
      (fun l => rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x)
      (rdClockL_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1)
      (t2_analytic_at (G := G) L0 i j hS0 hb) hb hS0.2.1 hpos.2 hmemL hmem2
  exact analyticAt_const.mul (hinc2.sub hinc1)

private theorem rpow_comp_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x : X} (q : ℝ) (hf : AnalyticAt ℝ f x) (hpos : 0 < f x) :
    AnalyticAt ℝ (fun y => Real.rpow (f y) q) x :=
  AnalyticAt.comp (g := fun t => Real.rpow t q) (f := f) (rpow_analyticAt_of_pos hpos q) hf

/-- The pre-base of a residual layer letter is open. -/
private theorem preSet_open (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count) :
    IsOpen (G.preSet L0 i j) := by
  classical
  let S0 : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) := LongLetterData.posSet L0 (r := N.profiles.count)
    (k := N.factor.ordinaryCount) i j
  let fB : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) → ℝ := fun x => sgnB G.κ * rdB L0 N.profiles.count N.factor.ordinaryCount x
  let fL : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) → ℝ := fun x => rdClockL L0 N.profiles.count N.factor.ordinaryCount i x
  let fR : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) → ℝ := fun x => rdClockR L0 N.profiles.count N.factor.ordinaryCount j x
  let ord : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) → ℝ := fun x => sgnB G.σ * fB x * (fR x - fL x)
  let t1 : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) → ℝ := fun x => G.T₁ (rdB L0 N.profiles.count N.factor.ordinaryCount x) (fL x)
  let t2 : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) → ℝ := fun x => G.T₂ (rdB L0 N.profiles.count N.factor.ordinaryCount x) (fR x)
  let gL : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) → Space (N.factor.ordinaryCount + N.profiles.count) :=
    fun x => readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x) (Real.log (fL x))
  let gR : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) → Space (N.factor.ordinaryCount + N.profiles.count) :=
    fun x => readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x) (Real.log (fR x))
  let g1 : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) → Space (N.factor.ordinaryCount + N.profiles.count) :=
    fun x => readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x) (Real.log (t1 x))
  let g2 : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) → Space (N.factor.ordinaryCount + N.profiles.count) :=
    fun x => readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x) (Real.log (t2 x))
  let aF : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) → ClockPar N.profiles.count N.factor.ordinaryCount := G.argsF L0 i
  let aB : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) → ClockPar N.profiles.count N.factor.ordinaryCount := G.argsB L0 j
  let lE : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) → ℝ := fun x => G.lenE (rdB L0 N.profiles.count N.factor.ordinaryCount x)
    (rdC L0 N.profiles.count N.factor.ordinaryCount x)
    (rdO L0 N.profiles.count N.factor.ordinaryCount x) (fL x) (fR x)
  let W1 : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) := S0 ∩ fB ⁻¹' Ioi 0
  let W2 : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) := W1 ∩ (fun x => fB x * fL x) ⁻¹' Ioi G.Cw
  let W3 : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) := W2 ∩ (fun x => fB x * fR x) ⁻¹' Ioi G.Cw
  let W4 : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) := W3 ∩ ord ⁻¹' Ioi (2 * G.Δ)
  let W5 : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) := W4 ∩ gL ⁻¹' ball (readCenter G.ω₀) (G.K.ρ₁ / 2)
  let W6 : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) := W5 ∩ gR ⁻¹' ball (readCenter G.ω₀) (G.K.ρ₁ / 2)
  let W7 : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) := W6 ∩ g1 ⁻¹' ball (readCenter G.ω₀) (G.K.ρ₁ / 2)
  let W8 : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) := W7 ∩ g2 ⁻¹' ball (readCenter G.ω₀) (G.K.ρ₁ / 2)
  let W9 : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) := W8 ∩ aF ⁻¹' ball G.opF.center G.opF.radius
  let W10 : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) := W9 ∩ aB ⁻¹' ball G.opB.center G.opB.radius
  let W11 : Set (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)) := W10 ∩ lE ⁻¹' Ioi 0
  have hS0 : IsOpen S0 := LongLetterData.posSet_open L0 i j
  have hfB_an : ∀ x : (Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)), AnalyticAt ℝ fB x := by
    intro x
    exact analyticAt_const.mul (rdB_analytic L0 N.profiles.count N.factor.ordinaryCount x)
  have hfL_an : ∀ x ∈ S0, AnalyticAt ℝ fL x := by
    intro x hx
    exact rdClockL_analytic L0 N.profiles.count N.factor.ordinaryCount i j hx.1
  have hfR_an : ∀ x ∈ S0, AnalyticAt ℝ fR x := by
    intro x hx
    exact rdClockR_analytic L0 N.profiles.count N.factor.ordinaryCount i j hx.1
  have hW1 : IsOpen W1 := by
    refine ContinuousOn.isOpen_inter_preimage ?_ hS0 isOpen_Ioi
    exact fun x _ => (hfB_an x).continuousAt.continuousWithinAt
  have hW2 : IsOpen W2 := by
    have hc : ContinuousOn (fun x => fB x * fL x) W1 := by
      intro x hx
      exact ((hfB_an x).mul (hfL_an x hx.1)).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hW1 (isOpen_Ioi (a := G.Cw))
  have hW3 : IsOpen W3 := by
    have hc : ContinuousOn (fun x => fB x * fR x) W2 := by
      intro x hx
      exact ((hfB_an x).mul (hfR_an x hx.1.1)).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hW2 (isOpen_Ioi (a := G.Cw))
  have hW4 : IsOpen W4 := by
    have hc : ContinuousOn ord W3 := by
      intro x hx
      have hxS0 : x ∈ S0 := hx.1.1.1
      exact ((analyticAt_const.mul (hfB_an x)).mul
        ((hfR_an x hxS0).sub (hfL_an x hxS0))).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hW3 (isOpen_Ioi (a := 2 * G.Δ))
  have hgL_an : ∀ x ∈ W4, AnalyticAt ℝ gL x := by
    intro x hx
    exact gL_analytic_at L0 i j hx.1.1.1.1
  have hW5 : IsOpen W5 := by
    have hc : ContinuousOn gL W4 := fun x hx => (hgL_an x hx).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hW4 Metric.isOpen_ball
  have hgR_an : ∀ x ∈ W5, AnalyticAt ℝ gR x := by
    intro x hx
    exact gR_analytic_at L0 i j hx.1.1.1.1.1
  have hW6 : IsOpen W6 := by
    have hc : ContinuousOn gR W5 := fun x hx => (hgR_an x hx).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hW5 Metric.isOpen_ball
  have hW7 : IsOpen W7 := by
    have hc : ContinuousOn g1 W6 := by
      intro x hx
      have hxW1 : x ∈ W1 := hx.1.1.1.1.1
      have hxW4 : x ∈ W4 := hx.1.1
      exact (g1_analytic_at L0 i j hxW1.1 hxW1.2 hxW4.2).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hW6 Metric.isOpen_ball
  have hW8 : IsOpen W8 := by
    have hc : ContinuousOn g2 W7 := by
      intro x hx
      have hxW1 : x ∈ W1 := hx.1.1.1.1.1.1
      have hxW4 : x ∈ W4 := hx.1.1.1
      exact (g2_analytic_at L0 i j hxW1.1 hxW1.2 hxW4.2).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hW7 Metric.isOpen_ball
  have hW9 : IsOpen W9 := by
    have hc : ContinuousOn aF W8 := by
      intro x hx
      have hxW1 : x ∈ W1 := hx.1.1.1.1.1.1.1
      exact (aF_analytic_at L0 i j hxW1.1 hxW1.2).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hW8 Metric.isOpen_ball
  have hW10 : IsOpen W10 := by
    have hc : ContinuousOn aB W9 := by
      intro x hx
      have hxW1 : x ∈ W1 := hx.1.1.1.1.1.1.1.1
      exact (aB_analytic_at L0 i j hxW1.1 hxW1.2).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hW9 Metric.isOpen_ball
  have hW11 : IsOpen W11 := by
    have hc : ContinuousOn lE W10 := by
      intro x hx
      have hxW1 : x ∈ W1 := hx.1.1.1.1.1.1.1.1.1
      have hxW4 : x ∈ W4 := hx.1.1.1.1.1.1
      have hxW5 : x ∈ W5 := hx.1.1.1.1.1
      have hxW6 : x ∈ W6 := hx.1.1.1.1
      have hxW7 : x ∈ W7 := hx.1.1.1
      have hxW8 : x ∈ W8 := hx.1.1
      exact (lE_analytic_at L0 i j hxW1.1 hxW1.2 hxW4.2
        (ball_half_subset_ball _ hxW5.2) (ball_half_subset_ball _ hxW6.2)
        (ball_half_subset_ball _ hxW7.2) (ball_half_subset_ball _ hxW8.2)).continuousAt.continuousWithinAt
    exact hc.isOpen_inter_preimage hW10 isOpen_Ioi
  have hEq : G.preSet L0 i j = W11 := by
    ext x
    simp only [LyLetterData.preSet, W11, W10, W9, W8, W7, W6, W5, W4, W3, W2, W1, S0,
      fB, fL, fR, ord, t1, t2, gL, gR, g1, g2, aF, aB, lE,
      mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ioi, mem_ball]
    tauto
  rw [hEq]
  exact hW11

set_option maxHeartbeats 2000000 in
/-- The kernel arguments and the output of a residual layer letter are analytic
on the pre-base. -/
private theorem kargs_output_analytic (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    (x : Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4))
    (hx : x ∈ G.preSet L0 i j) :
    AnalyticAt ℝ (G.kargs L0 i j) x ∧ AnalyticAt ℝ (G.output L0 i j) x := by
  classical
  have hx' := hx
  simp only [LyLetterData.preSet, mem_inter_iff, mem_setOf_eq] at hx'
  obtain ⟨hS0, hb, hwL, hwR, hord, hrdL, hrdR, hrd1, hrd2, hargF, hargB, hlen⟩ := hx'
  have hB : AnalyticAt ℝ (fun y => rdB L0 N.profiles.count N.factor.ordinaryCount y) x :=
    rdB_analytic L0 N.profiles.count N.factor.ordinaryCount x
  have hC : ∀ j' : Fin N.profiles.count,
      AnalyticAt ℝ (fun y => rdC L0 N.profiles.count N.factor.ordinaryCount y j') x :=
    fun j' => rdC_analytic L0 N.profiles.count N.factor.ordinaryCount j' x
  have hO : ∀ l : Fin N.factor.ordinaryCount,
      AnalyticAt ℝ (fun y => rdO L0 N.profiles.count N.factor.ordinaryCount y l) x :=
    fun l => rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x
  have hTL : AnalyticAt ℝ (fun y => rdClockL L0 N.profiles.count N.factor.ordinaryCount i y) x :=
    rdClockL_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1
  have hUL : AnalyticAt ℝ (fun y => rdStateL L0 N.profiles.count N.factor.ordinaryCount i y) x :=
    rdStateL_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1
  have hTR : AnalyticAt ℝ (fun y => rdClockR L0 N.profiles.count N.factor.ordinaryCount j y) x :=
    rdClockR_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1
  have hUR : AnalyticAt ℝ (fun y => rdStateR L0 N.profiles.count N.factor.ordinaryCount j y) x :=
    rdStateR_analytic L0 N.profiles.count N.factor.ordinaryCount i j hS0.1
  have hlogUL : AnalyticAt ℝ
      (fun y => Real.log (rdStateL L0 N.profiles.count N.factor.ordinaryCount i y)) x :=
    log_analytic hUL hS0.2.2.1
  have hlogUR : AnalyticAt ℝ
      (fun y => Real.log (rdStateR L0 N.profiles.count N.factor.ordinaryCount j y)) x :=
    log_analytic hUR hS0.2.2.2.2
  have ht1 := t1_analytic_at L0 i j hS0 hb
  have ht2 := t2_analytic_at L0 i j hS0 hb
  have hpos := trimClocks_pos (sgnB_cases G.σ) (sgnB_cases G.κ) hb G.Δ_pos hS0.2.1 hS0.2.2.2.1 hord
  have ht1pos : 0 < G.T₁ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x) := hpos.1
  have ht2pos : 0 < G.T₂ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x) := hpos.2
  have hlog1 : AnalyticAt ℝ (fun y => Real.log (G.T₁
      (rdB L0 N.profiles.count N.factor.ordinaryCount y)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y))) x := log_analytic ht1 ht1pos
  have hlog2 : AnalyticAt ℝ (fun y => Real.log (G.T₂
      (rdB L0 N.profiles.count N.factor.ordinaryCount y)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j y))) x := log_analytic ht2 ht2pos
  have hmemL : readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x)
      (Real.log (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x)) ∈
      ball (readCenter G.ω₀) G.K.ρ₁ := ball_half_subset_ball _ hrdL
  have hmemR : readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x)
      (Real.log (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x)) ∈
      ball (readCenter G.ω₀) G.K.ρ₁ := ball_half_subset_ball _ hrdR
  have hmem1 : readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x)
      (Real.log (G.T₁ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
        (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x))) ∈
      ball (readCenter G.ω₀) G.K.ρ₁ := ball_half_subset_ball _ hrd1
  have hmem2 : readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x)
      (Real.log (G.T₂ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
        (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x))) ∈
      ball (readCenter G.ω₀) G.K.ρ₁ := ball_half_subset_ball _ hrd2
  have hinc1 : AnalyticAt ℝ (fun y => G.inc₁
      (rdB L0 N.profiles.count N.factor.ordinaryCount y)
      (rdC L0 N.profiles.count N.factor.ordinaryCount y)
      (rdO L0 N.profiles.count N.factor.ordinaryCount y)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y)) x :=
    incE_analytic G hB hC hO hTL ht1 hb hS0.2.1 ht1pos hmemL hmem1
  have hinc2 : AnalyticAt ℝ (fun y => G.inc₂
      (rdB L0 N.profiles.count N.factor.ordinaryCount y)
      (rdC L0 N.profiles.count N.factor.ordinaryCount y)
      (rdO L0 N.profiles.count N.factor.ordinaryCount y)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j y)) x :=
    incE_analytic G hB hC hO hTL ht2 hb hS0.2.1 ht2pos hmemL hmem2
  have hlenan : AnalyticAt ℝ (fun y => G.lenE
      (rdB L0 N.profiles.count N.factor.ordinaryCount y)
      (rdC L0 N.profiles.count N.factor.ordinaryCount y)
      (rdO L0 N.profiles.count N.factor.ordinaryCount y)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j y)) x :=
    lE_analytic_at L0 i j hS0 hb hord hmemL hmemR hmem1 hmem2
  have htin : AnalyticAt ℝ (fun y => G.TinE
      (rdB L0 N.profiles.count N.factor.ordinaryCount y)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j y)) x := by
    have h : AnalyticAt ℝ (fun y => if G.σ then
        G.T₁ (rdB L0 N.profiles.count N.factor.ordinaryCount y)
          (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y) else
        G.T₂ (rdB L0 N.profiles.count N.factor.ordinaryCount y)
          (rdClockR L0 N.profiles.count N.factor.ordinaryCount j y)) x := by
      split_ifs
      · exact ht1
      · exact ht2
    simpa only [LyLetterData.TinE] using h
  have htinpos : 0 < G.TinE (rdB L0 N.profiles.count N.factor.ordinaryCount x)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x) := by
    have h : 0 < (if G.σ then
        G.T₁ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
          (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x) else
        G.T₂ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
          (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x)) := by
      split_ifs
      · exact ht1pos
      · exact ht2pos
    simpa only [LyLetterData.TinE] using h
  have hmemTin : readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x)
      (Real.log (G.TinE (rdB L0 N.profiles.count N.factor.ordinaryCount x)
        (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x)
        (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x))) ∈
      ball (readCenter G.ω₀) (G.K.ρ₁ / 2) := by
    have h : readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount x)
        (rdC L0 N.profiles.count N.factor.ordinaryCount x)
        (Real.log (if G.σ then
          G.T₁ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
            (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x) else
          G.T₂ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
            (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x))) ∈
        ball (readCenter G.ω₀) (G.K.ρ₁ / 2) := by
      split_ifs
      · exact hrd1
      · exact hrd2
    simpa only [LyLetterData.TinE] using h
  have hwin : AnalyticAt ℝ (fun y => G.winE
      (rdB L0 N.profiles.count N.factor.ordinaryCount y)
      (rdC L0 N.profiles.count N.factor.ordinaryCount y)
      (rdO L0 N.profiles.count N.factor.ordinaryCount y)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j y)) x :=
    wE_analytic G hB hC hO htin htinpos (ball_half_subset_ball _ hmemTin)
  have hwinpos : 0 < G.winE (rdB L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x)
      (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x) :=
    wE_pos G hb (ball_half_subset_ball _ hmemTin)
  have hQE : AnalyticAt ℝ (fun y => G.QE
      (rdB L0 N.profiles.count N.factor.ordinaryCount y)
      (rdC L0 N.profiles.count N.factor.ordinaryCount y)
      (rdO L0 N.profiles.count N.factor.ordinaryCount y)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i y)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j y)) x :=
    hwin.add hlenan
  have hQpos : 0 < G.QE (rdB L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x)
      (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x)
      (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x) := by
    have h : 0 < G.winE (rdB L0 N.profiles.count N.factor.ordinaryCount x)
        (rdC L0 N.profiles.count N.factor.ordinaryCount x)
        (rdO L0 N.profiles.count N.factor.ordinaryCount x)
        (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x)
        (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x) +
        G.lenE (rdB L0 N.profiles.count N.factor.ordinaryCount x)
        (rdC L0 N.profiles.count N.factor.ordinaryCount x)
        (rdO L0 N.profiles.count N.factor.ordinaryCount x)
        (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x)
        (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x) :=
      add_pos hwinpos hlen
    simpa only [LyLetterData.QE] using h
  have hw1pos : 0 < G.wE (rdB L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x)
      (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (G.T₁ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
        (rdClockL L0 N.profiles.count N.factor.ordinaryCount i x)) :=
    wE_pos G hb hmem1
  have hw2pos : 0 < G.wE (rdB L0 N.profiles.count N.factor.ordinaryCount x)
      (rdC L0 N.profiles.count N.factor.ordinaryCount x)
      (rdO L0 N.profiles.count N.factor.ordinaryCount x)
      (G.T₂ (rdB L0 N.profiles.count N.factor.ordinaryCount x)
        (rdClockR L0 N.profiles.count N.factor.ordinaryCount j x)) :=
    wE_pos G hb hmem2
  constructor
  · -- kernel arguments
    have hleft : AnalyticAt ℝ (fun y => G.leftE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
        (rdClockL L0 _ _ i y) (rdStateL L0 _ _ i y) (rdClockR L0 _ _ j y)) x := by
      refine AnalyticAt.pi fun j' => ?_
      by_cases hside : leftSide (sgnB G.κ * sgnB G.σ) N.profiles.statePower j'
      · have hslot : AnalyticAt ℝ (fun y => G.W.Rd.slotE (rdC L0 _ _ y) (rdO L0 _ _ y)
            (Real.log (G.T₁ (rdB L0 _ _ y) (rdClockL L0 _ _ i y)))
            (Real.log (rdStateL L0 _ _ i y)) j') x :=
          slotE_analytic G.W.Rd hC hO hlog1 hlogUL hmem1 j'
        have hexp : AnalyticAt ℝ (fun y => Real.exp (sgnB G.κ * (N.profiles.statePower j' : ℝ) *
            G.inc₁ (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (rdClockL L0 _ _ i y))) x :=
          analyticAt_rexp.comp (analyticAt_const.mul hinc1)
        have hQdiv : AnalyticAt ℝ (fun y => G.QE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
            (rdClockL L0 _ _ i y) (rdClockR L0 _ _ j y) /
            G.wE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
              (G.T₁ (rdB L0 _ _ y) (rdClockL L0 _ _ i y))) x :=
          hQE.div (wE_analytic G hB hC hO ht1 ht1pos hmem1) (ne_of_gt hw1pos)
        have hpow : AnalyticAt ℝ (fun y => if G.σ then (1 : ℝ) else
            Real.rpow (G.QE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
              (rdClockL L0 _ _ i y) (rdClockR L0 _ _ j y) /
              G.wE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
                (G.T₁ (rdB L0 _ _ y) (rdClockL L0 _ _ i y)))
              ((N.profiles.clockPower j' : ℚ) : ℝ)) x := by
          split_ifs
          · exact analyticAt_const
          · exact rpow_comp_analytic ((N.profiles.clockPower j' : ℚ) : ℝ) hQdiv (div_pos hQpos hw1pos)
        simp only [LyLetterData.leftE, hside, ↓reduceIte]
        exact (hslot.mul hexp).mul hpow
      · simp only [LyLetterData.leftE, hside, ↓reduceIte]
        exact analyticAt_const
    have hright : AnalyticAt ℝ (fun y => G.rightE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
        (rdClockL L0 _ _ i y) (rdStateL L0 _ _ i y) (rdClockR L0 _ _ j y)) x := by
      refine AnalyticAt.pi fun j' => ?_
      by_cases hside : rightSide (sgnB G.κ * sgnB G.σ) N.profiles.statePower j'
      · have hslot : AnalyticAt ℝ (fun y => G.W.Rd.slotE (rdC L0 _ _ y) (rdO L0 _ _ y)
            (Real.log (G.T₂ (rdB L0 _ _ y) (rdClockR L0 _ _ j y)))
            (Real.log (rdStateL L0 _ _ i y)) j') x :=
          slotE_analytic G.W.Rd hC hO hlog2 hlogUL hmem2 j'
        have hexp : AnalyticAt ℝ (fun y => Real.exp (sgnB G.κ * (N.profiles.statePower j' : ℝ) *
            G.inc₂ (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
              (rdClockL L0 _ _ i y) (rdClockR L0 _ _ j y))) x :=
          analyticAt_rexp.comp (analyticAt_const.mul hinc2)
        have hQdiv : AnalyticAt ℝ (fun y => G.QE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
            (rdClockL L0 _ _ i y) (rdClockR L0 _ _ j y) /
            G.wE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
              (G.T₂ (rdB L0 _ _ y) (rdClockR L0 _ _ j y))) x :=
          hQE.div (wE_analytic G hB hC hO ht2 ht2pos hmem2) (ne_of_gt hw2pos)
        have hpow : AnalyticAt ℝ (fun y => if G.σ then
            Real.rpow (G.QE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
              (rdClockL L0 _ _ i y) (rdClockR L0 _ _ j y) /
              G.wE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
                (G.T₂ (rdB L0 _ _ y) (rdClockR L0 _ _ j y)))
              ((N.profiles.clockPower j' : ℚ) : ℝ) else (1 : ℝ)) x := by
          split_ifs
          · exact rpow_comp_analytic ((N.profiles.clockPower j' : ℚ) : ℝ) hQdiv (div_pos hQpos hw2pos)
          · exact analyticAt_const
        simp only [LyLetterData.rightE, hside, ↓reduceIte]
        exact (hslot.mul hexp).mul hpow
      · simp only [LyLetterData.rightE, hside, ↓reduceIte]
        exact analyticAt_const
    have hzin : AnalyticAt ℝ (fun y => G.zinE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
        (rdClockL L0 _ _ i y) (G.opF.value (G.argsF L0 i y))) x := by
      have hopF : AnalyticAt ℝ (fun y => G.opF.value (G.argsF L0 i y)) x :=
        AnalyticAt.comp (g := G.opF.value)
          (G.opF.analytic _ (ball_subset_ball (by linarith [G.opF.radius_positive]) hargF))
          (aF_analytic_at L0 i j hS0 hb)
      exact hopF.sub (analyticAt_const.mul hinc1)
    have hparam : AnalyticAt ℝ (fun y => G.paramE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
        (rdClockL L0 _ _ i y) (rdStateL L0 _ _ i y) (rdClockR L0 _ _ j y)) x := by
      have hlogTin : AnalyticAt ℝ (fun y => Real.log (G.TinE (rdB L0 _ _ y)
          (rdClockL L0 _ _ i y) (rdClockR L0 _ _ j y))) x := log_analytic htin htinpos
      have hgEx : AnalyticAt ℝ (fun y => G.gE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
          (rdClockL L0 _ _ i y)) x := gE_analytic G hB hC hO hTL hS0.2.1 hmemL
      simp only [LyLetterData.paramE]
      refine AnalyticAt.pi fun idx => ?_
      refine Fin.addCases (fun m => ?_) (fun z => ?_) idx
      · refine Fin.addCases (fun l => ?_) (fun j' => ?_) m
        · simp only [Hilbert16.BoxKernels.mkArg, Fin.append_left]
          exact hO l
        · simp only [Hilbert16.BoxKernels.mkArg, Fin.append_left, Fin.append_right]
          refine Fin.lastCases ?_ (fun j0 => ?_) j'
          · simp only [Fin.snoc_last]
            exact hgEx.div hwin (ne_of_gt hwinpos)
          · simp only [Fin.snoc_castSucc]
            split_ifs with h0
            · exact slotE_analytic G.W.Rd hC hO hlogTin hlogUL
                (ball_half_subset_ball _ hmemTin) j0
            · exact analyticAt_const
      · simp only [Hilbert16.BoxKernels.mkArg, Fin.append_right]
        exact hlenan.div hwin (ne_of_gt hwinpos)
    have hrate : AnalyticAt ℝ (fun y => G.lenE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
        (rdClockL L0 _ _ i y) (rdClockR L0 _ _ j y) / (G.D : ℝ)) x := hlenan.div_const
    have htuple : AnalyticAt ℝ (fun y =>
        (G.lenE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (rdClockL L0 _ _ i y)
            (rdClockR L0 _ _ j y) / (G.D : ℝ),
          G.leftE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
            (rdClockL L0 _ _ i y) (rdStateL L0 _ _ i y) (rdClockR L0 _ _ j y),
          G.rightE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
            (rdClockL L0 _ _ i y) (rdStateL L0 _ _ i y) (rdClockR L0 _ _ j y),
          G.zinE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (rdClockL L0 _ _ i y)
            (G.opF.value (G.argsF L0 i y)),
          G.paramE (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
            (rdClockL L0 _ _ i y) (rdStateL L0 _ _ i y) (rdClockR L0 _ _ j y))) x :=
      AnalyticAt.prod hrate (AnalyticAt.prod hleft (AnalyticAt.prod hright
        (AnalyticAt.prod hzin hparam)))
    exact ((layerEquiv G.spec.left.count G.spec.right.count
      G.spec.ordinaryDimension).symm.toContinuousLinearMap.analyticAt _).comp htuple
  · -- output
    have hopB : AnalyticAt ℝ (fun y => G.opB.value (G.argsB L0 j y)) x :=
      AnalyticAt.comp (g := G.opB.value)
        (G.opB.analytic _ (ball_subset_ball (by linarith [G.opB.radius_positive]) hargB))
        (aB_analytic_at L0 i j hS0 hb)
    have harg : AnalyticAt ℝ (fun y => Real.log (rdStateR L0 _ _ j y) +
        G.opB.value (G.argsB L0 j y) - Real.log (rdStateL L0 _ _ i y) -
        sgnB G.κ * G.inc₂ (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
          (rdClockL L0 _ _ i y) (rdClockR L0 _ _ j y)) x :=
      ((hlogUR.add hopB).sub hlogUL).sub (analyticAt_const.mul hinc2)
    exact harg

end Letter

/-- The pre-base of a residual layer letter is open, and its kernel arguments
and output are analytic there. -/
theorem LyLetterData.lyLetter_analytic (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count) :
    IsOpen (G.preSet L0 i j) ∧ AnalyticOnNhd ℝ (G.kargs L0 i j) (G.preSet L0 i j) ∧
      AnalyticOnNhd ℝ (G.output L0 i j) (G.preSet L0 i j) := by
  refine ⟨preSet_open G L0 i j, ?_, ?_⟩
  · intro x hx
    exact (kargs_output_analytic G L0 i j x hx).1
  · intro x hx
    exact (kargs_output_analytic G L0 i j x hx).2

end Hilbert16.PowerAnnuli
