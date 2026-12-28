import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Additive.Pending.ReadAnalytic
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Residual additive letters: `addLetter_analytic`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount} {ρ₁ ρ₃ M C : ℝ}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

local notation "LP" => Space (lpDim L0 N.profiles.count N.factor.ordinaryCount + 4)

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
  have : 0 ≤ dist y c := dist_nonneg
  linarith

private theorem readIn_analytic (lg : LP → ℝ) {x : LP} (hlg : AnalyticAt ℝ lg x) :
    AnalyticAt ℝ (fun y => readIn N (rdO L0 N.profiles.count N.factor.ordinaryCount y)
      (rdC L0 N.profiles.count N.factor.ordinaryCount y) (lg y)) x := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun l => ?_) (fun j' => ?_) idx
  · simp only [readIn, Fin.append_left]
    exact rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x
  · simp only [readIn, Fin.append_right, pureY]
    split_ifs
    · exact (rdC_analytic L0 N.profiles.count N.factor.ordinaryCount j' x).mul
        (analyticAt_rexp.comp (analyticAt_const.mul hlg))
    · exact analyticAt_const

private theorem actE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ)
    (lg : LP → ℝ) {x : LP} (hlg : AnalyticAt ℝ lg x)
    (hmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lg x) ∈ ball (readCenter ω₀) ρ₁) :
    AnalyticAt ℝ (fun y => Rd.actE κ (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lg y)) x := by
  have h1 : AnalyticAt ℝ (fun y => κ * rdB L0 N.profiles.count N.factor.ordinaryCount y) x :=
    analyticAt_const.mul (rdB_analytic L0 N.profiles.count N.factor.ordinaryCount x)
  have h2 : AnalyticAt ℝ (fun y => Real.exp (lg y)) x :=
    analyticAt_rexp.comp hlg
  have h3 : AnalyticAt ℝ (fun y => Rd.actRe (readIn N (rdO L0 _ _ y) (rdC L0 _ _ y) (lg y))) x :=
    AnalyticAt.comp (g := Rd.actRe) (Rd.read_analytic.2.1 _ hmem) (readIn_analytic L0 lg hlg)
  exact (h1.mul h2).mul h3

private theorem gamE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ)
    (lg : LP → ℝ) {x : LP} (hlg : AnalyticAt ℝ lg x)
    (hmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lg x) ∈ ball (readCenter ω₀) ρ₁) :
    AnalyticAt ℝ (fun y => Rd.gamE κ (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lg y)) x := by
  have h1 : AnalyticAt ℝ (fun y => κ * rdB L0 N.profiles.count N.factor.ordinaryCount y) x :=
    analyticAt_const.mul (rdB_analytic L0 N.profiles.count N.factor.ordinaryCount x)
  have h2 : AnalyticAt ℝ (fun y => Real.exp (lg y)) x :=
    analyticAt_rexp.comp hlg
  have h3 : AnalyticAt ℝ (fun y => Rd.restRe (readIn N (rdO L0 _ _ y) (rdC L0 _ _ y) (lg y))) x :=
    AnalyticAt.comp (g := Rd.restRe) (Rd.read_analytic.2.2.1 _ hmem) (readIn_analytic L0 lg hlg)
  exact (h1.mul h2).mul h3

private theorem outerE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ) (D : ℕ)
    (lq lp : LP → ℝ) {x : LP} (hlq : AnalyticAt ℝ lq x) (hlp : AnalyticAt ℝ lp x)
    (hqmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lq x) ∈ ball (readCenter ω₀) ρ₁)
    (hpmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lp x) ∈ ball (readCenter ω₀) ρ₁) :
    AnalyticAt ℝ (fun y => Rd.outerE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y)) x := by
  have hact : AnalyticAt ℝ (fun y => Rd.actE κ (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lp y) / (D : ℝ)) x :=
    (actE_analytic L0 Rd κ lp hlp hpmem).div_const
  have hgam : AnalyticAt ℝ (fun y => Rd.gamE κ (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) / (D : ℝ)) x :=
    (gamE_analytic L0 Rd κ lq hlq hqmem).div_const
  have hlogp : AnalyticAt ℝ (fun y => Rd.logActRe (readIn N (rdO L0 _ _ y) (rdC L0 _ _ y) (lp y))) x :=
    AnalyticAt.comp (g := Rd.logActRe) (Rd.read_analytic.2.2.2.1 _ hpmem) (readIn_analytic L0 lp hlp)
  have hlogq : AnalyticAt ℝ (fun y => Rd.logActRe (readIn N (rdO L0 _ _ y) (rdC L0 _ _ y) (lq y))) x :=
    AnalyticAt.comp (g := Rd.logActRe) (Rd.read_analytic.2.2.2.1 _ hqmem) (readIn_analytic L0 lq hlq)
  have hdiff : AnalyticAt ℝ (fun y => lp y - lq y + (Rd.logActRe (readIn N (rdO L0 _ _ y) (rdC L0 _ _ y) (lp y)) -
      Rd.logActRe (readIn N (rdO L0 _ _ y) (rdC L0 _ _ y) (lq y)))) x :=
    (hlp.sub hlq).add (hlogp.sub hlogq)
  exact hact.add (hgam.mul hdiff)

private theorem dQE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ) (D : ℕ)
    (lq lp : LP → ℝ) {x : LP} (hlq : AnalyticAt ℝ lq x) (hlp : AnalyticAt ℝ lp x)
    (hqmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lq x) ∈ ball (readCenter ω₀) ρ₁)
    (hpmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lp x) ∈ ball (readCenter ω₀) ρ₁) :
    AnalyticAt ℝ (fun y => Rd.dQE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y)) x := by
  have houter := outerE_analytic L0 Rd κ D lq lp hlq hlp hqmem hpmem
  have hact := (actE_analytic L0 Rd κ lq hlq hqmem).div_const (c := (D : ℝ))
  exact houter.sub hact

private theorem deltaE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
    (lq : LP → ℝ) {x : LP} (hlq : AnalyticAt ℝ lq x)
    (hqmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lq x) ∈ ball (readCenter ω₀) ρ₁) :
    AnalyticAt ℝ (fun y => Rd.deltaE (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y)) x := by
  have hrest : AnalyticAt ℝ (fun y => Rd.restRe (readIn N (rdO L0 _ _ y) (rdC L0 _ _ y) (lq y))) x :=
    AnalyticAt.comp (g := Rd.restRe) (Rd.read_analytic.2.2.1 _ hqmem) (readIn_analytic L0 lq hlq)
  have hact : AnalyticAt ℝ (fun y => Rd.actRe (readIn N (rdO L0 _ _ y) (rdC L0 _ _ y) (lq y))) x :=
    AnalyticAt.comp (g := Rd.actRe) (Rd.read_analytic.2.1 _ hqmem) (readIn_analytic L0 lq hlq)
  have hne : Rd.actRe (readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lq x)) ≠ 0 := by
    have := Rd.read_analytic.1 _ hqmem
    linarith
  exact hrest.div hact hne

private theorem ratioE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ) {D : ℕ} (hD : 0 < D)
    (lq lp : LP → ℝ) {x : LP} (hlq : AnalyticAt ℝ lq x) (hlp : AnalyticAt ℝ lp x)
    (hqmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lq x) ∈ ball (readCenter ω₀) ρ₁)
    (hpmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lp x) ∈ ball (readCenter ω₀) ρ₁)
    (hB_pos : 0 < κ * rdB L0 N.profiles.count N.factor.ordinaryCount x) :
    AnalyticAt ℝ (fun y => Rd.ratioE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y)) x := by
  have houter := outerE_analytic L0 Rd κ D lq lp hlq hlp hqmem hpmem
  have hact : AnalyticAt ℝ (fun y => Rd.actE κ (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lp y) / (D : ℝ)) x :=
    (actE_analytic L0 Rd κ lp hlp hpmem).div_const
  have hne : Rd.actE κ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x) (lp x) / (D : ℝ) ≠ 0 := by
    have h1 : 0 < κ * rdB L0 N.profiles.count N.factor.ordinaryCount x := hB_pos
    have h2 : 0 < Real.exp (lp x) := Real.exp_pos _
    have h3 : 0 < Rd.actRe (readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lp x)) := by
      have := Rd.read_analytic.1 _ hpmem
      linarith
    have hact_pos : 0 < Rd.actE κ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x) (lp x) := by
      dsimp [AnnularResidual.actE]
      have : 0 < κ * rdB L0 N.profiles.count N.factor.ordinaryCount x * Real.exp (lp x) := mul_pos h1 h2
      exact mul_pos this h3
    have hD_pos : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
    exact (div_pos hact_pos hD_pos).ne'
  exact houter.div hact hne

private theorem slotE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C)
    (lg lv : LP → ℝ) {x : LP} (hlg : AnalyticAt ℝ lg x) (hlv : AnalyticAt ℝ lv x)
    (hmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lg x) ∈ ball (readCenter ω₀) ρ₁)
    (j' : Fin N.profiles.count) :
    AnalyticAt ℝ (fun y => Rd.slotE (rdC L0 _ _ y) (rdO L0 _ _ y) (lg y) (lv y) j') x := by
  have h1 : AnalyticAt ℝ (fun y => rdC L0 N.profiles.count N.factor.ordinaryCount y j') x :=
    rdC_analytic L0 N.profiles.count N.factor.ordinaryCount j' x
  have h2 : AnalyticAt ℝ (fun y => Real.exp ((N.profiles.clockPower j' : ℝ) * lg y +
      (N.profiles.statePower j' : ℝ) * lv y)) x :=
    analyticAt_rexp.comp ((analyticAt_const.mul hlg).add (analyticAt_const.mul hlv))
  have h3 : AnalyticAt ℝ (fun y => Rd.shPowRe (N.profiles.clockPower j')
      (readIn N (rdO L0 _ _ y) (rdC L0 _ _ y) (lg y))) x :=
    AnalyticAt.comp (g := Rd.shPowRe (N.profiles.clockPower j'))
      (Rd.read_analytic.2.2.2.2 (N.profiles.clockPower j') _ hmem) (readIn_analytic L0 lg hlg)
  exact (h1.mul h2).mul h3

private theorem powE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ) {D : ℕ} (hD : 0 < D)
    (lq lp : LP → ℝ) {x : LP} (hlq : AnalyticAt ℝ lq x) (hlp : AnalyticAt ℝ lp x)
    (hqmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lq x) ∈ ball (readCenter ω₀) ρ₁)
    (hpmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lp x) ∈ ball (readCenter ω₀) ρ₁)
    (hB_pos : 0 < κ * rdB L0 N.profiles.count N.factor.ordinaryCount x)
    (hratio_pos : 0 < Rd.ratioE κ D (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x) (lq x) (lp x))
    (j' : Fin N.profiles.count) :
    AnalyticAt ℝ (fun y => Rd.powE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) j') x := by
  have hrat := ratioE_analytic L0 Rd κ hD lq lp hlq hlp hqmem hpmem hB_pos
  have hrpow := rpow_analyticAt_of_pos hratio_pos (N.profiles.clockPower j' : ℝ)
  exact AnalyticAt.comp (g := fun t => Real.rpow t (N.profiles.clockPower j' : ℝ)) hrpow hrat

private theorem slowE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ) {D : ℕ} (hD : 0 < D)
    (lq lp lv : LP → ℝ) {x : LP} (hlq : AnalyticAt ℝ lq x) (hlp : AnalyticAt ℝ lp x) (hlv : AnalyticAt ℝ lv x)
    (hqmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lq x) ∈ ball (readCenter ω₀) ρ₁)
    (hpmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lp x) ∈ ball (readCenter ω₀) ρ₁)
    (hB_pos : 0 < κ * rdB L0 N.profiles.count N.factor.ordinaryCount x)
    (hratio_pos : 0 < Rd.ratioE κ D (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x) (lq x) (lp x)) :
    AnalyticAt ℝ (fun y => Rd.slowE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lv y)) x := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.lastCases ?_ (fun j' => ?_) idx
  · have : (fun y => Rd.slowE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lv y) (Fin.last _)) =
        (fun y => Rd.deltaE (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y)) := by
      ext y; simp only [AnnularResidual.slowE, Fin.snoc_last]
    rw [this]
    exact deltaE_analytic L0 Rd lq hlq hqmem
  · by_cases h1 : N.profiles.statePower j' = 0
    · by_cases h2 : N.profiles.clockPower j' < 0
      · have : (fun y => Rd.slowE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lv y) (Fin.castSucc j')) =
            (fun y => Rd.slotE (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lv y) j') := by
          ext y; simp only [AnnularResidual.slowE, Fin.snoc_castSucc, h1, ↓reduceIte, h2]
        rw [this]
        exact slotE_analytic L0 Rd lq lv hlq hlv hqmem j'
      · have : (fun y => Rd.slowE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lv y) (Fin.castSucc j')) =
            (fun y => Rd.slotE (rdC L0 _ _ y) (rdO L0 _ _ y) (lp y) (lv y) j' *
              Rd.powE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) j') := by
          ext y; simp only [AnnularResidual.slowE, Fin.snoc_castSucc, h1, ↓reduceIte, h2]
        rw [this]
        exact (slotE_analytic L0 Rd lp lv hlp hlv hpmem j').mul
          (powE_analytic L0 Rd κ hD lq lp hlq hlp hqmem hpmem hB_pos hratio_pos j')
    · have : (fun y => Rd.slowE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lv y) (Fin.castSucc j')) =
          fun _ => 0 := by
        ext y; simp only [AnnularResidual.slowE, Fin.snoc_castSucc, h1, ↓reduceIte]
      rw [this]
      exact analyticAt_const

private theorem leftE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ) (D : ℕ) (rev : Bool)
    (lq lp lv : LP → ℝ) {x : LP} (hlq : AnalyticAt ℝ lq x) (hlp : AnalyticAt ℝ lp x) (hlv : AnalyticAt ℝ lv x)
    (hqmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lq x) ∈ ball (readCenter ω₀) ρ₁)
    (hpmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lp x) ∈ ball (readCenter ω₀) ρ₁) :
    AnalyticAt ℝ (fun y => Rd.leftE κ D rev (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lv y)) x := by
  refine AnalyticAt.pi fun j' => ?_
  by_cases hside : leftSide κ N.profiles.statePower j'
  · have hslot := slotE_analytic L0 Rd lq lv hlq hlv hqmem j'
    have hdQE := dQE_analytic L0 Rd κ D lq lp hlq hlp hqmem hpmem
    have hexp : AnalyticAt ℝ (fun y => Real.exp ((if rev then -(κ * D) else 0) *
        (N.profiles.statePower j' : ℝ) * Rd.dQE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y))) x :=
      analyticAt_rexp.comp (analyticAt_const.mul hdQE)
    have : (fun y => Rd.leftE κ D rev (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lv y) j') =
        (fun y => Rd.slotE (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lv y) j' *
          Real.exp ((if rev then -(κ * D) else 0) * (N.profiles.statePower j' : ℝ) *
            Rd.dQE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y))) := by
      ext y; simp only [AnnularResidual.leftE, hside, ↓reduceIte]
    rw [this]
    exact hslot.mul hexp
  · have : (fun y => Rd.leftE κ D rev (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lv y) j') =
        fun _ => 0 := by
      ext y; simp only [AnnularResidual.leftE, hside, ↓reduceIte]
    rw [this]
    exact analyticAt_const

private theorem rightE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ) {D : ℕ} (hD : 0 < D) (rev : Bool)
    (lq lp lv : LP → ℝ) {x : LP} (hlq : AnalyticAt ℝ lq x) (hlp : AnalyticAt ℝ lp x) (hlv : AnalyticAt ℝ lv x)
    (hqmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lq x) ∈ ball (readCenter ω₀) ρ₁)
    (hpmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lp x) ∈ ball (readCenter ω₀) ρ₁)
    (hB_pos : 0 < κ * rdB L0 N.profiles.count N.factor.ordinaryCount x)
    (hratio_pos : 0 < Rd.ratioE κ D (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x) (lq x) (lp x)) :
    AnalyticAt ℝ (fun y => Rd.rightE κ D rev (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lv y)) x := by
  refine AnalyticAt.pi fun j' => ?_
  by_cases hside : rightSide κ N.profiles.statePower j'
  · have hslot := slotE_analytic L0 Rd lp lv hlp hlv hpmem j'
    have hdQE := dQE_analytic L0 Rd κ D lq lp hlq hlp hqmem hpmem
    have hexp : AnalyticAt ℝ (fun y => Real.exp ((if rev then 0 else κ * D) *
        (N.profiles.statePower j' : ℝ) * Rd.dQE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y))) x :=
      analyticAt_rexp.comp (analyticAt_const.mul hdQE)
    have hpow := powE_analytic L0 Rd κ hD lq lp hlq hlp hqmem hpmem hB_pos hratio_pos j'
    have : (fun y => Rd.rightE κ D rev (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lv y) j') =
        (fun y => Rd.slotE (rdC L0 _ _ y) (rdO L0 _ _ y) (lp y) (lv y) j' *
          Real.exp ((if rev then 0 else κ * D) * (N.profiles.statePower j' : ℝ) *
            Rd.dQE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y)) *
          Rd.powE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) j') := by
      ext y; simp only [AnnularResidual.rightE, hside, ↓reduceIte]
    rw [this]
    exact (hslot.mul hexp).mul hpow
  · have : (fun y => Rd.rightE κ D rev (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lv y) j') =
        fun _ => 0 := by
      ext y; simp only [AnnularResidual.rightE, hside, ↓reduceIte]
    rw [this]
    exact analyticAt_const

private theorem inputE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ) (D : ℕ) (rev : Bool)
    (lq lp lvL lvR : LP → ℝ) {x : LP} (hlq : AnalyticAt ℝ lq x) (hlp : AnalyticAt ℝ lp x)
    (hlvL : AnalyticAt ℝ lvL x) (hlvR : AnalyticAt ℝ lvR x)
    (hqmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lq x) ∈ ball (readCenter ω₀) ρ₁)
    (hpmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lp x) ∈ ball (readCenter ω₀) ρ₁) :
    AnalyticAt ℝ (fun y => Rd.inputE κ D rev (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lvL y) (lvR y)) x := by
  cases rev
  · have : (fun y => Rd.inputE κ D false (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lvL y) (lvR y)) =
        fun _ => 0 := by
      ext y; simp only [AnnularResidual.inputE, Bool.false_eq_true, ↓reduceIte]
    rw [this]
    exact analyticAt_const
  · have hdQE := dQE_analytic L0 Rd κ D lq lp hlq hlp hqmem hpmem
    have : (fun y => Rd.inputE κ D true (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lvL y) (lvR y)) =
        (fun y => lvR y - lvL y + κ * D * Rd.dQE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y)) := by
      ext y; simp only [AnnularResidual.inputE, ↓reduceIte]
    rw [this]
    exact (hlvR.sub hlvL).add (analyticAt_const.mul hdQE)

private theorem outputE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ) (D : ℕ) (rev : Bool)
    (lq lp lvL lvR : LP → ℝ) {x : LP} (hlq : AnalyticAt ℝ lq x) (hlp : AnalyticAt ℝ lp x)
    (hlvL : AnalyticAt ℝ lvL x) (hlvR : AnalyticAt ℝ lvR x)
    (hqmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lq x) ∈ ball (readCenter ω₀) ρ₁)
    (hpmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lp x) ∈ ball (readCenter ω₀) ρ₁) :
    AnalyticAt ℝ (fun y => Rd.outputE κ D rev (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lvL y) (lvR y)) x := by
  cases rev
  · have hdQE := dQE_analytic L0 Rd κ D lq lp hlq hlp hqmem hpmem
    have : (fun y => Rd.outputE κ D false (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lvL y) (lvR y)) =
        (fun y => lvR y - lvL y - κ * D * Rd.dQE κ D (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y)) := by
      ext y; simp only [AnnularResidual.outputE, Bool.false_eq_true, ↓reduceIte]
    rw [this]
    exact (hlvR.sub hlvL).sub (analyticAt_const.mul hdQE)
  · have : (fun y => Rd.outputE κ D true (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) (lp y) (lvL y) (lvR y)) =
        fun _ => 0 := by
      ext y; simp only [AnnularResidual.outputE, ↓reduceIte]
    rw [this]
    exact analyticAt_const

private theorem kargsE_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ) {D : ℕ} (hD : 0 < D) (rev : Bool)
    (lq lp lvL lvR : LP → ℝ) {x : LP} (hlq : AnalyticAt ℝ lq x) (hlp : AnalyticAt ℝ lp x)
    (hlvL : AnalyticAt ℝ lvL x) (hlvR : AnalyticAt ℝ lvR x)
    (hqmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lq x) ∈ ball (readCenter ω₀) ρ₁)
    (hpmem : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lp x) ∈ ball (readCenter ω₀) ρ₁)
    (hB_pos : 0 < κ * rdB L0 N.profiles.count N.factor.ordinaryCount x)
    (hratio_pos : 0 < Rd.ratioE κ D (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x) (lq x) (lp x)) :
    AnalyticAt ℝ (fun y => Rd.kargsE κ D rev (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y)
      (lq y) (lp y) (lvL y) (lvR y)) x := by
  have hact : AnalyticAt ℝ (fun y => Rd.actE κ (rdB L0 _ _ y) (rdC L0 _ _ y) (rdO L0 _ _ y) (lq y) / (D : ℝ)) x :=
    (actE_analytic L0 Rd κ lq hlq hqmem).div_const
  have houter := outerE_analytic L0 Rd κ D lq lp hlq hlp hqmem hpmem
  have hdelta := deltaE_analytic L0 Rd lq hlq hqmem
  have hslow := slowE_analytic L0 Rd κ hD lq lp lvL hlq hlp hlvL hqmem hpmem hB_pos hratio_pos
  have hleft := leftE_analytic L0 Rd κ D rev lq lp lvL hlq hlp hlvL hqmem hpmem
  have hright := rightE_analytic L0 Rd κ hD rev lq lp lvL hlq hlp hlvL hqmem hpmem hB_pos hratio_pos
  have hinput := inputE_analytic L0 Rd κ D rev lq lp lvL lvR hlq hlp hlvL hlvR hqmem hpmem
  have hO : AnalyticAt ℝ (fun y => rdO L0 N.profiles.count N.factor.ordinaryCount y) x :=
    AnalyticAt.pi fun l => rdO_analytic L0 N.profiles.count N.factor.ordinaryCount l x
  refine ((additiveLayout (N.profiles.count + 1) N.profiles.count N.profiles.count
    N.factor.ordinaryCount).symm.toContinuousLinearMap.analyticAt _).comp ?_
  exact AnalyticAt.prod hact (AnalyticAt.prod houter (AnalyticAt.prod hdelta
    (AnalyticAt.prod hslow (AnalyticAt.prod hleft (AnalyticAt.prod hright (AnalyticAt.prod hinput hO))))))

/- Proof sketch. Template: BoxKernels/SimpleNonzero/Additive/Raw.lean (`nzKargs_analytic`) and
Long/LongPresentation.lean (`kargs_analytic`, `posSet_open`, `trimSet_open`).
On `posSet` the four logarithmic readings are analytic (`LongLetterData.lg_analytic`), and
`rdB`, `rdC`, `rdO` are coordinates. `readIn N O C lg` is analytic in `(O, C, lg)` (each slot a
coordinate, `C_j * exp (a_j * lg)`, or `0`). On `addPre0` both reading points lie in
`ball (readCenter ω₀) (ρ₁/2) ⊆ ball (readCenter ω₀) ρ₁`, where `Rd.read_analytic` gives
analyticity of `actRe`, `restRe`, `logActRe`, `shPowRe c` and `actRe ≥ 1/4`; since `lgIn`, `lgOut`
are `lgL`/`lgR` by cases on `rev`, both inner and outer reading points are in that ball. Hence
`actE`, `gamE`, `outerE`, `dQE`, `slotE`, `deltaE` (`actRe ≠ 0`) are analytic, and with
`0 < κ * B`, `0 < D`: `actE κ B C O lg = κ B e^{lg} actRe > 0`, so `ratioE` is analytic; on `addPre`
the ratio is within `1/2` of `1`, hence positive, and `powE` is analytic
(`Real.rpow` at a positive base: `analyticAt_rpow_const`/`rpow_analyticAt_of_pos`).
`kargsE` is the continuous linear equivalence `(additiveLayout …).symm` applied to an analytic
tuple (`ContinuousLinearEquiv.analyticAt`, `AnalyticAt.prod`, `AnalyticAt.pi`, `Fin.snoc`/`if`
by cases). `addPre0` is open (`posSet_open`, continuity on `posSet`, `isOpen_lt`), and `addPre` is
the intersection of `addPre0` with preimages of open sets under functions continuous on
`addPre0` (`ContinuousOn.isOpen_inter_preimage`). The output is analytic on `addPre0`
(it reads `dQE` and the logarithmic states). -/
/-- Residual additive letters: openness of the base sets and analyticity of the
kernel arguments and the output. -/
theorem AnnularResidual.addLetter_analytic (Rd : AnnResidual N ω₀ ρ₁ ρ₃ M C) (κ : ℝ)
    {D : ℕ} (hD : 0 < D) (rev : Bool) (Cw : ℝ) :
    IsOpen (addPre0 L0 i j ω₀ ρ₁ κ) ∧ IsOpen (Rd.addPre L0 i j κ D rev Cw) ∧
      (∀ x ∈ Rd.addPre L0 i j κ D rev Cw, AnalyticAt ℝ (Rd.addKargs L0 i j κ D rev) x) ∧
      ∀ x ∈ addPre0 L0 i j ω₀ ρ₁ κ, AnalyticAt ℝ (Rd.addOutput L0 i j κ D rev) x := by
  have hop0 : IsOpen (addPre0 L0 i j ω₀ ρ₁ κ) := by
    let S0 := LongLetterData.posSet L0 (r := N.profiles.count) (k := N.factor.ordinaryCount) i j
    have hS0_open : IsOpen S0 := LongLetterData.posSet_open L0 i j
    let fL : LP → Space (N.factor.ordinaryCount + N.profiles.count) := fun x =>
      readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (LongLetterData.lgL L0 i x)
    let fR : LP → Space (N.factor.ordinaryCount + N.profiles.count) := fun x =>
      readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (LongLetterData.lgR L0 j x)
    let fB : LP → ℝ := fun x => κ * rdB L0 N.profiles.count N.factor.ordinaryCount x
    have hcL : ContinuousOn fL S0 := fun x hx =>
      (readIn_analytic L0 _ (LongLetterData.lg_analytic L0 i j hx).1).continuousAt.continuousWithinAt
    have hcR : ContinuousOn fR S0 := fun x hx =>
      (readIn_analytic L0 _ (LongLetterData.lg_analytic L0 i j hx).2.2.1).continuousAt.continuousWithinAt
    have hcB : ContinuousOn fB S0 := fun x _ =>
      (analyticAt_const.mul (rdB_analytic L0 _ _ x)).continuousAt.continuousWithinAt
    have hball_open : IsOpen (ball (readCenter (r := N.profiles.count) ω₀) (ρ₁ / 2)) := Metric.isOpen_ball
    have h1 := hcL.isOpen_inter_preimage hS0_open hball_open
    have h2 := (hcR.mono (inter_subset_left : S0 ∩ fL ⁻¹' ball (readCenter ω₀) (ρ₁ / 2) ⊆ S0)).isOpen_inter_preimage
      h1 hball_open
    have h3 := (hcB.mono fun x hx => hx.1.1).isOpen_inter_preimage h2 (isOpen_Ioi (a := (0 : ℝ)))
    convert h3 using 1
    ext x
    simp only [addPre0, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ioi, fL, fR, fB]
    tauto
  have hop_pre : IsOpen (Rd.addPre L0 i j κ D rev Cw) := by
    let U0 := addPre0 L0 i j ω₀ ρ₁ κ
    let g1 : LP → ℝ := fun x => κ * rdB L0 N.profiles.count N.factor.ordinaryCount x *
      Real.exp (LongLetterData.lgL L0 i x)
    let g2 : LP → ℝ := fun x => κ * rdB L0 N.profiles.count N.factor.ordinaryCount x *
      Real.exp (LongLetterData.lgR L0 j x)
    let g3 : LP → ℝ := fun x => Rd.actE κ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x) (lgOut L0 i j (N := N) rev x) -
      Rd.actE κ (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x) (lgIn L0 i j (N := N) rev x)
    let g4 : LP → ℝ := fun x => Rd.ratioE κ D (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
      (lgIn L0 i j (N := N) rev x) (lgOut L0 i j (N := N) rev x)
    have hg1 : ∀ x ∈ U0, AnalyticAt ℝ g1 x := fun x hx =>
      (analyticAt_const.mul (rdB_analytic L0 _ _ x)).mul (analyticAt_rexp.comp (LongLetterData.lg_analytic L0 i j hx.1).1)
    have hg2 : ∀ x ∈ U0, AnalyticAt ℝ g2 x := fun x hx =>
      (analyticAt_const.mul (rdB_analytic L0 _ _ x)).mul (analyticAt_rexp.comp (LongLetterData.lg_analytic L0 i j hx.1).2.2.1)
    have hg3 : ∀ x ∈ U0, AnalyticAt ℝ g3 x := by
      intro x hx
      obtain ⟨hlgL, -, hlgR, -⟩ := LongLetterData.lg_analytic L0 i j hx.1
      have hIn_an : AnalyticAt ℝ (lgIn L0 i j (N := N) rev) x := by
        cases rev
        · have : lgIn L0 i j (N := N) false = LongLetterData.lgL L0 i := by ext y; rfl
          rw [this]; exact hlgL
        · have : lgIn L0 i j (N := N) true = LongLetterData.lgR L0 j := by ext y; rfl
          rw [this]; exact hlgR
      have hOut_an : AnalyticAt ℝ (lgOut L0 i j (N := N) rev) x := by
        cases rev
        · have : lgOut L0 i j (N := N) false = LongLetterData.lgR L0 j := by ext y; rfl
          rw [this]; exact hlgR
        · have : lgOut L0 i j (N := N) true = LongLetterData.lgL L0 i := by ext y; rfl
          rw [this]; exact hlgL
      have hIn_ball : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lgIn L0 i j (N := N) rev x) ∈
          ball (readCenter (r := N.profiles.count) ω₀) ρ₁ := by
        cases rev
        · have : lgIn L0 i j (N := N) false x = LongLetterData.lgL L0 i x := rfl
          rw [this]; exact ball_half_subset_ball _ hx.2.1
        · have : lgIn L0 i j (N := N) true x = LongLetterData.lgR L0 j x := rfl
          rw [this]; exact ball_half_subset_ball _ hx.2.2.1
      have hOut_ball : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lgOut L0 i j (N := N) rev x) ∈
          ball (readCenter (r := N.profiles.count) ω₀) ρ₁ := by
        cases rev
        · have : lgOut L0 i j (N := N) false x = LongLetterData.lgR L0 j x := rfl
          rw [this]; exact ball_half_subset_ball _ hx.2.2.1
        · have : lgOut L0 i j (N := N) true x = LongLetterData.lgL L0 i x := rfl
          rw [this]; exact ball_half_subset_ball _ hx.2.1
      have hactOut := actE_analytic L0 Rd κ (lgOut L0 i j (N := N) rev) hOut_an hOut_ball
      have hactIn := actE_analytic L0 Rd κ (lgIn L0 i j (N := N) rev) hIn_an hIn_ball
      exact hactOut.sub hactIn
    have hg4 : ∀ x ∈ U0, AnalyticAt ℝ g4 x := by
      intro x hx
      obtain ⟨hlgL, -, hlgR, -⟩ := LongLetterData.lg_analytic L0 i j hx.1
      have hIn_an : AnalyticAt ℝ (lgIn L0 i j (N := N) rev) x := by
        cases rev
        · have : lgIn L0 i j (N := N) false = LongLetterData.lgL L0 i := by ext y; rfl
          rw [this]; exact hlgL
        · have : lgIn L0 i j (N := N) true = LongLetterData.lgR L0 j := by ext y; rfl
          rw [this]; exact hlgR
      have hOut_an : AnalyticAt ℝ (lgOut L0 i j (N := N) rev) x := by
        cases rev
        · have : lgOut L0 i j (N := N) false = LongLetterData.lgR L0 j := by ext y; rfl
          rw [this]; exact hlgR
        · have : lgOut L0 i j (N := N) true = LongLetterData.lgL L0 i := by ext y; rfl
          rw [this]; exact hlgL
      have hIn_ball : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lgIn L0 i j (N := N) rev x) ∈
          ball (readCenter (r := N.profiles.count) ω₀) ρ₁ := by
        cases rev
        · have : lgIn L0 i j (N := N) false x = LongLetterData.lgL L0 i x := rfl
          rw [this]; exact ball_half_subset_ball _ hx.2.1
        · have : lgIn L0 i j (N := N) true x = LongLetterData.lgR L0 j x := rfl
          rw [this]; exact ball_half_subset_ball _ hx.2.2.1
      have hOut_ball : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lgOut L0 i j (N := N) rev x) ∈
          ball (readCenter (r := N.profiles.count) ω₀) ρ₁ := by
        cases rev
        · have : lgOut L0 i j (N := N) false x = LongLetterData.lgR L0 j x := rfl
          rw [this]; exact ball_half_subset_ball _ hx.2.2.1
        · have : lgOut L0 i j (N := N) true x = LongLetterData.lgL L0 i x := rfl
          rw [this]; exact ball_half_subset_ball _ hx.2.1
      exact ratioE_analytic L0 Rd κ hD (lgIn L0 i j (N := N) rev) (lgOut L0 i j (N := N) rev)
        hIn_an hOut_an hIn_ball hOut_ball hx.2.2.2
    have hcg1 : ContinuousOn g1 U0 := fun x hx => (hg1 x hx).continuousAt.continuousWithinAt
    have hcg2 : ContinuousOn g2 U0 := fun x hx => (hg2 x hx).continuousAt.continuousWithinAt
    have hcg3 : ContinuousOn g3 U0 := fun x hx => (hg3 x hx).continuousAt.continuousWithinAt
    have hcg4 : ContinuousOn g4 U0 := fun x hx => (hg4 x hx).continuousAt.continuousWithinAt
    have hU1 := hcg1.isOpen_inter_preimage hop0 (isOpen_Ioi (a := Cw))
    have hU2 := (hcg2.mono (inter_subset_left : U0 ∩ g1 ⁻¹' Ioi Cw ⊆ U0)).isOpen_inter_preimage
      hU1 (isOpen_Ioi (a := Cw))
    have hU3 := (hcg3.mono fun x hx => hx.1.1).isOpen_inter_preimage hU2 (isOpen_Ioi (a := (0 : ℝ)))
    have hball12 : IsOpen (ball (1 : ℝ) (1 / 2)) := Metric.isOpen_ball
    have hU4 := (hcg4.mono fun x hx => hx.1.1.1).isOpen_inter_preimage hU3 hball12
    convert hU4 using 1
    ext x
    simp only [AnnularResidual.addPre, mem_inter_iff, mem_setOf_eq, mem_preimage,
      mem_Ioi, Metric.mem_ball, Real.dist_eq, sub_pos, g1, g2, g3, g4]
    tauto
  have hkargs : ∀ x ∈ Rd.addPre L0 i j κ D rev Cw, AnalyticAt ℝ (Rd.addKargs L0 i j κ D rev) x := by
    intro x hx
    have hx0 := hx.1
    obtain ⟨hlgL, hlvL, hlgR, hlvR⟩ := LongLetterData.lg_analytic L0 i j hx0.1
    have hIn_an : AnalyticAt ℝ (lgIn L0 i j (N := N) rev) x := by
      cases rev
      · have : lgIn L0 i j (N := N) false = LongLetterData.lgL L0 i := by ext y; rfl
        rw [this]; exact hlgL
      · have : lgIn L0 i j (N := N) true = LongLetterData.lgR L0 j := by ext y; rfl
        rw [this]; exact hlgR
    have hOut_an : AnalyticAt ℝ (lgOut L0 i j (N := N) rev) x := by
      cases rev
      · have : lgOut L0 i j (N := N) false = LongLetterData.lgR L0 j := by ext y; rfl
        rw [this]; exact hlgR
      · have : lgOut L0 i j (N := N) true = LongLetterData.lgL L0 i := by ext y; rfl
        rw [this]; exact hlgL
    have hIn_ball : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lgIn L0 i j (N := N) rev x) ∈
        ball (readCenter (r := N.profiles.count) ω₀) ρ₁ := by
      cases rev
      · have : lgIn L0 i j (N := N) false x = LongLetterData.lgL L0 i x := rfl
        rw [this]; exact ball_half_subset_ball _ hx0.2.1
      · have : lgIn L0 i j (N := N) true x = LongLetterData.lgR L0 j x := rfl
        rw [this]; exact ball_half_subset_ball _ hx0.2.2.1
    have hOut_ball : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lgOut L0 i j (N := N) rev x) ∈
        ball (readCenter (r := N.profiles.count) ω₀) ρ₁ := by
      cases rev
      · have : lgOut L0 i j (N := N) false x = LongLetterData.lgR L0 j x := rfl
        rw [this]; exact ball_half_subset_ball _ hx0.2.2.1
      · have : lgOut L0 i j (N := N) true x = LongLetterData.lgL L0 i x := rfl
        rw [this]; exact ball_half_subset_ball _ hx0.2.1
    have hratio_pos : 0 < Rd.ratioE κ D (rdB L0 _ _ x) (rdC L0 _ _ x) (rdO L0 _ _ x)
        (lgIn L0 i j (N := N) rev x) (lgOut L0 i j (N := N) rev x) := by
      have hlt := (abs_lt.mp hx.2.2.2.2).1
      linarith
    exact kargsE_analytic L0 Rd κ hD rev (lgIn L0 i j (N := N) rev) (lgOut L0 i j (N := N) rev)
      (LongLetterData.lvL L0 i) (LongLetterData.lvR L0 j) hIn_an hOut_an hlvL hlvR
      hIn_ball hOut_ball hx0.2.2.2 hratio_pos
  have houtput : ∀ x ∈ addPre0 L0 i j ω₀ ρ₁ κ, AnalyticAt ℝ (Rd.addOutput L0 i j κ D rev) x := by
    intro x hx
    obtain ⟨hlgL, hlvL, hlgR, hlvR⟩ := LongLetterData.lg_analytic L0 i j hx.1
    have hIn_an : AnalyticAt ℝ (lgIn L0 i j (N := N) rev) x := by
      cases rev
      · have : lgIn L0 i j (N := N) false = LongLetterData.lgL L0 i := by ext y; rfl
        rw [this]; exact hlgL
      · have : lgIn L0 i j (N := N) true = LongLetterData.lgR L0 j := by ext y; rfl
        rw [this]; exact hlgR
    have hOut_an : AnalyticAt ℝ (lgOut L0 i j (N := N) rev) x := by
      cases rev
      · have : lgOut L0 i j (N := N) false = LongLetterData.lgR L0 j := by ext y; rfl
        rw [this]; exact hlgR
      · have : lgOut L0 i j (N := N) true = LongLetterData.lgL L0 i := by ext y; rfl
        rw [this]; exact hlgL
    have hIn_ball : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lgIn L0 i j (N := N) rev x) ∈
        ball (readCenter (r := N.profiles.count) ω₀) ρ₁ := by
      cases rev
      · have : lgIn L0 i j (N := N) false x = LongLetterData.lgL L0 i x := rfl
        rw [this]; exact ball_half_subset_ball _ hx.2.1
      · have : lgIn L0 i j (N := N) true x = LongLetterData.lgR L0 j x := rfl
        rw [this]; exact ball_half_subset_ball _ hx.2.2.1
    have hOut_ball : readIn N (rdO L0 _ _ x) (rdC L0 _ _ x) (lgOut L0 i j (N := N) rev x) ∈
        ball (readCenter (r := N.profiles.count) ω₀) ρ₁ := by
      cases rev
      · have : lgOut L0 i j (N := N) false x = LongLetterData.lgR L0 j x := rfl
        rw [this]; exact ball_half_subset_ball _ hx.2.2.1
      · have : lgOut L0 i j (N := N) true x = LongLetterData.lgL L0 i x := rfl
        rw [this]; exact ball_half_subset_ball _ hx.2.1
    exact outputE_analytic L0 Rd κ D rev (lgIn L0 i j (N := N) rev) (lgOut L0 i j (N := N) rev)
      (LongLetterData.lvL L0 i) (LongLetterData.lvR L0 j) hIn_an hOut_an hlvL hlvR hIn_ball hOut_ball
  exact ⟨hop0, hop_pre, hkargs, houtput⟩

end Hilbert16.PowerAnnuli
