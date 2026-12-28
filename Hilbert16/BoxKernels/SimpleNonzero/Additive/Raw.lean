import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Family
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.BoxKernels.SimpleZero.MixSubarc
/-!
# Damped additive letters: raw kernel arguments

The kernel arguments of a damped additive letter as functions of the field
block `(B, C, O)` and the logarithmic clocks and chart states at the endpoint
of the inner action (`q`), the endpoint of the outer action (`p`) and the
input endpoint. At an endpoint with factor argument `w`,
`act = B (σ H₀(w)) e^{λ lg} h(w)^λ`, `γ = σ B e^{λ lg} R(w) / λ`,
`Y_j = C_j e^{r_j lg} h(w)^{r_j}`; the outer value is
`Q = p + γ_q (λ (lg_p - lg_q) + λ (log h_p - log h_q))`, `δ = γ_q / q`, the
negative powers are anchored at `q`, the positive ones at `Q` with the factor
`(Q/p)^{r_j/λ}`, and `γ/w` contributes `δ`.
Source: 10-terminal.tex:281–330.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.ScalarSubdivision Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

section Readings

variable (Fm : SimpleNonzeroForm N) (σ : ℝ)

/-- The action at an endpoint. -/
def nzAct (B : ℝ) (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount) (lg z : ℝ) : ℝ :=
  B * (σ * Fm.base (zArgLg N C O lg z)) *
    (Real.exp ((N.clockPower : ℝ) * lg) * Fm.shift (zArgLg N C O lg z) ^ (N.clockPower : ℝ))

/-- The invariant `γ` at an endpoint. -/
def nzGam (B : ℝ) (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount) (lg z : ℝ) : ℝ :=
  σ * B * Real.exp ((N.clockPower : ℝ) * lg) * Fm.rest (zArgLg N C O lg z) / N.clockPower

/-- The profiles at an endpoint. -/
def nzY (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount) (lg z : ℝ) :
    Space N.profiles.count := fun j =>
  C j * Real.exp ((N.profiles.clockPower j : ℝ) * lg) *
    Fm.shift (zArgLg N C O lg z) ^ (N.profiles.clockPower j : ℝ)

/-- The logarithm of the shift at an endpoint. -/
def nzLogSh (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount) (lg z : ℝ) : ℝ :=
  Real.log (Fm.shift (zArgLg N C O lg z))

/-- The outer action value `Q`. -/
def nzOuter (B : ℝ) (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount)
    (lgl zl lgh zh : ℝ) : ℝ :=
  nzAct Fm σ B C O lgh zh + nzGam Fm σ B C O lgl zl *
    ((N.clockPower : ℝ) * (lgh - lgl) + (N.clockPower : ℝ) * (nzLogSh Fm C O lgh zh - nzLogSh Fm C O lgl zl))

/-- The slow amplitudes: negative powers anchored at the inner end, positive
powers at the outer value, and the ratio `δ` in the last slot. -/
def nzAmp (B : ℝ) (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount)
    (lgl zl lgh zh : ℝ) : Space (N.profiles.count + 1) :=
  Fin.snoc (fun j => if ((N.profiles.clockPower j / N.clockPower : ℚ)) < 0 then nzY Fm C O lgl zl j
      else nzY Fm C O lgh zh j *
        (nzOuter Fm σ B C O lgl zl lgh zh / nzAct Fm σ B C O lgh zh) ^
          (((N.profiles.clockPower j / N.clockPower : ℚ)) : ℝ))
    (nzGam Fm σ B C O lgl zl / nzAct Fm σ B C O lgl zl)

/-- The raw kernel arguments from the inner, outer and input endpoint readings. -/
def nzKargs (B : ℝ) (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount)
    (lgl zl lgh zh lgi zi : ℝ) : Space (addDim (N.profiles.count + 1) N.factor.ordinaryCount) :=
  addPoint (nzAct Fm σ B C O lgl zl) (nzOuter Fm σ B C O lgl zl lgh zh)
    (nzGam Fm σ B C O lgl zl / nzAct Fm σ B C O lgl zl) (nzAmp Fm σ B C O lgl zl lgh zh)
    (Fm.lin (zArgLg N C O lgi zi)) O

end Readings

section Analytic

variable (Fm : SimpleNonzeroForm N) (σ : ℝ)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem zArgLg_analytic' {C : X → Space N.profiles.count} {O : X → Space N.factor.ordinaryCount}
    {lg z : X → ℝ} {x : X} (hC : ∀ j, AnalyticAt ℝ (fun x => C x j) x)
    (hO : ∀ l, AnalyticAt ℝ (fun x => O x l) x) (hlg : AnalyticAt ℝ lg x) (hz : AnalyticAt ℝ z x) :
    AnalyticAt ℝ (fun x => zArgLg N (C x) (O x) (lg x) (z x)) x := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
    · simp only [zArgLg, mkArg, Fin.append_left]; exact hO l
    · simp only [zArgLg, mkArg, Fin.append_left, Fin.append_right]
      exact (hC jj).mul (analyticAt_rexp.comp (analyticAt_const.mul hlg))
  · simp only [zArgLg, mkArg, Fin.append_right]; exact hz

variable {B : X → ℝ} {C : X → Space N.profiles.count} {O : X → Space N.factor.ordinaryCount}
  {x : X} (hB : AnalyticAt ℝ B x) (hC : ∀ j, AnalyticAt ℝ (fun x => C x j) x)
  (hO : ∀ l, AnalyticAt ℝ (fun x => O x l) x)

include hB hC hO

theorem read_analytic' {f : Space (N.factor.ordinaryCount + N.profiles.count + 1) → ℝ}
    (hf : AnalyticOnNhd ℝ f Fm.dom) {lg z : X → ℝ} (hlg : AnalyticAt ℝ lg x)
    (hz : AnalyticAt ℝ z x) (hd : zArgLg N (C x) (O x) (lg x) (z x) ∈ Fm.dom) :
    AnalyticAt ℝ (fun x => f (zArgLg N (C x) (O x) (lg x) (z x))) x :=
  AnalyticAt.comp (g := f) (f := fun x => zArgLg N (C x) (O x) (lg x) (z x)) (hf _ hd)
    (zArgLg_analytic' hC hO hlg hz)

theorem shift_rpow_analytic (c : ℝ) {lg z : X → ℝ} (hlg : AnalyticAt ℝ lg x)
    (hz : AnalyticAt ℝ z x) (hd : zArgLg N (C x) (O x) (lg x) (z x) ∈ Fm.dom) :
    AnalyticAt ℝ (fun x => Fm.shift (zArgLg N (C x) (O x) (lg x) (z x)) ^ c) x :=
  AnalyticAt.comp (g := fun y => Real.rpow y c)
    (f := fun x => Fm.shift (zArgLg N (C x) (O x) (lg x) (z x)))
    (rpow_analyticAt_of_pos (Fm.shift_pos _ hd) c)
    (read_analytic' Fm hB hC hO Fm.shift_analytic hlg hz hd)

theorem nzAct_analytic {lg z : X → ℝ} (hlg : AnalyticAt ℝ lg x) (hz : AnalyticAt ℝ z x)
    (hd : zArgLg N (C x) (O x) (lg x) (z x) ∈ Fm.dom) :
    AnalyticAt ℝ (fun x => nzAct Fm σ (B x) (C x) (O x) (lg x) (z x)) x :=
  (hB.mul (analyticAt_const.mul (read_analytic' Fm hB hC hO Fm.base_analytic hlg hz hd))).mul
    ((analyticAt_rexp.comp (analyticAt_const.mul hlg)).mul
      (shift_rpow_analytic Fm hB hC hO _ hlg hz hd))

theorem nzGam_analytic {lg z : X → ℝ} (hlg : AnalyticAt ℝ lg x) (hz : AnalyticAt ℝ z x)
    (hd : zArgLg N (C x) (O x) (lg x) (z x) ∈ Fm.dom) :
    AnalyticAt ℝ (fun x => nzGam Fm σ (B x) (C x) (O x) (lg x) (z x)) x :=
  ((((analyticAt_const.mul hB).mul (analyticAt_rexp.comp (analyticAt_const.mul hlg))).mul
    (read_analytic' Fm hB hC hO Fm.rest_analytic hlg hz hd))).div_const

theorem nzLogSh_analytic {lg z : X → ℝ} (hlg : AnalyticAt ℝ lg x) (hz : AnalyticAt ℝ z x)
    (hd : zArgLg N (C x) (O x) (lg x) (z x) ∈ Fm.dom) :
    AnalyticAt ℝ (fun x => nzLogSh Fm (C x) (O x) (lg x) (z x)) x :=
  AnalyticAt.comp (g := Real.log) (f := fun x => Fm.shift (zArgLg N (C x) (O x) (lg x) (z x)))
    (analyticAt_log (Fm.shift_pos _ hd)) (read_analytic' Fm hB hC hO Fm.shift_analytic hlg hz hd)

theorem nzOuter_analytic {lgl zl lgh zh : X → ℝ} (hlgl : AnalyticAt ℝ lgl x)
    (hzl : AnalyticAt ℝ zl x) (hlgh : AnalyticAt ℝ lgh x) (hzh : AnalyticAt ℝ zh x)
    (hdl : zArgLg N (C x) (O x) (lgl x) (zl x) ∈ Fm.dom)
    (hdh : zArgLg N (C x) (O x) (lgh x) (zh x) ∈ Fm.dom) :
    AnalyticAt ℝ (fun x => nzOuter Fm σ (B x) (C x) (O x) (lgl x) (zl x) (lgh x) (zh x)) x :=
  (nzAct_analytic Fm σ hB hC hO hlgh hzh hdh).add
    ((nzGam_analytic Fm σ hB hC hO hlgl hzl hdl).mul
      ((analyticAt_const.mul (hlgh.sub hlgl)).add (analyticAt_const.mul
        ((nzLogSh_analytic Fm hB hC hO hlgh hzh hdh).sub (nzLogSh_analytic Fm hB hC hO hlgl hzl hdl)))))

theorem nzKargs_analytic {lgl zl lgh zh lgi zi : X → ℝ} (hlgl : AnalyticAt ℝ lgl x)
    (hzl : AnalyticAt ℝ zl x) (hlgh : AnalyticAt ℝ lgh x) (hzh : AnalyticAt ℝ zh x)
    (hlgi : AnalyticAt ℝ lgi x) (hzi : AnalyticAt ℝ zi x)
    (hdl : zArgLg N (C x) (O x) (lgl x) (zl x) ∈ Fm.dom)
    (hdh : zArgLg N (C x) (O x) (lgh x) (zh x) ∈ Fm.dom)
    (hdi : zArgLg N (C x) (O x) (lgi x) (zi x) ∈ Fm.dom)
    (hql : nzAct Fm σ (B x) (C x) (O x) (lgl x) (zl x) ≠ 0)
    (hph : nzAct Fm σ (B x) (C x) (O x) (lgh x) (zh x) ≠ 0)
    (hQp : 0 < nzOuter Fm σ (B x) (C x) (O x) (lgl x) (zl x) (lgh x) (zh x) /
      nzAct Fm σ (B x) (C x) (O x) (lgh x) (zh x)) :
    AnalyticAt ℝ (fun x => nzKargs Fm σ (B x) (C x) (O x) (lgl x) (zl x) (lgh x) (zh x)
      (lgi x) (zi x)) x := by
  have hq := nzAct_analytic Fm σ hB hC hO hlgl hzl hdl
  have hp := nzAct_analytic Fm σ hB hC hO hlgh hzh hdh
  have hg := nzGam_analytic Fm σ hB hC hO hlgl hzl hdl
  have hQ := nzOuter_analytic Fm σ hB hC hO hlgl hzl hlgh hzh hdl hdh
  have hδ := hg.div hq hql
  unfold nzKargs addPoint
  refine ((addEquiv _ _).symm.toContinuousLinearMap.analyticAt _).comp ?_
  refine hq.prod (hQ.prod (hδ.prod (AnalyticAt.prod ?_ ((read_analytic' Fm hB hC hO
    Fm.lin_analytic hlgi hzi hdi).prod (AnalyticAt.pi hO)))))
  refine AnalyticAt.pi fun m => ?_
  refine Fin.lastCases ?_ (fun jj => ?_) m
  · simp only [nzAmp, Fin.snoc_last]; exact hδ
  · simp only [nzAmp, Fin.snoc_castSucc]
    have hY : ∀ (lg z : X → ℝ), AnalyticAt ℝ lg x → AnalyticAt ℝ z x →
        zArgLg N (C x) (O x) (lg x) (z x) ∈ Fm.dom →
        AnalyticAt ℝ (fun x => nzY Fm (C x) (O x) (lg x) (z x) jj) x := fun lg z hlg hz hd =>
      ((hC jj).mul (analyticAt_rexp.comp (analyticAt_const.mul hlg))).mul
        (shift_rpow_analytic Fm hB hC hO _ hlg hz hd)
    split_ifs
    · exact hY lgl zl hlgl hzl hdl
    · exact (hY lgh zh hlgh hzh hdh).mul (AnalyticAt.comp (g := fun y => Real.rpow y _)
        (f := fun x => nzOuter Fm σ (B x) (C x) (O x) (lgl x) (zl x) (lgh x) (zh x) /
          nzAct Fm σ (B x) (C x) (O x) (lgh x) (zh x))
        (rpow_analyticAt_of_pos hQp _) (hQ.div hp hph))

end Analytic

end Hilbert16.BoxKernels
