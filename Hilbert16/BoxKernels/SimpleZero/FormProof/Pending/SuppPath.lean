import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.BranchData
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.RealizedGap
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.TubeOpen
import Hilbert16.BoxKernels.SimpleZero.FormProof.RootHyp
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Branch readings: `brSupp_path`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε} {ρ₁ ρ₂ M₁ C₁ : ℝ} {ω₀ : Space N.factor.ordinaryCount} {ζ₀ : ℝ}

namespace ZeroLinearization

variable (L : ZeroLinearization N.factor.field.value N.profiles.clockPower (complexify ω₀) ζ₀
  ρ₁ ρ₂ M₁ C₁)

/-
Proof sketch:
Along the path the parameter `p = A.parameter V` is fixed, so the ordinary block
is constant (`< 3ρ₁/4` from the start) and the profiles stay below `ε < profRad`
(`realized_prof_norm`). The map `s ↦ |z(s) - rRoot(arg(s))|` is continuous on
`Icc start finish` (chart coordinates continuous along the solution, `rRoot`
continuous). By `realized_gap` its values avoid `[ε, 2ρ₂]`; it is `< ρ₂/2`, hence `< ε`,
at `start`. The set where it is `< ε` is relatively clopen in the connected interval
(`isPreconnected_Icc`), so it is everything; thus every point is in `brSupp`.
-/
/-- Actual paths starting on the branch stay on it. -/
theorem brSupp_path (F : TerminalAnalyticFrame) (hsimple : SimpleRootHyp F N)
    (hεR : ε ≤ N.factor.radius)
    (hε : 4 * C₁ * ε < ρ₂) (hε₁ : 2 * ε < ρ₁) (hC₁ : 1 ≤ C₁)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hreg : ∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region)
    (h0 : Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ L.brSupp) :
    ∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ L.brSupp := by
  intro s hs
  let p : Space a := A.parameter V
  let x : ℝ → Space (a + 2) := fun t => Fin.append p (planeCoordinates (curve t))
  let chart : ℝ → Plane := fun t => chartAlong P V curve t
  let arg : ℝ → Space (N.factor.ordinaryCount + N.profiles.count + 1) :=
    fun t => boxArg N p (chart t)
  let state : ℝ → ℝ := fun t => (chart t).2
  let gap : ℝ → ℝ := fun t => |state t - L.rRoot (arg t)|
  have hstartIcc : start ∈ Icc start finish :=
    ⟨le_rfl, le_trans hs.1 hs.2⟩
  have hstartData : x start ∈ P.region ∧ arg start ∈ L.tube (3 * ρ₁ / 4) := by
    simpa [brSupp, x, arg, chart, p, chartAlong, append_castAdd_param] using h0
  rcases hstartData with ⟨hxstart₀, htube₀⟩
  change ‖argOrd (arg start) - ω₀‖ < 3 * ρ₁ / 4 ∧
      ‖argProf (arg start)‖ < profRad ρ₁ ρ₂ C₁ ∧
      |arg start (Fin.last _) - L.rRoot (arg start)| < ρ₂ / 2 at htube₀
  rcases htube₀ with ⟨hord₀, hprof₀, hgap₀⟩
  have hOrd : ‖N.factor.ordinary p - ω₀‖ < 3 * ρ₁ / 4 := by
    simpa [arg, boxArg_ord] using hord₀
  have hgap₀' : gap start < ρ₂ / 2 := by
    simpa [gap, state, arg, chart, boxArg_last] using hgap₀
  have hρ₁ : 0 < ρ₁ := by
    have hn : 0 ≤ ‖N.factor.ordinary p - ω₀‖ := norm_nonneg _
    nlinarith
  have hρ₂ : 0 < ρ₂ := by
    have hn : 0 ≤ gap start := abs_nonneg _
    linarith
  have hOrdBase : ‖N.factor.ordinary p - ω₀‖ < ρ₁ := by
    nlinarith
  have hstartGap : gap start < ε ∨ 2 * ρ₂ < gap start := by
    have h := L.realized_gap F hsimple hεR hε hε₁ hC₁
      (x := x start) (hreg start hstartIcc) (by simpa [x, p, append_castAdd_param] using hOrdBase)
    simpa [gap, state, arg, chart, x, p, chartAlong, append_castAdd_param] using h
  have hgapStartLt : gap start < ε := by
    rcases hstartGap with hlt | hfar
    · exact hlt
    · linarith
  have hεpos : 0 < ε := by
    have hn : 0 ≤ gap start := abs_nonneg _
    linarith
  have hεrho₁ : ε < ρ₁ / 2 := by
    linarith
  have hmulSmall : ε * (2 * C₁) < ρ₂ := by
    have hCpos : 0 < C₁ := lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) hC₁
    have hscale : 2 * C₁ * ε < 4 * C₁ * ε := by
      nlinarith [mul_pos (show (0 : ℝ) < 2 by norm_num)
        (mul_pos hCpos hεpos)]
    calc
      ε * (2 * C₁) = 2 * C₁ * ε := by ring
      _ < 4 * C₁ * ε := hscale
      _ < ρ₂ := hε
  have hεrho₂ : ε < ρ₂ / 2 := by
    have hscale : 2 * ε ≤ 2 * C₁ * ε := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
        (mul_nonneg (show (0 : ℝ) ≤ C₁ - 1 by linarith) hεpos.le)]
    linarith
  have hεprof₂ : ε < ρ₂ / (2 * C₁) := by
    apply (lt_div_iff₀ (by positivity : 0 < 2 * C₁)).2
    nlinarith [hmulSmall]
  have hεprof : ε < profRad ρ₁ ρ₂ C₁ := by
    unfold profRad
    exact lt_min hεrho₁ hεprof₂
  have hεbelow₂ρ : ε < 2 * ρ₂ := by
    linarith

  have hchartAt : ∀ t ∈ Icc start finish, ContinuousAt chart t := by
    intro t ht
    have hcurve : ContinuousAt curve t := (hγ t ht).continuousAt
    have hcoord : ContinuousAt
        (fun z : Plane => P.coordinate (Fin.append p (planeCoordinates z))) (curve t) :=
      (P.coordinate_analytic p).continuousOn.continuousAt
        ((P.region_fiber_open p).mem_nhds (hreg t ht))
    change ContinuousAt
      ((fun z : Plane => P.coordinate (Fin.append p (planeCoordinates z))) ∘ curve) t
    exact hcoord.comp hcurve
  have hchartOn : ContinuousOn chart (Icc start finish) := by
    intro t ht
    exact (hchartAt t ht).continuousWithinAt
  have hτAt (t : ℝ) (ht : t ∈ Icc start finish) :
      ContinuousAt (fun u => (chart u).1) t :=
    continuous_fst.continuousAt.comp (hchartAt t ht)
  have hstateOn : ContinuousOn state (Icc start finish) := by
    exact continuous_snd.comp_continuousOn hchartOn
  let profiles : ℝ → Space N.profiles.count :=
    fun t => N.profiles.value p (chart t).1 1
  have hprofilesOn : ContinuousOn profiles (Icc start finish) := by
    apply continuousOn_pi.2
    intro j t ht
    have hτpos : 0 < (chart t).1 := P.positive_clock (x t) (hreg t ht)
    have hpChart : ContinuousAt (fun y : Plane => Real.rpow y.1
        (N.profiles.clockPower j : ℝ)) (chart t) :=
      (Real.continuousAt_rpow_const ((chart t).1)
        (N.profiles.clockPower j : ℝ) (Or.inl hτpos.ne')).comp continuous_fst.continuousAt
    have hp := hpChart.comp (hchartAt t ht)
    have hprod : ContinuousAt
        (fun u => N.profiles.coefficient j p * Real.rpow (chart u).1
          (N.profiles.clockPower j : ℝ)) t := continuousAt_const.mul hp
    have hvalue : ContinuousAt (fun u => profiles u j) t := by
      simpa [profiles, ScalarProfiles.value] using hprod
    exact hvalue.continuousWithinAt
  have hargsOn : ContinuousOn
      (fun t => N.factor.arguments p (profiles t) (state t)) (Icc start finish) := by
    have hOrdOn : ContinuousOn (fun _ : ℝ => N.factor.ordinary p) (Icc start finish) :=
      continuousOn_const
    have hfirst : ContinuousOn
        (fun t => Fin.append (N.factor.ordinary p) (profiles t)) (Icc start finish) :=
      (Fin.continuous_append N.factor.ordinaryCount N.profiles.count).comp_continuousOn
        (hOrdOn.prodMk hprofilesOn)
    have hstateFin : ContinuousOn (fun t (_ : Fin 1) => state t) (Icc start finish) :=
      continuousOn_pi.2 (fun _ => hstateOn)
    have hboth : ContinuousOn
        (fun t => Fin.append (Fin.append (N.factor.ordinary p) (profiles t))
          (fun _ : Fin 1 => state t)) (Icc start finish) :=
      (Fin.continuous_append (N.factor.ordinaryCount + N.profiles.count) 1).comp_continuousOn
        (hfirst.prodMk hstateFin)
    simpa [ScalarFactor.arguments] using hboth
  have hcomplexify : Continuous (@complexify (N.factor.ordinaryCount + N.profiles.count + 1)) := by
    apply continuous_pi
    intro i
    exact Complex.continuous_ofReal.comp (continuous_apply i)
  have hcomplexArgs : ContinuousOn (fun t => complexify (arg t)) (Icc start finish) := by
    simpa [Function.comp_def, arg, boxArg, profiles, state, chart] using
      hcomplexify.comp_continuousOn hargsOn
  have hargInBase : Set.MapsTo (fun t => complexify (arg t)) (Icc start finish)
      (baseBoxC (complexify ω₀) ρ₁) := by
    intro t ht
    apply complexify_mem_baseBoxC
    · simpa [arg, boxArg_ord] using hOrdBase
    · have hprof := realized_prof_norm (N := N) (hreg t ht) hεpos
      have hprofρ : ε < ρ₁ := by linarith
      exact lt_trans (by simpa [arg, chart, p, chartAlong, append_castAdd_param] using hprof) hprofρ
  have hrootOn : ContinuousOn
      (fun t => (L.root (complexify (arg t))).re) (Icc start finish) :=
    Complex.continuous_re.comp_continuousOn
      (L.root_analytic.continuousOn.comp hcomplexArgs hargInBase)
  have hgapOn : ContinuousOn gap (Icc start finish) := by
    change ContinuousOn (fun t => |state t - (L.root (complexify (arg t))).re|)
      (Icc start finish)
    exact (hstateOn.sub hrootOn).abs
  have hgapCases : ∀ t ∈ Icc start finish, gap t < ε ∨ 2 * ρ₂ < gap t := by
    intro t ht
    have h := L.realized_gap F hsimple hεR hε hε₁ hC₁
      (x := x t) (hreg t ht) (by simpa [x, p, append_castAdd_param] using hOrdBase)
    simpa [gap, state, arg, chart, x, p, chartAlong, append_castAdd_param] using h
  have hgapS : gap s < ε := by
    rcases hgapCases s hs with hlt | hfar
    · exact hlt
    · have hgapSub : ContinuousOn gap (Icc start s) :=
        hgapOn.mono (by
          intro t ht
          exact ⟨ht.1, le_trans ht.2 hs.2⟩)
      have hεIn : ε ∈ Icc (gap start) (gap s) :=
        ⟨le_of_lt hgapStartLt, le_of_lt (lt_trans hεbelow₂ρ hfar)⟩
      have hεImage : ε ∈ gap '' Icc start s :=
        intermediate_value_Icc hs.1 hgapSub hεIn
      rcases hεImage with ⟨t, ht, hteq⟩
      have htfin : t ∈ Icc start finish := ⟨ht.1, le_trans ht.2 hs.2⟩
      have hcases := hgapCases t htfin
      rw [hteq] at hcases
      rcases hcases with hlt | hfar'
      · exact False.elim ((lt_irrefl ε) hlt)
      · exact False.elim (by linarith)
  have hgapTube : gap s < ρ₂ / 2 := lt_trans hgapS hεrho₂
  have hprofS : ‖argProf (arg s)‖ < profRad ρ₁ ρ₂ C₁ := by
    exact lt_trans (by simpa [arg, chart, p, chartAlong, append_castAdd_param] using
      realized_prof_norm (N := N) (hreg s hs) hεpos)
      hεprof
  have hOrdS : ‖argOrd (arg s) - ω₀‖ < 3 * ρ₁ / 4 := by
    simpa [arg, boxArg_ord] using hOrd
  have hargTarget :
      boxArg N (fun i => (Fin.append (A.parameter V) (planeCoordinates (curve s)))
        (Fin.castAdd 2 i))
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve s)))) = arg s := by
    rw [append_castAdd_param p (curve s)]
    rfl
  simp only [brSupp, Set.mem_setOf_eq]
  refine ⟨hreg s hs, ?_⟩
  rw [hargTarget]
  change ‖argOrd (arg s) - ω₀‖ < 3 * ρ₁ / 4 ∧
      ‖argProf (arg s)‖ < profRad ρ₁ ρ₂ C₁ ∧
      |arg s (Fin.last _) - L.rRoot (arg s)| < ρ₂ / 2
  refine ⟨hOrdS, hprofS, ?_⟩
  simpa [gap, state, arg, boxArg_last] using hgapTube

end ZeroLinearization

end Hilbert16.BoxKernels
