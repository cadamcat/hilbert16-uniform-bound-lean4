import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3PathCalc
import Hilbert16.TerminalAnnuli.L3PathODE
import Hilbert16.TerminalAnnuli.L3ShiftDeriv
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3StraightData
import Hilbert16.TerminalAnnuli.L3Straighten
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# The straightened logarithmic atlas of a cell

Over a logarithmic chart atlas, with field-only ordinary and profile
functions and straightening data, the clock stays the logarithmic clock
while the state is shifted by the real part of the torus straightening.
The shift point is analytic (no division), the shift itself is analytic on
the half ball where the orbit average does not vanish, and the chart is
regular as soon as the slow profiles are small: the straightened
differential is `(1 + H̃') • dΥ₀` with `|H̃'| ≤ 1/2`. Coverage is
relativized to the charted cell pairs.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric Filter
open scoped Topology Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (C : LogChartAtlas P) {k r : ℕ} {S0 : Finset (Fin r)}
variable (ordF : Space a → Space k) (chiF : Space a → Space r)
variable (T : L3Setup k r S0)

/-- The extended parameter dimension. -/
abbrev l3ParamCount : ℕ := C.paramCount + (k + r)

/-- The extended parameter: chart parameter with ordinary and profile blocks. -/
def l3param (V : PolynomialVectorField) : Space (l3ParamCount C (k := k) (r := r)) :=
  Fin.append (C.param V) (Fin.append (ordF (A.parameter V)) (chiF (A.parameter V)))

section Blocks

variable {C ordF chiF}

def pblk (x : Space (l3ParamCount C (k := k) (r := r) + 2)) :
    Space (l3ParamCount C (k := k) (r := r)) :=
  blk1 _ 2 x

def eblk (x : Space (l3ParamCount C (k := k) (r := r) + 2)) : Space 2 :=
  blk2 _ 2 x

def cblk (x : Space (l3ParamCount C (k := k) (r := r) + 2)) : Space C.paramCount :=
  blk1 C.paramCount (k + r) (pblk x)

def oχblk (x : Space (l3ParamCount C (k := k) (r := r) + 2)) : Space (k + r) :=
  blk2 C.paramCount (k + r) (pblk x)

def ordBlk (x : Space (l3ParamCount C (k := k) (r := r) + 2)) : Space k :=
  blk1 k r (oχblk x)

def chiBlk (x : Space (l3ParamCount C (k := k) (r := r) + 2)) : Space r :=
  blk2 k r (oχblk x)

/-- The underlying chart point. -/
def cpt (x : Space (l3ParamCount C (k := k) (r := r) + 2)) :
    Space (C.paramCount + 2) :=
  Fin.append (cblk x) (eblk x)

theorem pblk_param (V : PolynomialVectorField) (e : Space 2) :
    pblk (Fin.append (l3param C ordF chiF V) e) = l3param C ordF chiF V := by
  simp [pblk, l3param]

theorem eblk_param (V : PolynomialVectorField) (e : Space 2) :
    eblk (Fin.append (l3param C ordF chiF V) e) = e := by
  simp [eblk]

theorem cblk_param (V : PolynomialVectorField) (e : Space 2) :
    cblk (Fin.append (l3param C ordF chiF V) e) = C.param V := by
  simp [cblk, pblk, l3param]

theorem ordBlk_param (V : PolynomialVectorField) (e : Space 2) :
    ordBlk (Fin.append (l3param C ordF chiF V) e) = ordF (A.parameter V) := by
  simp [ordBlk, oχblk, pblk, l3param]

theorem chiBlk_param (V : PolynomialVectorField) (e : Space 2) :
    chiBlk (Fin.append (l3param C ordF chiF V) e) = chiF (A.parameter V) := by
  simp [chiBlk, oχblk, pblk, l3param]

theorem cpt_param (V : PolynomialVectorField) (e : Space 2) :
    cpt (Fin.append (l3param C ordF chiF V) e) =
      Fin.append (C.param V) e := by
  simp [cpt, cblk_param, eblk_param]

end Blocks

section Functions

variable {C}

/-- The shift point of the straightened state. -/
def shiftpt (j : Fin C.count)
    (x : Space (l3ParamCount C (k := k) (r := r) + 2)) : ComplexSpace (k + S0.card) :=
  slowCurve (ordBlk x) (L3Setup.slowRestrictR (S0 := S0) (chiBlk x)) T.D T.Ws
    (C.state j (cpt x))

/-- The straightened clock (unchanged). -/
def l3clock (j : Fin C.count)
    (x : Space (l3ParamCount C (k := k) (r := r) + 2)) : ℝ :=
  C.clock j (cpt x)

/-- The straightened state. -/
def l3state (j : Fin C.count)
    (x : Space (l3ParamCount C (k := k) (r := r) + 2)) : ℝ :=
  C.state j (cpt x) +
    (stateShift T.F S0 T.D T.Ws (shiftpt T j x)).re

/-- Points whose slow coordinates are below `ε₀`. -/
def slowSmall (ε₀ : ℝ) : Set (ComplexSpace (k + S0.card)) :=
  {w | ∀ s : Fin S0.card, ‖w (Fin.natAdd k s)‖ < ε₀}

theorem slowSmall_open (ε₀ : ℝ) : IsOpen (slowSmall (k := k) (S0 := S0) ε₀) := by
  have e : slowSmall (k := k) (S0 := S0) ε₀ =
      ⋂ s : Fin S0.card, {w : ComplexSpace (k + S0.card) | ‖w (Fin.natAdd k s)‖ < ε₀} := by
    ext w; simp [slowSmall]
  rw [e]
  exact isOpen_iInter_of_finite fun s =>
    isOpen_lt (continuous_apply _).norm continuous_const

/-- The domain: chart membership with the shift point in the half ball and
slow profiles below `ε₀`. -/
def l3domain (ε₀ : ℝ) (j : Fin C.count) :
    Set (Space (l3ParamCount C (k := k) (r := r) + 2)) :=
  cpt ⁻¹' (C.domain j) ∩
    shiftpt T j ⁻¹' (ball (Fin.append T.o0 0) (T.δ / 2) ∩ slowSmall ε₀)

theorem cblk_analytic (x : Space (l3ParamCount C (k := k) (r := r) + 2)) :
    AnalyticAt ℝ (cblk (C := C) (k := k) (r := r)) x :=
  ((blk1 C.paramCount (k + r)).comp (blk1 _ 2)).analyticAt x

theorem eblk_analytic (x : Space (l3ParamCount C (k := k) (r := r) + 2)) :
    AnalyticAt ℝ (eblk (C := C) (k := k) (r := r)) x :=
  ((blk2 _ 2)).analyticAt x

theorem cpt_analytic (x : Space (l3ParamCount C (k := k) (r := r) + 2)) :
    AnalyticAt ℝ (cpt (C := C) (k := k) (r := r)) x :=
  genAppend_analytic (cblk_analytic x) (eblk_analytic x)

theorem cpt_continuous :
    Continuous (cpt (C := C) (k := k) (r := r)) :=
  continuous_iff_continuousAt.mpr fun x => (cpt_analytic x).continuousAt

theorem ordBlk_analytic (x : Space (l3ParamCount C (k := k) (r := r) + 2)) :
    AnalyticAt ℝ (ordBlk (C := C) (k := k) (r := r)) x :=
  ((blk1 k r).comp ((blk2 C.paramCount (k + r)).comp (blk1 _ 2))).analyticAt x

theorem chiBlk_analytic (x : Space (l3ParamCount C (k := k) (r := r) + 2)) :
    AnalyticAt ℝ (chiBlk (C := C) (k := k) (r := r)) x :=
  ((blk2 k r).comp ((blk2 C.paramCount (k + r)).comp (blk1 _ 2))).analyticAt x

theorem slowCurve_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o : E → Space k} {χs : E → Space S0.card} {vv : E → ℝ} {y : E}
    (D : ℕ) (Ws : Fin S0.card → ℤ)
    (ho : AnalyticAt ℝ o y) (hχ : AnalyticAt ℝ χs y) (hv : AnalyticAt ℝ vv y) :
    AnalyticAt ℝ (fun y => slowCurve (o y) (χs y) D Ws (vv y)) y := by
  unfold slowCurve
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun l => ?_) (fun s => ?_) i
  · simp only [complexify, Fin.append_left]
    exact (Complex.ofRealCLM.analyticAt _).comp (analyticAt_pi_iff.mp ho l)
  · simp only [complexify, Fin.append_right]
    refine (Complex.ofRealCLM.analyticAt _).comp ?_
    exact ((analyticAt_pi_iff.mp hχ s).mul
      ((analyticAt_const.mul hv).rexp'))

theorem χsBlk_analytic (x : Space (l3ParamCount C (k := k) (r := r) + 2)) :
    AnalyticAt ℝ (fun y => L3Setup.slowRestrictR (S0 := S0) (chiBlk y)) x := by
  refine (analyticAt_pi_iff.mpr fun s => ?_)
  have h := analyticAt_pi_iff.mp (chiBlk_analytic x)
    ((S0.orderIsoOfFin rfl s).1)
  simpa [L3Setup.slowRestrictR] using h

theorem shiftpt_analytic {j : Fin C.count}
    {x : Space (l3ParamCount C (k := k) (r := r) + 2)} (hc : cpt x ∈ C.domain j) :
    AnalyticAt ℝ (shiftpt T j) x := by
  have hv : AnalyticAt ℝ (fun x => C.state j (cpt x)) x :=
    ((C.state_analytic j _ hc).comp (cpt_analytic x))
  exact slowCurve_analyticAt T.D T.Ws (ordBlk_analytic x) (χsBlk_analytic x) hv

theorem shiftpt_analyticOn {j : Fin C.count} :
    AnalyticOnNhd ℝ (shiftpt T j) (cpt ⁻¹' (C.domain j)) :=
  fun _ hx => shiftpt_analytic T hx

theorem shiftpt_continuousOn {j : Fin C.count} :
    ContinuousOn (shiftpt T j) (cpt ⁻¹' (C.domain j)) := by
  intro x hx
  exact (shiftpt_analytic T hx).continuousAt.continuousWithinAt

theorem l3domain_open (ε₀ : ℝ) (j : Fin C.count) : IsOpen (l3domain T ε₀ j) := by
  unfold l3domain
  have hball : IsOpen (ball (Fin.append T.o0 (0 : ComplexSpace S0.card)) (T.δ / 2) ∩
      slowSmall ε₀) :=
    isOpen_ball.inter (slowSmall_open ε₀)
  exact ((shiftpt_continuousOn (T := T) (j := j)).isOpen_inter_preimage
    ((C.domain_open j).preimage cpt_continuous) hball)

theorem l3clock_analytic {j : Fin C.count}
    {x : Space (l3ParamCount C (k := k) (r := r) + 2)}
    (hc : cpt x ∈ C.domain j) :
    AnalyticAt ℝ (l3clock (C := C) j) x :=
  ((C.clock_analytic j _ hc).comp (cpt_analytic x))

theorem avg_nonzero {j : Fin C.count}
    {x : Space (l3ParamCount C (k := k) (r := r) + 2)}
    (hb : shiftpt T j x ∈ ball (Fin.append T.o0 0) (T.δ / 2)) :
    straightAvg (slowWeights T.Ws) (fun w => (slowFactor T.F S0 w)⁻¹)
      (shiftpt T j x) ≠ 0 := by
  have heq : T.bhatU = ball (Fin.append T.o0 0) T.δ := rfl
  have hU : shiftpt T j x ∈ T.bhatU := by
    rw [heq]
    exact ball_subset_ball (by have hδ := T.δ_pos; linarith) hb
  have hbnd := (T.bhatU_facts).2 _ hU
  have h23 : (2 / 3 : ℝ) ≤ ‖straightAvg (slowWeights T.Ws)
      (fun w => (slowFactor T.F S0 w)⁻¹) (shiftpt T j x)‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖straightAvg (slowWeights T.Ws)
        (fun w => (slowFactor T.F S0 w)⁻¹) (shiftpt T j x)‖ +
        ‖straightAvg (slowWeights T.Ws)
          (fun w => (slowFactor T.F S0 w)⁻¹) (shiftpt T j x) - 1‖ := by
      have h := norm_add_le (straightAvg (slowWeights T.Ws)
        (fun w => (slowFactor T.F S0 w)⁻¹) (shiftpt T j x))
        (1 - straightAvg (slowWeights T.Ws)
          (fun w => (slowFactor T.F S0 w)⁻¹) (shiftpt T j x))
      have e : (1 : ℂ) = straightAvg (slowWeights T.Ws)
          (fun w => (slowFactor T.F S0 w)⁻¹) (shiftpt T j x) +
          (1 - straightAvg (slowWeights T.Ws)
            (fun w => (slowFactor T.F S0 w)⁻¹) (shiftpt T j x)) := by ring
      rw [e]
      simpa [norm_sub_rev] using h
    rw [norm_one] at htri
    linarith [hbnd]
  intro h0
  rw [h0, norm_zero] at h23
  norm_num at h23

theorem l3state_analytic {ε₀ : ℝ} {j : Fin C.count}
    {x : Space (l3ParamCount C (k := k) (r := r) + 2)} (hx : x ∈ l3domain T ε₀ j) :
    AnalyticAt ℝ (l3state T j) x := by
  have hc : cpt x ∈ C.domain j := hx.1
  have hb : shiftpt T j x ∈ ball (Fin.append T.o0 0) (T.δ / 2) := hx.2.1
  have hδ := T.δ_pos
  have hw0r : conjV (Fin.append T.o0 (0 : ComplexSpace S0.card)) =
      Fin.append T.o0 0 := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun s => ?_) i
    · simp only [conjV, Fin.append_left]
      exact congrFun T.o0_real l
    · simp [conjV, Fin.append_right]
  obtain ⟨hAn, _, _, _, _, _, _, _⟩ := stateShift_facts T.F S0 T.c T.ρ T.ρ_pos
    T.room T.sym (Fin.append T.o0 (0 : ComplexSpace S0.card)) hw0r T.center
    T.norm (fun i => by simp) T.D T.Ws
  have hSx : AnalyticAt ℂ (stateShift T.F S0 T.D T.Ws) (shiftpt T j x) :=
    hAn _ (ball_subset_ball (by unfold L3Setup.δ at hδ ⊢; linarith) hb)
  have hcomp : AnalyticAt ℝ (fun y => stateShift T.F S0 T.D T.Ws (shiftpt T j y)) x :=
    AnalyticAt.comp (g := stateShift T.F S0 T.D T.Ws) (f := shiftpt T j)
      (hSx.restrictScalars (𝕜 := ℝ)) (shiftpt_analytic T hc)
  have hre : AnalyticAt ℝ (fun y => Complex.reCLM
      (stateShift T.F S0 T.D T.Ws (shiftpt T j y))) x :=
    (Complex.reCLM.analyticAt _).comp hcomp
  have hv : AnalyticAt ℝ (fun y => C.state j (cpt y)) x :=
    (C.state_analytic j _ hc).comp (cpt_analytic x)
  exact hv.add hre

theorem shiftpt_param (j : Fin C.count) (V : PolynomialVectorField) (e : Space 2) :
    shiftpt T j (Fin.append (l3param C ordF chiF V) e) =
      slowCurve (ordF (A.parameter V))
        (L3Setup.slowRestrictR (S0 := S0) (chiF (A.parameter V))) T.D T.Ws
        (C.state j (Fin.append (C.param V) e)) := by
  simp only [shiftpt, ordBlk_param, chiBlk_param, cpt_param]

theorem l3clock_param (j : Fin C.count) (V : PolynomialVectorField) (e : Space 2) :
    l3clock j (Fin.append (l3param C ordF chiF V) e) =
      C.clock j (Fin.append (C.param V) e) := by
  simp only [l3clock, cpt_param]

theorem l3state_param (j : Fin C.count) (V : PolynomialVectorField) (e : Space 2) :
    l3state T j (Fin.append (l3param C ordF chiF V) e) =
      C.state j (Fin.append (C.param V) e) +
        (stateShift T.F S0 T.D T.Ws (slowCurve (ordF (A.parameter V))
          (L3Setup.slowRestrictR (S0 := S0) (chiF (A.parameter V))) T.D T.Ws
          (C.state j (Fin.append (C.param V) e)))).re := by
  simp only [l3state, cpt_param, shiftpt_param]

end Functions

/-- Regularity of the straightened chart: the state differential is the
logarithmic one scaled by `1 + H̃'`, and `|H̃'| ≤ 1/2`. -/
theorem l3_regular (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀)
    (hsmall : shiftLip T * (T.βmax * ε₀) ≤ 1 / 2)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (j : Fin C.count) (z₀ : Plane)
    (hz₀ : Fin.append (A.parameter V) (planeCoordinates z₀) ∈ P.region)
    (hdom : Fin.append (l3param C ordF chiF V) (planeCoordinates z₀) ∈ l3domain T ε₀ j)
    (hu : 0 < (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z₀))).2) :
    ∃ dΘ dΥ : Plane →L[ℝ] ℝ,
      HasFDerivAt (fun z => l3clock j (Fin.append (l3param C ordF chiF V)
        (planeCoordinates z))) dΘ z₀ ∧
      HasFDerivAt (fun z => l3state T j (Fin.append (l3param C ordF chiF V)
        (planeCoordinates z))) dΥ z₀ ∧
      ∃ w : Plane, dΘ w = 0 ∧ dΥ w ≠ 0 := by
  have hdom' : Fin.append (C.param V) (planeCoordinates z₀) ∈ C.domain j := by
    have h := hdom.1
    rw [Set.mem_preimage, cpt_param] at h
    exact h
  obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ :=
    logAtlas_regTriple C V hV j z₀ hz₀ hdom' hu
  set o := ordF (A.parameter V) with ho
  set χs := L3Setup.slowRestrictR (S0 := S0) (chiF (A.parameter V)) with hχs
  set g : ℝ → ℝ := fun v => (stateShift T.F S0 T.D T.Ws (slowCurve o χs T.D T.Ws v)).re
    with hg
  set v₀ := C.state j (Fin.append (C.param V) (planeCoordinates z₀)) with hv₀
  have hb : slowCurve o χs T.D T.Ws v₀ ∈
      ball (Fin.append T.o0 0) (T.δ / 2) ∩ slowSmall ε₀ := by
    have h := hdom.2
    rw [Set.mem_preimage, shiftpt_param] at h
    exact h
  have hgd : HasDerivAt g (deriv g v₀) v₀ :=
    (shiftHasDerivAt T o χs v₀ hb.1).differentiableAt.hasDerivAt
  have hbound : ‖deriv g v₀‖ ≤ shiftLip T * (T.βmax * ε₀) :=
    shiftDeriv_bound T o χs v₀ ε₀ hε₀ hb.1 (fun s => (hb.2 s).le)
  refine ⟨dΘ, dΥ + deriv g v₀ • dΥ, ?_, ?_, w, hw0, ?_⟩
  · have e : (fun z => l3clock j (Fin.append (l3param C ordF chiF V)
        (planeCoordinates z))) =
        fun z => C.clock j (Fin.append (C.param V) (planeCoordinates z)) := by
      funext z; exact l3clock_param ordF chiF j V _
    rw [e]; exact hΘ
  · have e : (fun z => l3state T j (Fin.append (l3param C ordF chiF V)
        (planeCoordinates z))) =
        fun z => C.state j (Fin.append (C.param V) (planeCoordinates z)) +
          g (C.state j (Fin.append (C.param V) (planeCoordinates z))) := by
      funext z; exact l3state_param ordF chiF T j V _
    rw [e]
    have hc : HasFDerivAt (g ∘ fun z => C.state j (Fin.append (C.param V) (planeCoordinates z)))
        (deriv g v₀ • dΥ) z₀ := HasDerivAt.comp_hasFDerivAt z₀ hgd hΥ
    exact hΥ.add hc
  · have habs : |deriv g v₀| ≤ 1 / 2 := by
      rw [← Real.norm_eq_abs]; linarith
    have hpos : 0 < 1 + deriv g v₀ := by
      have := (abs_le.mp habs).1; linarith
    have hval : (dΥ + deriv g v₀ • dΥ) w = (1 + deriv g v₀) * dΥ w := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hval]
    exact mul_ne_zero hpos.ne' hwne

#print axioms l3_regular

/-- The straightened generalized atlas of a cell. -/
def l3GenAtlas (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀)
    (hsmall : shiftLip T * (T.βmax * ε₀) ≤ 1 / 2) : GenAtlas P where
  sign := C.sign
  sign_cases := C.sign_cases
  paramCount := l3ParamCount C (k := k) (r := r)
  param := l3param C ordF chiF
  count := C.count
  domain := l3domain T ε₀
  domain_open := l3domain_open T ε₀
  clock := l3clock
  state := l3state T
  clock_analytic := fun _ _ hx => l3clock_analytic hx.1
  state_analytic := fun _ _ hx => l3state_analytic T hx
  charted := {p | ∃ j, Fin.append (l3param C ordF chiF p.1) (planeCoordinates p.2) ∈
    l3domain T ε₀ j}
  covered := fun _ _ _ _ hch => hch
  regular := fun V hV j z₀ hz₀ hdom hu =>
    l3_regular C ordF chiF T ε₀ hε₀ hsmall V hV j z₀ hz₀ hdom hu

#print axioms l3GenAtlas

end Hilbert16.TerminalAnnuli
