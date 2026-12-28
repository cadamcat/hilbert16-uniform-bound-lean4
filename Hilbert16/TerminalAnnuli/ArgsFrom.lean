import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LogInverse
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.LogTransfer
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
/-!
# Mixed arguments of a logarithmic passage between two clocks

For field data `(ord, A₀, χ)` and a passage from clock `θ_L` with state `v_L`
to clock `θ_R`, the mixed arguments are the length, the clock `κ A₀ L`, the
left amplitudes at the start, the right amplitudes after cancellation, zero
input and the ordinary block. Along a logarithmic trajectory with admitted
arguments, the chosen passage ends at the normalized displacement; and the
chosen passage, shifted by the drift, is a logarithmic trajectory.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {nL nR r k : ℕ}

/-- Arguments of a logarithmic passage. -/
def argsFrom (D : LogSpecData nL nR r k) (ord : Space k) (A₀ : ℝ) (χ : Space r)
    (θL vL θR : ℝ) : MixedPoint D.spec :=
  (mixedEquiv nL nR (k + 1)).symm (θR - θL, (D.κ : ℝ) * A₀ * (θR - θL),
    fun i => χ (D.σ (.inl i)) *
      Real.exp ((D.a (D.σ (.inl i)) : ℝ) * θL + (D.β (D.σ (.inl i)) : ℝ) * vL),
    fun i => χ (D.σ (.inr i)) *
      Real.exp ((D.a (D.σ (.inr i)) : ℝ) * θR + (D.β (D.σ (.inr i)) : ℝ) * vL +
        (D.β (D.σ (.inr i)) : ℝ) * (A₀ * (θR - θL))),
    0, Fin.snoc (α := fun _ => ℝ) ord A₀)

section Projections

variable (D : LogSpecData nL nR r k) (ord : Space k) (A₀ : ℝ) (χ : Space r) (θL vL θR : ℝ)

@[simp] theorem argsFrom_length :
    mixedLength _ _ _ (argsFrom D ord A₀ χ θL vL θR) = θR - θL := by
  show (mixedEquiv nL nR (k + 1) ((mixedEquiv nL nR (k + 1)).symm _)).1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

@[simp] theorem argsFrom_slope :
    mixedSlope _ _ _ (argsFrom D ord A₀ χ θL vL θR) = (D.κ : ℝ) * A₀ * (θR - θL) := by
  show (mixedEquiv nL nR (k + 1) ((mixedEquiv nL nR (k + 1)).symm _)).2.1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem argsFrom_left :
    mixedLeft _ _ _ (argsFrom D ord A₀ χ θL vL θR) = fun i =>
      logTrajProfiles D.a D.β χ θL vL (D.σ (.inl i)) := by
  show (mixedEquiv nL nR (k + 1) ((mixedEquiv nL nR (k + 1)).symm _)).2.2.1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem argsFrom_right :
    mixedRight _ _ _ (argsFrom D ord A₀ χ θL vL θR) = fun i => χ (D.σ (.inr i)) *
      Real.exp ((D.a (D.σ (.inr i)) : ℝ) * (θL + (θR - θL)) + (D.β (D.σ (.inr i)) : ℝ) * vL +
        (D.β (D.σ (.inr i)) : ℝ) * (A₀ * (θR - θL))) := by
  show (mixedEquiv nL nR (k + 1) ((mixedEquiv nL nR (k + 1)).symm _)).2.2.2.1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext i
  simp only [add_sub_cancel]

@[simp] theorem argsFrom_input :
    mixedInput _ _ _ (argsFrom D ord A₀ χ θL vL θR) = 0 := by
  show (mixedEquiv nL nR (k + 1) ((mixedEquiv nL nR (k + 1)).symm _)).2.2.2.2.1 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

@[simp] theorem argsFrom_param :
    mixedParam _ _ _ (argsFrom D ord A₀ χ θL vL θR) = Fin.snoc (α := fun _ => ℝ) ord A₀ := by
  show (mixedEquiv nL nR (k + 1) ((mixedEquiv nL nR (k + 1)).symm _)).2.2.2.2.2 = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

end Projections

theorem argsFrom_analytic (D : LogSpecData nL nR r k) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ord : E → Space k} {A₀ : E → ℝ} {χ : E → Space r}
    {θL vL θR : E → ℝ} {y : E} (hord : AnalyticAt ℝ ord y) (hA : AnalyticAt ℝ A₀ y)
    (hχ : AnalyticAt ℝ χ y) (hθL : AnalyticAt ℝ θL y) (hvL : AnalyticAt ℝ vL y)
    (hθR : AnalyticAt ℝ θR y) :
    AnalyticAt ℝ (fun y => argsFrom D (ord y) (A₀ y) (χ y) (θL y) (vL y) (θR y)) y := by
  have hχc : ∀ j, AnalyticAt ℝ (fun y => χ y j) y := fun j => analyticAt_pi_iff.mp hχ j
  have hlen := hθR.sub hθL
  have hE : AnalyticAt ℝ (fun y => fun i : Fin nL => χ y (D.σ (.inl i)) *
      Real.exp ((D.a (D.σ (.inl i)) : ℝ) * θL y + (D.β (D.σ (.inl i)) : ℝ) * vL y)) y :=
    AnalyticAt.pi fun i => (hχc _).mul ((analyticAt_const.mul hθL).add
      (analyticAt_const.mul hvL)).rexp
  have hH : AnalyticAt ℝ (fun y => fun i : Fin nR => χ y (D.σ (.inr i)) *
      Real.exp ((D.a (D.σ (.inr i)) : ℝ) * θR y + (D.β (D.σ (.inr i)) : ℝ) * vL y +
        (D.β (D.σ (.inr i)) : ℝ) * (A₀ y * (θR y - θL y)))) y :=
    AnalyticAt.pi fun i => (hχc _).mul ((((analyticAt_const.mul hθR).add
      (analyticAt_const.mul hvL)).add (analyticAt_const.mul (hA.mul hlen)))).rexp
  have hsnoc : AnalyticAt ℝ (fun y => (Fin.snoc (α := fun _ => ℝ) (ord y) (A₀ y) : Space (k + 1)))
      y := by
    refine AnalyticAt.pi fun idx => ?_
    refine Fin.lastCases ?_ (fun l => ?_) idx
    · simp only [Fin.snoc_last]; exact hA
    · simp only [Fin.snoc_castSucc]; exact analyticAt_pi_iff.mp hord l
  have h0 : AnalyticAt ℝ (fun _ : E => (0 : ℝ)) y := analyticAt_const
  have hκc : AnalyticAt ℝ (fun _ : E => ((D.κ : ℚ) : ℝ)) y := analyticAt_const
  have htuple := hlen.prod (((hκc.mul hA).mul hlen).prod
    (hE.prod (hH.prod (h0.prod hsnoc))))
  exact ((mixedEquiv nL nR (k + 1)).symm.toContinuousLinearMap.analyticAt _).comp htuple

/-- Along a logarithmic trajectory with admitted arguments, the passage ends at
the normalized displacement. -/
theorem argsFrom_transfer (D : LogSpecData nL nR r k) (M : MixedRoom D.spec) (ord : Space k)
    (A₀ : ℝ) (hκ : (D.κ : ℝ) * |A₀| = A₀) (hκ' : (D.κ : ℝ) * A₀ = |A₀|) (χ : Space r)
    (W : ℝ → ℝ) (θL θR : ℝ) (hL : θL < θR)
    (hv : ∀ θ ∈ Icc θL θR, HasDerivAt W
      (A₀ * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hnorm : D.factor.realValue (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (hx : argsFrom D ord A₀ χ θL (W θL) θR ∈ M.domain) :
    M.solution (argsFrom D ord A₀ χ θL (W θL) θR) 1 = W θR - W θL - A₀ * (θR - θL) := by
  have hLpos : 0 < θR - θL := sub_pos.mpr hL
  have hθ : θL + (θR - θL) = θR := by ring
  have hv' : ∀ θ ∈ Icc θL (θL + (θR - θL)), HasDerivAt W
      (A₀ * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ := by
    rw [hθ]; exact hv
  have h := log_transfer_eq D M ord A₀ hκ χ W θL (θR - θL) hLpos hv' hnorm _ hx
    (argsFrom_length D ord A₀ χ θL (W θL) θR)
    (by rw [argsFrom_slope, hκ'])
    (argsFrom_left D ord A₀ χ θL (W θL) θR)
    (by
      rw [argsFrom_right]
      funext i
      simp only [logTrajProfiles, hθ]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring)
    (argsFrom_param D ord A₀ χ θL (W θL) θR)
    (argsFrom_input D ord A₀ χ θL (W θL) θR)
  rw [h, hθ]

/-- The chosen passage, shifted by the drift, as a function of the clock. -/
def passageW (D : LogSpecData nL nR r k) (M : MixedRoom D.spec) (ord : Space k) (A₀ : ℝ)
    (χ : Space r) (θL vL θR : ℝ) (ϑ : ℝ) : ℝ :=
  vL + A₀ * (ϑ - θL) + M.solution (argsFrom D ord A₀ χ θL vL θR) ((ϑ - θL) / (θR - θL))

/-- The chosen passage, shifted by the drift, is a logarithmic trajectory. -/
theorem argsFrom_inverse (D : LogSpecData nL nR r k) (M : MixedRoom D.spec) (ord : Space k)
    (A₀ : ℝ) (hκ : (D.κ : ℝ) * |A₀| = A₀) (hκ' : (D.κ : ℝ) * A₀ = |A₀|) (χ : Space r)
    (θL vL θR : ℝ) (hL : θL < θR)
    (hnorm : D.factor.realValue (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (hx : argsFrom D ord A₀ χ θL vL θR ∈ M.domain) :
    ∀ ϑ ∈ Icc θL θR, HasDerivAt (passageW D M ord A₀ χ θL vL θR)
      (A₀ * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ ϑ (passageW D M ord A₀ χ θL vL θR ϑ)))
        (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
  have hLpos : 0 < θR - θL := sub_pos.mpr hL
  have hθ : θL + (θR - θL) = θR := by ring
  have h := log_inverse_recovery D M ord A₀ hκ χ θL vL (θR - θL) hLpos hnorm _ hx
    (argsFrom_length D ord A₀ χ θL vL θR)
    (by rw [argsFrom_slope, hκ'])
    (argsFrom_left D ord A₀ χ θL vL θR)
    (argsFrom_right D ord A₀ χ θL vL θR)
    (argsFrom_param D ord A₀ χ θL vL θR)
  intro ϑ hϑ
  exact h ϑ (by rw [hθ]; exact hϑ)

theorem passageW_left (D : LogSpecData nL nR r k) (M : MixedRoom D.spec) (ord : Space k)
    (A₀ : ℝ) (χ : Space r) (θL vL θR : ℝ)
    (hx : argsFrom D ord A₀ χ θL vL θR ∈ M.domain) :
    passageW D M ord A₀ χ θL vL θR θL = vL := by
  simp only [passageW, sub_self, mul_zero, add_zero, zero_div]
  rw [(M.solution_spec _ hx).1, argsFrom_input]
  ring

theorem passageW_right (D : LogSpecData nL nR r k) (M : MixedRoom D.spec) (ord : Space k)
    (A₀ : ℝ) (χ : Space r) (θL vL θR : ℝ) (hL : θL < θR) :
    passageW D M ord A₀ χ θL vL θR θR =
      vL + A₀ * (θR - θL) + M.solution (argsFrom D ord A₀ χ θL vL θR) 1 := by
  simp only [passageW, div_self (sub_pos.mpr hL).ne']

#print axioms argsFrom_analytic
#print axioms argsFrom_transfer
#print axioms argsFrom_inverse

end Hilbert16.TerminalAnnuli
