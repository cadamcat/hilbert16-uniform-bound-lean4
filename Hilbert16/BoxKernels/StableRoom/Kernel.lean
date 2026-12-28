import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableKernel
import Hilbert16.TerminalModels.StableMargins
import Hilbert16.TerminalModels.StableRealField
/-!
# Stable kernels on smaller admitted boxes

The stable kernel of a spec restricted to a smaller box of admitted damping
parameters, input states and parameters: a larger threshold, a smaller input
amplitude and a smaller parameter slack. The passages, the field and the
transfer are those of the stable kernel; the margins are those of the smaller
box, and the stable certificate holds literally with the smaller numbers.
Source: 07-regular.tex:41–45,119–129.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Set Filter
open scoped Topology

/-- A smaller admitted box of the stable kernel of a spec. -/
structure StRoom (S : StableSpec) where
  thr : ℝ
  amp : ℝ
  slack : ℝ
  thr_ge : stableThreshold S ≤ thr
  amp_pos : 0 < amp
  amp_le : amp ≤ S.stateRadius / 4
  slack_pos : 0 < slack
  slack_le : slack ≤ S.parameterRadius / 2

namespace StRoom

variable {S : StableSpec} (M : StRoom S)

/-- The admitted box. -/
def domain : Set (Space (S.ordinaryDimension + 1 + 1)) :=
  {x | M.thr < (stableLayout S.ordinaryDimension x).1 ∧
    |(stableLayout S.ordinaryDimension x).2.1| < M.amp ∧
    ‖(stableLayout S.ordinaryDimension x).2.2 - S.parameterCenter‖ < M.slack}

theorem domain_sub : M.domain ⊆ stableInputDomain S := fun _ hx =>
  ⟨lt_of_le_of_lt M.thr_ge hx.1, lt_of_lt_of_le hx.2.1 M.amp_le,
    lt_of_lt_of_le hx.2.2 M.slack_le⟩

theorem domain_open : IsOpen M.domain := by
  have h := (stableLayout S.ordinaryDimension).continuous
  exact (isOpen_lt continuous_const h.fst).inter
    ((isOpen_lt h.snd.fst.abs continuous_const).inter
      (isOpen_lt (h.snd.snd.sub continuous_const).norm continuous_const))

/-- The margins of the admitted box. -/
def margins (x : Space (S.ordinaryDimension + 1 + 1)) : Space (2 + S.ordinaryDimension) :=
  Fin.append ![Fin.init x 0 - M.thr, M.amp ^ 2 - (x (Fin.last (S.ordinaryDimension + 1))) ^ 2]
    (fun j => M.slack ^ 2 - (Fin.tail (Fin.init x) j - S.parameterCenter j) ^ 2)

theorem margin_analytic (j : Fin (2 + S.ordinaryDimension)) :
    AnalyticOnNhd ℝ (fun x => M.margins x j) M.domain := by
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · fin_cases i
    · simp only [margins, Fin.append_left, Matrix.cons_val_zero]
      exact ((ContinuousLinearMap.proj (0 : Fin (S.ordinaryDimension + 1)).castSucc :
        Space (S.ordinaryDimension + 1 + 1) →L[ℝ] ℝ).analyticOnNhd _).sub analyticOnNhd_const
    · simp only [margins, Fin.append_left, Matrix.cons_val_one]
      exact analyticOnNhd_const.sub
        (((ContinuousLinearMap.proj (Fin.last (S.ordinaryDimension + 1)) :
          Space (S.ordinaryDimension + 1 + 1) →L[ℝ] ℝ).analyticOnNhd _).pow 2)
  · simp only [margins, Fin.append_right]
    exact analyticOnNhd_const.sub
      ((((ContinuousLinearMap.proj k.succ.castSucc :
        Space (S.ordinaryDimension + 1 + 1) →L[ℝ] ℝ).analyticOnNhd _).sub
          analyticOnNhd_const).pow 2)

theorem domain_iff_margins (x : Space (S.ordinaryDimension + 1 + 1)) :
    x ∈ M.domain ↔ ∀ j, 0 < M.margins x j := by
  change (M.thr < Fin.init x 0 ∧
    |x (Fin.last (S.ordinaryDimension + 1))| < M.amp ∧
    ‖Fin.tail (Fin.init x) - S.parameterCenter‖ < M.slack) ↔ _
  have hR : 0 < M.amp := M.amp_pos
  have hη : 0 < M.slack := M.slack_pos
  constructor
  · intro hx j
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · fin_cases i
      · simpa only [margins, Fin.append_left, Matrix.cons_val_zero] using! sub_pos.mpr hx.1
      · simp only [margins, Fin.append_left, Matrix.cons_val_one]
        exact (positive_square_margin_iff _ _ hR).mpr hx.2.1
    · simp only [margins, Fin.append_right]
      apply (positive_square_margin_iff _ _ hη).mpr
      have hcoord := (norm_le_pi_norm (Fin.tail (Fin.init x) - S.parameterCenter) k).trans_lt hx.2.2
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using hcoord
  · intro hx
    have hq := hx ((0 : Fin 2).castAdd S.ordinaryDimension)
    have hv := hx ((1 : Fin 2).castAdd S.ordinaryDimension)
    simp only [margins, Fin.append_left, Matrix.cons_val_zero] at hq
    simp only [margins, Fin.append_left, Matrix.cons_val_one] at hv
    refine ⟨sub_pos.mp hq, (positive_square_margin_iff _ _ hR).mp hv, ?_⟩
    apply (pi_norm_lt_iff hη).mpr
    intro k
    have hk := hx (k.natAdd 2)
    simp only [margins, Fin.append_right] at hk
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (positive_square_margin_iff _ _ hη).mp hk

theorem positive_margin_complete (x : ℕ → Space (S.ordinaryDimension + 1 + 1))
    (b : Space (S.ordinaryDimension + 1 + 1)) (hlim : Tendsto x atTop (𝓝 b))
    (hmargin : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ M.margins (x k) j) : b ∈ M.domain := by
  apply (M.domain_iff_margins b).mpr
  intro j
  obtain ⟨c, hc, hbound⟩ := hmargin j
  have hcont : Continuous (fun y => M.margins y j) := by
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · fin_cases i <;> simp only [margins, Fin.append_left, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> fun_prop
    · simp only [margins, Fin.append_right]
      fun_prop
  exact hc.trans_le (ge_of_tendsto (hcont.continuousAt.tendsto.comp hlim)
    (Eventually.of_forall hbound))

/-- The stable kernel restricted to the admitted box. -/
def kernel : ScalarKernel (S.ordinaryDimension + 1 + 1) where
  kind := .oneRate
  role := (stableKernel S).role
  domain := M.domain
  domain_open := M.domain_open
  marginCount := 2 + S.ordinaryDimension
  margin := fun j x => M.margins x j
  margin_analytic := M.margin_analytic
  margin_positive := fun x hx => (M.domain_iff_margins x).mp hx
  positive_margin_complete := fun x b _ hlim hmargin =>
    M.positive_margin_complete x b hlim hmargin
  stateDomain := (stableKernel S).stateDomain
  stateDomain_open := (stableKernel S).stateDomain_open
  field := (stableKernel S).field
  field_analytic := (stableKernel S).field_analytic
  input := (stableKernel S).input
  input_analytic := (stableKernel S).input_analytic.mono M.domain_sub
  solution := (stableKernel S).solution
  solution_initial := fun x hx => (stableKernel S).solution_initial x (M.domain_sub hx)
  solution_room := fun x hx => (stableKernel S).solution_room x (M.domain_sub hx)
  solution_derivative := fun x hx => (stableKernel S).solution_derivative x (M.domain_sub hx)
  transfer := (stableKernel S).transfer
  transfer_identity := fun x hx => (stableKernel S).transfer_identity x (M.domain_sub hx)
  transfer_analytic := (stableKernel S).transfer_analytic.mono M.domain_sub

/-- The stable certificate of the restricted kernel, with the numbers of the box. -/
def certificate : StableCertificate M.kernel S where
  kind_eq := rfl
  layout := stableLayout S.ordinaryDimension
  threshold := M.thr
  threshold_positive := lt_of_lt_of_le (stableThreshold_positive S) M.thr_ge
  amplitude := M.amp
  amplitude_positive := M.amp_pos
  amplitude_small := lt_of_le_of_lt M.amp_le (by linarith [S.stateRadius_positive])
  parameterSlack := M.slack
  parameterSlack_positive := M.slack_pos
  parameterSlack_small := lt_of_le_of_lt M.slack_le (by linarith [S.parameterRadius_positive])
  admitted := fun _ => Iff.rfl
  input_identity := fun _ _ => rfl
  trajectory_room := fun x hx t ht =>
    (stableCertificate S).trajectory_room x (M.domain_sub hx) t ht
  field_identity := fun x t v h hx =>
    (stableCertificate S).field_identity x t v h (M.domain_sub hx)

/-- A fixed vertical tube about every admitted passage stays in the state domain. -/
theorem stateRoom : UniformKernelStateRoom M.kernel := by
  obtain ⟨r, hr, h⟩ := stableKernel_state_room S
  exact ⟨r, hr, fun x hx => h x (M.domain_sub hx)⟩

/-- The kernel field reads the damping and the parameters, not the input. -/
theorem kernel_field_eq (x : Space (S.ordinaryDimension + 1 + 1)) (t v : ℝ) :
    M.kernel.field (x, t, v) = stableVectorField S (Fin.init x, t, fun _ => v) 0 := rfl

theorem kernel_stateDomain_iff (x : Space (S.ordinaryDimension + 1 + 1)) (t v : ℝ) :
    (x, t, v) ∈ M.kernel.stateDomain ↔ (Fin.init x, t, fun _ : Fin 1 => v) ∈
      stableVectorDomain S := Iff.rfl

theorem kernel_input (x : Space (S.ordinaryDimension + 1 + 1)) :
    M.kernel.input x = x (Fin.last _) := rfl

end StRoom

end Hilbert16.BoxKernels
