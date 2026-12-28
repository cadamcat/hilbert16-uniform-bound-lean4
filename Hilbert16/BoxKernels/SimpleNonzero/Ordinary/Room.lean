import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Pending.ForcingSmall
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
import Hilbert16.BoxKernels.StableRoom.Pending.DampedSmall
import Hilbert16.TerminalModels.AnalyticKernels
import Hilbert16.TerminalModels.ComplexActionField
import Hilbert16.TerminalModels.ScalarDependence
import Hilbert16.TerminalModels.ScalarEndpointDependence
import Hilbert16.TerminalModels.StableCoordinates
import Hilbert16.TerminalModels.StableFlow
import Hilbert16.TerminalModels.StableRealField
/-!
# Ordinary rooms of the explicit stable specs

For a bounded additive length the normalized equation of a bounded-ratio
passage, in its damped orientation, is `v' = -S v + g(t, v, η)` with a forcing
that is small at small profile amplitudes (the remainder vanishes at zero
profiles). On a box of lengths `-1/2 < S < S_max`, small inputs and parameters
close to a center with small amplitudes, every input has a passage on the unit
interval, uniformly bounded independently of `S`; the passages form an
analytic scalar flow of the explicit stable spec.
Source: 10-terminal.tex:331–349.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- The forcing bound of an ordinary room. -/
def ordG (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (C : StCenter Fm hlam)
    (slack : ℝ) : ℝ :=
  32 * Fm.remA.bound * ((‖C.χ0‖ + slack) * Real.exp (addExpSum (nonzeroSlow N hlam))) /
    Fm.radius

/-- An ordinary room of an explicit stable spec. -/
structure OrdRoom (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) (rev : Bool)
    (C : StCenter Fm hlam) where
  Smax : ℝ
  amp : ℝ
  slack : ℝ
  amp_pos : 0 < amp
  slack_pos : 0 < slack
  slack_le : slack ≤ stParamR Fm hlam / 2
  chi_small : (‖C.χ0‖ + slack) * Real.exp (addExpSum (nonzeroSlow N hlam)) ≤ Fm.radius / 2
  small : 2 * (amp + ordG Fm hlam C slack) < Fm.radius / 4

namespace OrdRoom

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0} {rev : Bool} {C : StCenter Fm hlam}
variable (M : OrdRoom Fm hlam rev C)

/-- The admitted box of lengths, inputs and parameters. -/
def domain : Set (Space (StDim N + 1 + 1)) :=
  {x | -(1 / 2) < (stableLayout (StDim N) x).1 ∧ (stableLayout (StDim N) x).1 < M.Smax ∧
    |(stableLayout (StDim N) x).2.1| < M.amp ∧
    ‖(stableLayout (StDim N) x).2.2 - C.pt‖ < M.slack}

theorem domain_open : IsOpen M.domain := by
  have h := (stableLayout (StDim N)).continuous
  exact (isOpen_lt continuous_const h.fst).inter ((isOpen_lt h.fst continuous_const).inter
    ((isOpen_lt h.snd.fst.abs continuous_const).inter
      (isOpen_lt (h.snd.snd.sub continuous_const).norm continuous_const)))

theorem stChi_pt : stChi C.pt = C.χ0 := by
  funext j
  simp [stChi, StCenter.pt, slowActionParameter, Fin.append_left, Fin.append_right]

theorem stChi_norm_le {η : Space (StDim N)} (hη : ‖η - C.pt‖ < M.slack) :
    ‖stChi η‖ ≤ ‖C.χ0‖ + M.slack := by
  have h1 : stChi η = stChi C.pt + stChi (η - C.pt) := by
    funext j; simp [stChi]
  have h2 : ‖stChi (η - C.pt)‖ ≤ ‖η - C.pt‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    exact norm_le_pi_norm (η - C.pt) _
  rw [h1, stChi_pt]
  calc ‖C.χ0 + stChi (η - C.pt)‖ ≤ ‖C.χ0‖ + ‖stChi (η - C.pt)‖ := norm_add_le _ _
    _ ≤ ‖C.χ0‖ + M.slack := by linarith

/-- Every admitted point has a passage of the stable vector field in its state
domain. -/
theorem exists_solution {x : Space (StDim N + 1 + 1)} (hx : x ∈ M.domain) :
    ∃ v : ℝ → ℝ, v 0 = x (Fin.last _) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (Fin.init x, t, fun _ : Fin 1 => v t) ∈ stableVectorDomain (nzStableSpec Fm hlam rev C) ∧
      HasDerivAt v (stableVectorField (nzStableSpec Fm hlam rev C)
        (Fin.init x, t, fun _ : Fin 1 => v t) 0) t := by
  obtain ⟨hq1, -, hv0, hη⟩ := hx
  set S := nzStableSpec Fm hlam rev C with hS
  set η : Space (StDim N) := Fin.tail (Fin.init x) with hηdef
  have hηS : ‖η - C.pt‖ < stParamR Fm hlam := by
    have := M.slack_le; have := stParamR_pos Fm hlam
    exact lt_of_lt_of_le hη (by linarith)
  obtain ⟨L, hL⟩ := stableForcing_lipschitz S η hηS
  set r := S.stateRadius / 2 with hr
  have hrR : r = Fm.radius / 4 := by rw [hr]; show Fm.radius / 2 / 2 = _; ring
  have hR := Fm.radius_positive
  have hG0 : 0 ≤ ordG Fm hlam C M.slack := by
    unfold ordG
    have := Fm.remA.bound_positive
    have := M.slack_pos
    positivity
  have hbound : ∀ w ∈ Icc ((0 : ℝ), -r) (1, r), |stableForcing S η w| ≤ ordG Fm hlam C M.slack := by
    intro w hw
    have ht : w.1 ∈ Icc (0 : ℝ) 1 := ⟨hw.1.1, hw.2.1⟩
    have hv : |w.2| < Fm.radius / 2 := by
      have h := abs_le.mpr ⟨hw.1.2, hw.2.2⟩
      rw [hrR] at h; linarith
    have hχn := M.stChi_norm_le hη
    have hE := Real.exp_pos (addExpSum (nonzeroSlow N hlam))
    have hχ : ‖stChi η‖ * Real.exp (addExpSum (nonzeroSlow N hlam)) ≤ Fm.radius / 2 :=
      le_trans (mul_le_mul_of_nonneg_right hχn hE.le) M.chi_small
    have h := st_forcing_small Fm hlam rev C hηS hχ ht hv
    refine le_trans h ?_
    unfold ordG
    have hb := Fm.remA.bound_positive
    gcongr
    exact hχn
  have hv₀ : 2 * (|x (Fin.last _)| + ordG Fm hlam C M.slack) < r := by
    rw [hrR]
    have := M.small
    have : |x (Fin.last _)| < M.amp := hv0
    linarith
  obtain ⟨v, hv0', hvd, hvb⟩ := exists_damped_small_solution (stableForcing S η) r
    (ordG Fm hlam C M.slack) (Fin.init x 0) (by rw [hrR]; linarith) hG0 hq1.le L hL hbound
    (x (Fin.last _)) hv₀
  refine ⟨v, hv0', fun t ht => ⟨?_, ?_⟩⟩
  · have hvt : |v t| < S.stateRadius := by
      have := hvb t ht
      have : r < S.stateRadius := by rw [hr]; linarith [S.stateRadius_positive]
      linarith
    exact ⟨stableSlowArgument_room S η hηS t (v t) ht hvt, hvt⟩
  · exact hvd t ht

open Classical in
/-- The chosen passage of an admitted point. -/
def sol (x : Space (StDim N + 1 + 1)) (t : ℝ) : ℝ :=
  if hx : x ∈ M.domain then (M.exists_solution hx).choose t else 0

theorem sol_spec {x : Space (StDim N + 1 + 1)} (hx : x ∈ M.domain) :
    M.sol x 0 = x (Fin.last _) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (Fin.init x, t, fun _ : Fin 1 => M.sol x t) ∈ stableVectorDomain (nzStableSpec Fm hlam rev C) ∧
      HasDerivAt (M.sol x) (stableVectorField (nzStableSpec Fm hlam rev C)
        (Fin.init x, t, fun _ : Fin 1 => M.sol x t) 0) t := by
  have h := (M.exists_solution hx).choose_spec
  have he : M.sol x = (M.exists_solution hx).choose := by
    funext t; simp only [sol, dif_pos hx]
  rw [he]
  exact h

/-- The passages of an ordinary room form an analytic scalar flow. -/
def flow : AnalyticScalarFlow (StDim N + 1 + 1) where
  domain := M.domain
  domain_open := M.domain_open
  stateDomain := scalarState (StDim N + 1) ⁻¹' stableVectorDomain (nzStableSpec Fm hlam rev C)
  stateDomain_open := (stableVectorDomain_open (nzStableSpec Fm hlam rev C)).preimage
    (continuous_iff_continuousAt.mpr (fun x => (scalarState_analytic x).continuousAt))
  field := fun x => stableVectorField (nzStableSpec Fm hlam rev C) (scalarState (StDim N + 1) x) 0
  field_analytic := by
    intro x hx
    exact analyticAt_pi_iff.mp
      ((analyticOnNhd_stableVectorField (nzStableSpec Fm hlam rev C) _ hx).comp
        (scalarState_analytic x)) 0
  input := fun x => x (Fin.last (StDim N + 1))
  input_analytic :=
    (ContinuousLinearMap.proj (Fin.last (StDim N + 1)) :
      Space (StDim N + 1 + 1) →L[ℝ] ℝ).analyticOnNhd _
  solution := M.sol
  initial := fun x hx => (M.sol_spec hx).1
  room := fun x hx t ht => ((M.sol_spec hx).2 t ht).1
  derivative := fun x hx t ht => ((M.sol_spec hx).2 t ht).2
  endpoint_analytic := analytic_scalar_endpoint_of_solutions (StDim N + 1)
    (stableVectorDomain (nzStableSpec Fm hlam rev C))
    (stableVectorDomain_open (nzStableSpec Fm hlam rev C))
    (stableVectorField (nzStableSpec Fm hlam rev C))
    (analyticOnNhd_stableVectorField (nzStableSpec Fm hlam rev C)) M.domain M.domain_open M.sol
    (fun x hx => (M.sol_spec hx).1) (fun x hx t ht => ((M.sol_spec hx).2 t ht).1)
    (fun x hx t ht => ((M.sol_spec hx).2 t ht).2)

/-- What an admitted point gives: a small ratio `δ` and parameters close to the center. -/
theorem mem_nz {Sq v δ Mv : ℝ} {ω : Space N.factor.ordinaryCount}
    {χ : Space (N.profiles.count + 1)}
    (hx : stPoint Sq v (slowActionParameter ω χ δ Mv) ∈ M.domain) :
    |v| < M.amp ∧ |δ| < 1 / 16 ∧
      ‖(slowActionParameter ω χ δ Mv : Space (StDim N)) - C.pt‖ < stParamR Fm hlam / 2 := by
  obtain ⟨-, -, h2, h3⟩ := hx
  rw [stPoint_layout] at h2 h3
  have hη : ‖(slowActionParameter ω χ δ Mv : Space (StDim N)) - C.pt‖ < stParamR Fm hlam / 2 :=
    lt_of_lt_of_le h3 M.slack_le
  refine ⟨h2, ?_, hη⟩
  have hc := norm_le_pi_norm ((slowActionParameter ω χ δ Mv : Space (StDim N)) - C.pt)
    (Fin.natAdd (N.factor.ordinaryCount + (N.profiles.count + 1)) (0 : Fin 2))
  have e : ((slowActionParameter ω χ δ Mv : Space (StDim N)) - C.pt)
      (Fin.natAdd (N.factor.ordinaryCount + (N.profiles.count + 1)) (0 : Fin 2)) = δ - C.δ0 := by
    simp [StCenter.pt, slowActionParameter, Fin.append_right]
  rw [e, Real.norm_eq_abs] at hc
  have hρ : stParamR Fm hlam ≤ 1 / 64 := min_le_left _ _
  have h0 := C.hδ0
  have := abs_sub_abs_le_abs_sub δ C.δ0
  linarith

end OrdRoom

end Hilbert16.BoxKernels
