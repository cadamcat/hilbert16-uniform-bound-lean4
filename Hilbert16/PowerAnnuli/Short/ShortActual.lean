import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Pending.CoefShift
import Hilbert16.PowerAnnuli.Pending.ProfShift
import Hilbert16.PowerAnnuli.Pending.UnitClockDynamics
import Hilbert16.PowerAnnuli.Short.StepActual
import Hilbert16.PowerAnnuli.Short.StepChain
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Actual subarcs of annuli with time power one as step chains

For annulus data with time power one the logarithm of the state normalized at
the left end, as a function of `log(T / T_L)`, solves the normalized passage
equation with the left coefficient, the left profiles and the ordinary block.
When the actual step parameters at all intermediate points are admitted, the
chain of `n` steps transfers the left end to the actual state ratio
`u_R / u_L`.
Source: 10-terminal.tex:76-95, 160-194.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- The step data of annulus data: its factor and rooms, the state exponent
`m - 1` and the profile powers. -/
def stepDataOf (N : AnnulusData P ε) : StepData N.profiles.count N.factor.ordinaryCount where
  field := N.factor.field
  radius := N.factor.radius
  radius_pos := N.factor.radius_positive
  ordSet := {O | ∃ x ∈ P.region, O = N.factor.ordinary (fun j => x (Fin.castAdd 2 j))}
  room := by
    rintro O ⟨x, hx, rfl⟩
    exact N.room x hx
  e := (N.statePower : ℝ) - 1
  a := fun j => (N.profiles.clockPower j : ℝ)
  β := fun j => (N.profiles.statePower j : ℝ)

/-- The profiles at a point of a trajectory. -/
def profAt (N : AnnulusData P ε) (V : PolynomialVectorField) (z : Plane) :
    Space N.profiles.count :=
  N.profiles.value (A.parameter V) (clockAt P V z) (stateAt P V z)

/-- The step parameters at a point of a trajectory, for a step length `ℓ`. -/
def pointStep (N : AnnulusData P ε) (V : PolynomialVectorField) (ℓ : ℝ) (z : Plane) :
    ClockPar N.profiles.count N.factor.ordinaryCount :=
  clockPar (coefAt N V z) ℓ (profAt N V z) (N.factor.ordinary (A.parameter V))

theorem coef_shift_at (N : AnnulusData P ε) (V : PolynomialVectorField) (zL z : Plane)
    (hzL : Fin.append (A.parameter V) (planeCoordinates zL) ∈ P.region)
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) :
    coefAt N V zL * Real.exp ((Real.log (clockAt P V z) - Real.log (clockAt P V zL)) +
      (stepDataOf N).e * (Real.log (stateAt P V z) - Real.log (stateAt P V zL))) =
      coefAt N V z := by
  unfold coefAt
  exact coef_shift _ _ _ _ _ _ (P.positive_clock _ hzL) (N.positive_state _ hzL)
    (P.positive_clock _ hz) (N.positive_state _ hz)

theorem prof_shift_at (N : AnnulusData P ε) (V : PolynomialVectorField) (zL z : Plane)
    (hzL : Fin.append (A.parameter V) (planeCoordinates zL) ∈ P.region)
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) :
    (fun j => profAt N V zL j * Real.exp ((stepDataOf N).a j *
      (Real.log (clockAt P V z) - Real.log (clockAt P V zL)) +
      (stepDataOf N).β j * (Real.log (stateAt P V z) - Real.log (stateAt P V zL)))) =
      profAt N V z := by
  funext j
  exact prof_shift _ _ _ _ _ _ _ (P.positive_clock _ hzL) (N.positive_state _ hzL)
    (P.positive_clock _ hz) (N.positive_state _ hz)

theorem passField_actual (N : AnnulusData P ε) (V : PolynomialVectorField) (zL z : Plane)
    (hzL : Fin.append (A.parameter V) (planeCoordinates zL) ∈ P.region)
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) :
    (stepDataOf N).passField (coefAt N V zL) (profAt N V zL) (N.factor.ordinary (A.parameter V))
      (Real.log (clockAt P V z) - Real.log (clockAt P V zL))
      (Real.log (stateAt P V z) - Real.log (stateAt P V zL)) =
      coefAt N V z * N.factor.value (A.parameter V) (profAt N V z) 0 := by
  unfold StepData.passField
  rw [prof_shift_at N V zL z hzL hz, coef_shift_at N V zL z hzL hz]
  rfl

/-- The normalized passage along an actual path segment: the logarithm of the
normalized state as a function of the logarithmic clock offset solves the
passage equation, and the actual step parameters are point steps. -/
theorem path_passage (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hlt : start < finish)
    (hsol : ∀ t ∈ Icc start finish, HasDerivAt curve (V.toFun (curve t)) t)
    (hreg : ∀ t ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve t)) ∈ P.region)
    (n : ℕ) (hn : 0 < n) :
    ∃ W : ℝ → ℝ, W 0 = 0 ∧
      (∀ s ∈ uIcc 0 (Real.log (clockAt P V (curve finish)) -
          Real.log (clockAt P V (curve start))),
        HasDerivAt W ((stepDataOf N).passField (coefAt N V (curve start))
          (profAt N V (curve start)) (N.factor.ordinary (A.parameter V)) s (W s)) s) ∧
      W (Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) =
        Real.log (stateAt P V (curve finish)) - Real.log (stateAt P V (curve start)) ∧
      ∀ i ≤ n, ∃ t ∈ Icc start finish, (stepDataOf N).actualStep n (coefAt N V (curve start))
        (Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start)))
        (profAt N V (curve start)) (N.factor.ordinary (A.parameter V)) W i =
        pointStep N V ((Real.log (clockAt P V (curve finish)) -
          Real.log (clockAt P V (curve start))) / n) (curve t) := by
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr hlt.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr hlt.le
  set p := A.parameter V with hp
  set TL := clockAt P V (curve start) with hTL
  set UL := stateAt P V (curve start) with hUL
  set θ : ℝ → ℝ := fun t => Real.log (clockAt P V (curve t)) - Real.log TL with hθ
  set v : ℝ → ℝ := fun t => Real.log (stateAt P V (curve t)) - Real.log UL with hv
  set θ' : ℝ → ℝ := fun t => P.clockVelocity (Fin.append p (planeCoordinates (curve t))) /
    clockAt P V (curve t) with hθ'
  set G : ℝ → ℝ := fun t => coefAt N V (curve t) * N.factor.value p (profAt N V (curve t)) 0
    with hG
  have hdyn := fun t (ht : t ∈ Icc start finish) =>
    unit_clock_dynamics N hc V hV curve t (hsol t ht) (hreg t ht)
  have hθd : ∀ t ∈ Icc start finish, HasDerivAt θ (θ' t) t := fun t ht =>
    (hdyn t ht).1.sub_const _
  have hθ0 : ∀ t ∈ Icc start finish, θ' t ≠ 0 := fun t ht => (hdyn t ht).2.1
  have hvd : ∀ t ∈ Icc start finish, HasDerivAt v (G t * θ' t) t := fun t ht =>
    (hdyn t ht).2.2.sub_const _
  obtain ⟨W, -, hW, hWd⟩ := clock_reparam_Icc hlt hθd hθ0 hvd
  set ℓ := θ finish with hℓ
  have hθs : θ start = 0 := by simp [hθ, hTL]
  have hvs : v start = 0 := by simp [hv, hUL]
  have hθc : ContinuousOn θ (uIcc start finish) := by
    rw [uIcc_of_le hlt.le]
    exact fun t ht => (hθd t ht).continuousAt.continuousWithinAt
  have hivt : ∀ s ∈ uIcc 0 ℓ, ∃ t ∈ Icc start finish, θ t = s := by
    intro s hs
    have hs' : s ∈ uIcc (θ start) (θ finish) := by rw [hθs]; exact hs
    obtain ⟨t, ht, hts⟩ := intermediate_value_uIcc hθc hs'
    rw [uIcc_of_le hlt.le] at ht
    exact ⟨t, ht, hts⟩
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · have h0 := hW start hst
    rw [hθs, hvs] at h0
    exact h0
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := hivt s hs
    have hGt : G t = (stepDataOf N).passField (coefAt N V (curve start)) (profAt N V (curve start))
        (N.factor.ordinary p) (θ t) (W (θ t)) := by
      rw [hW t ht]
      exact (passField_actual N V (curve start) (curve t) (hreg start hst) (hreg t ht)).symm
    rw [← hGt]
    exact hWd t ht
  · exact hW finish hfi
  · intro i hi
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsi : (i : ℝ) * ℓ / n ∈ uIcc 0 ℓ := by
      have h0 : 0 ≤ (i : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hnR.le
      have h1 : (i : ℝ) / n ≤ 1 := by
        rw [div_le_one hnR]; exact_mod_cast hi
      have he : (i : ℝ) * ℓ / n = (i : ℝ) / n * ℓ := by ring
      rw [he]
      rcases le_total 0 ℓ with hl | hl
      · rw [uIcc_of_le hl]; exact ⟨mul_nonneg h0 hl, by nlinarith⟩
      · rw [uIcc_of_ge hl]; exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos h0 hl⟩
    obtain ⟨t, ht, hts⟩ := hivt _ hsi
    refine ⟨t, ht, ?_⟩
    unfold StepData.actualStep pointStep
    rw [← hts, hW t ht]
    congr 1
    · exact coef_shift_at N V (curve start) (curve t) (hreg start hst) (hreg t ht)
    · exact prof_shift_at N V (curve start) (curve t) (hreg start hst) (hreg t ht)

theorem exp_log_ratio {U₁ U₂ : ℝ} (h₁ : 0 < U₁) (h₂ : 0 < U₂) :
    Real.exp (Real.log U₂ - Real.log U₁) = U₂ / U₁ := by
  rw [← Real.log_div h₂.ne' h₁.ne', Real.exp_log (div_pos h₂ h₁)]

/-- An actual subarc is transferred by the chain of `n` steps when all
intermediate step parameters are admitted. -/
theorem actual_total (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) (n : ℕ) (hn : 0 < n)
    (hpar : ∀ t ∈ Icc start finish, pointStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve t) ∈ (stepDataOf N).params) :
    (∀ i ≤ n, ∃ t ∈ Icc start finish, (stepDataOf N).seq (pointStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve start)) i = pointStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve t)) ∧
    Real.exp ((stepDataOf N).total n (pointStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve start))) = stateAt P V (curve finish) / stateAt P V (curve start) := by
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  obtain ⟨W, hy0, hy, hWℓ, hpt⟩ := path_passage N hc V h.degree curve start finish h.ordered
    (fun t _ => h.solution t) h.admissible n hn
  have hchain := (stepDataOf N).chain_actual n hn _ _ _ _ W hy0 hy fun i hi _ => by
    obtain ⟨t, ht, heq⟩ := hpt i hi.le
    rw [heq]
    exact hpar t ht
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨t, ht, heq⟩ := hpt i hi
    exact ⟨t, ht, by rw [← heq]; exact (hchain i hi).1⟩
  · have h2 := (hchain n le_rfl).2
    rw [show (n : ℝ) * (Real.log (clockAt P V (curve finish)) -
      Real.log (clockAt P V (curve start))) / n = Real.log (clockAt P V (curve finish)) -
      Real.log (clockAt P V (curve start)) by field_simp, hWℓ] at h2
    show Real.exp ((stepDataOf N).total n (clockPar _ _ _ _)) = _
    rw [h2]
    exact exp_log_ratio (N.positive_state _ (h.admissible start hst))
      (N.positive_state _ (h.admissible finish hfi))

/-- An actual path segment whose chain of steps is admitted is transferred by
the chain. -/
theorem path_total (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hlt : start < finish)
    (hsol : ∀ t ∈ Icc start finish, HasDerivAt curve (V.toFun (curve t)) t)
    (hreg : ∀ t ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve t)) ∈ P.region)
    (n : ℕ) (hn : 0 < n)
    (hdom : pointStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve start) ∈ (stepDataOf N).chainDom n) :
    Real.exp ((stepDataOf N).total n (pointStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve start))) = stateAt P V (curve finish) / stateAt P V (curve start) := by
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr hlt.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr hlt.le
  obtain ⟨W, hy0, hy, hWℓ, -⟩ := path_passage N hc V hV curve start finish hlt hsol hreg n hn
  have hchain := (stepDataOf N).chain_actual n hn _ _ _ _ W hy0 hy fun i hi hseq => by
    rw [← hseq]
    exact hdom i hi
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h2 := (hchain n le_rfl).2
  rw [show (n : ℝ) * (Real.log (clockAt P V (curve finish)) -
    Real.log (clockAt P V (curve start))) / n = Real.log (clockAt P V (curve finish)) -
    Real.log (clockAt P V (curve start)) by field_simp, hWℓ] at h2
  show Real.exp ((stepDataOf N).total n (clockPar _ _ _ _)) = _
  rw [h2]
  exact exp_log_ratio (N.positive_state _ (hreg start hst)) (N.positive_state _ (hreg finish hfi))

end Hilbert16.PowerAnnuli
