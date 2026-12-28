import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Long.LongActual
import Hilbert16.PowerAnnuli.Long.LongFamily
import Hilbert16.PowerAnnuli.Long.LongLayer
import Hilbert16.PowerAnnuli.Long.LongMain
import Hilbert16.PowerAnnuli.Long.Pending.LongAmpBound
import Hilbert16.PowerAnnuli.Long.Pending.LongCoefBound
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortCompact
import Hilbert16.PowerAnnuli.Short.ShortCover
import Hilbert16.PowerAnnuli.Short.ShortRealized
import Hilbert16.PowerAnnuli.Short.StepActual
import Hilbert16.PowerAnnuli.Short.StepChain
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Long passages of annuli with time power one

Subarcs of large logarithmic length, bounded coefficient at both ends and
bounded state ratio are represented by finitely many long annular letters.
The realized centers (normalized trimmed state, ordinary block, profile
constants) form a compact set covered by the rooms of finitely many long layer
specs; the trim length makes every decaying monomial smaller than all their
amplitudes; the trim arguments lie in a compact set of short-passage
arguments covered by finitely many balls inside the domain of the step-chain
transfer. One letter for each pair of literal charts, family member,
orientation and pair of balls.
Source: 10-terminal.tex:160-194, 386-398, 430-468.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.BoxKernels Set Filter Metric
open Hilbert16.TerminalAnnuli hiding LiteralChartPresentation
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

namespace StepData

variable {r k : ℕ} (S : StepData r k)

/-- The logarithmic short-passage transfer. -/
def logValue (n : ℕ) (w : ClockPar r k) : ℝ := S.total n (startStep n w)

theorem logValue_analytic (n : ℕ) : AnalyticOnNhd ℝ (S.logValue n) (S.opDom n) := by
  intro w hw
  exact AnalyticAt.comp (g := S.total n) (S.total_analytic n _ hw.2) (startStep_analytic n hw.1)

end StepData

/-- An actual subarc, normalized at its right end, is transferred by the chain
of `n` steps when all intermediate step parameters are admitted. -/
theorem actual_total_end (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) (n : ℕ) (hn : 0 < n)
    (hpar : ∀ t ∈ Icc start finish, pointStep N V
      ((Real.log (clockAt P V (curve start)) - Real.log (clockAt P V (curve finish))) / n)
      (curve t) ∈ (stepDataOf N).params) :
    (∀ i ≤ n, ∃ t ∈ Icc start finish, (stepDataOf N).seq (pointStep N V
      ((Real.log (clockAt P V (curve start)) - Real.log (clockAt P V (curve finish))) / n)
      (curve finish)) i = pointStep N V
      ((Real.log (clockAt P V (curve start)) - Real.log (clockAt P V (curve finish))) / n)
      (curve t)) ∧
    (stepDataOf N).total n (pointStep N V
      ((Real.log (clockAt P V (curve start)) - Real.log (clockAt P V (curve finish))) / n)
      (curve finish)) = Real.log (stateAt P V (curve start)) - Real.log (stateAt P V (curve finish)) := by
  obtain ⟨W, hy0, hy, hWℓ, hpt⟩ := path_passage_end N hc V h.degree curve start finish h.ordered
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
    rw [show (n : ℝ) * (Real.log (clockAt P V (curve start)) -
      Real.log (clockAt P V (curve finish))) / n = Real.log (clockAt P V (curve start)) -
      Real.log (clockAt P V (curve finish)) by field_simp, hWℓ] at h2
    exact h2

/-- A restriction of a subarc to a subinterval is a subarc. -/
def ScalarSubarc.restrict {V : PolynomialVectorField} {curve : ℝ → Plane} {start finish : ℝ}
    (h : ScalarSubarc P V curve start finish) {s f : ℝ} (hsf : s < f) (hs : start ≤ s)
    (hf : f ≤ finish) : ScalarSubarc P V curve s f where
  degree := h.degree
  solution := h.solution
  ordered := hsf
  admissible := fun t ht => h.admissible t ⟨le_trans hs ht.1, le_trans ht.2 hf⟩

/-- Bounded step parameters of a subarc are admitted. -/
theorem pointStep_params_of_bound (N : AnnulusData P ε) (V : PolynomialVectorField)
    {B₁ M ℓ : ℝ} (z : Plane) (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region)
    (hM : ∀ x ∈ P.region, ‖N.factor.ordinary (fun j => x (Fin.castAdd 2 j))‖ ≤ M)
    (hcoef : |coefAt N V z| ≤ B₁) (hl : |ℓ| ≤ 1)
    (hB : |ℓ| * B₁ * Real.exp (2 + 2 * |(stepDataOf N).e|) * (stepDataOf N).field.bound < 1 / 2)
    (hεr : ∀ j, ε * Real.exp (2 * |(stepDataOf N).a j| + 2 * |(stepDataOf N).β j|) <
      (stepDataOf N).radius / 2) :
    pointStep N V ℓ z ∈ (stepDataOf N).params := by
  apply (stepDataOf N).params_of_bounds (B₁ := B₁) (εc := ε)
  · exact ⟨by rw [cpInc_pointStep]; exact hcoef, fun j => by
      rw [cpStart_pointStep]; exact (profAt_abs_lt N V z hz j).le⟩
  · rw [cpRatio_pointStep]; exact hl
  · rw [cpRatio_pointStep]; exact hB
  · exact hεr
  · rw [cpOrd_pointStep]
    exact subset_closure ⟨_, hz, by rw [append_castAdd_param]⟩

/-- The constant of a time-constant profile, normalized at the left state, at
a state with logarithmic offset `y`, is the actual profile there. -/
theorem lmConst_actual (N : AnnulusData P ε) (V : PolynomialVectorField) (zs z : Plane)
    (hs : Fin.append (A.parameter V) (planeCoordinates zs) ∈ P.region)
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) (j : Fin N.profiles.count) :
    |lmConst N.profiles.clockPower (fun j => (N.profiles.statePower j : ℝ))
      (fun j => N.profiles.coefficient j (A.parameter V)) (Real.log (stateAt P V zs)) j| *
      Real.exp ((N.profiles.statePower j : ℝ) *
        (Real.log (stateAt P V z) - Real.log (stateAt P V zs))) < ε ∨
    (N.profiles.clockPower j ≠ 0 ∧ lmConst N.profiles.clockPower (fun j => (N.profiles.statePower j : ℝ))
      (fun j => N.profiles.coefficient j (A.parameter V)) (Real.log (stateAt P V zs)) j = 0) := by
  by_cases h0 : N.profiles.clockPower j = 0
  · left
    have hU : 0 < stateAt P V z := N.positive_state _ hz
    have hp := profAt_abs_lt N V z hz j
    simp only [lmConst, h0, if_true]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
    have : (N.profiles.statePower j : ℝ) * Real.log (stateAt P V zs) +
        (N.profiles.statePower j : ℝ) * (Real.log (stateAt P V z) - Real.log (stateAt P V zs)) =
        (N.profiles.statePower j : ℝ) * Real.log (stateAt P V z) := by ring
    rw [this, exp_mul_log_rpow hU]
    simpa [profAt, ScalarProfiles.value, h0, abs_mul, Real.rpow_eq_pow,
      abs_of_nonneg (Real.rpow_nonneg hU.le _)] using hp
  · right
    exact ⟨h0, by simp [lmConst, h0]⟩

end Hilbert16.PowerAnnuli
