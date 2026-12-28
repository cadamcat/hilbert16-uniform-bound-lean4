import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Long.LongLayer
import Hilbert16.PowerAnnuli.Long.LongMain
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.Long.LongSystem
import Hilbert16.PowerAnnuli.Pending.UnitClockDynamics
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortCompact
import Hilbert16.PowerAnnuli.Short.StepActual
import Hilbert16.PowerAnnuli.Short.StepChain
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Trims of actual subarcs as step chains

Along an actual path segment the logarithmic state normalized at either end
solves the normalized passage equation with the coefficient and profiles of
that end. When the chain of `n` steps from an end is admitted, its total is
the logarithmic state displacement to the other end. At actual chart values
the packed trim arguments of a long letter are the short-passage arguments of
the trims.
Source: 10-terminal.tex:76-95, 160-194.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- The normalized passage along an actual path segment, normalized at its
right end. -/
theorem path_passage_end (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hlt : start < finish)
    (hsol : ∀ t ∈ Icc start finish, HasDerivAt curve (V.toFun (curve t)) t)
    (hreg : ∀ t ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve t)) ∈ P.region)
    (n : ℕ) (hn : 0 < n) :
    ∃ W : ℝ → ℝ, W 0 = 0 ∧
      (∀ s ∈ uIcc 0 (Real.log (clockAt P V (curve start)) -
          Real.log (clockAt P V (curve finish))),
        HasDerivAt W ((stepDataOf N).passField (coefAt N V (curve finish))
          (profAt N V (curve finish)) (N.factor.ordinary (A.parameter V)) s (W s)) s) ∧
      W (Real.log (clockAt P V (curve start)) - Real.log (clockAt P V (curve finish))) =
        Real.log (stateAt P V (curve start)) - Real.log (stateAt P V (curve finish)) ∧
      ∀ i ≤ n, ∃ t ∈ Icc start finish, (stepDataOf N).actualStep n (coefAt N V (curve finish))
        (Real.log (clockAt P V (curve start)) - Real.log (clockAt P V (curve finish)))
        (profAt N V (curve finish)) (N.factor.ordinary (A.parameter V)) W i =
        pointStep N V ((Real.log (clockAt P V (curve start)) -
          Real.log (clockAt P V (curve finish))) / n) (curve t) := by
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr hlt.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr hlt.le
  set p := A.parameter V with hp
  set TR := clockAt P V (curve finish) with hTR
  set UR := stateAt P V (curve finish) with hUR
  set θ : ℝ → ℝ := fun t => Real.log (clockAt P V (curve t)) - Real.log TR with hθ
  set v : ℝ → ℝ := fun t => Real.log (stateAt P V (curve t)) - Real.log UR with hv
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
  set ℓ := θ start with hℓ
  have hθf : θ finish = 0 := by simp [hθ, hTR]
  have hvf : v finish = 0 := by simp [hv, hUR]
  have hθc : ContinuousOn θ (uIcc start finish) := by
    rw [uIcc_of_le hlt.le]
    exact fun t ht => (hθd t ht).continuousAt.continuousWithinAt
  have hivt : ∀ s ∈ uIcc 0 ℓ, ∃ t ∈ Icc start finish, θ t = s := by
    intro s hs
    have hs' : s ∈ uIcc (θ start) (θ finish) := by rw [hθf, uIcc_comm]; exact hs
    obtain ⟨t, ht, hts⟩ := intermediate_value_uIcc hθc hs'
    rw [uIcc_of_le hlt.le] at ht
    exact ⟨t, ht, hts⟩
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · have h0 := hW finish hfi
    rw [hθf, hvf] at h0
    exact h0
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := hivt s hs
    have hGt : G t = (stepDataOf N).passField (coefAt N V (curve finish))
        (profAt N V (curve finish)) (N.factor.ordinary p) (θ t) (W (θ t)) := by
      rw [hW t ht]
      exact (passField_actual N V (curve finish) (curve t) (hreg finish hfi) (hreg t ht)).symm
    rw [← hGt]
    exact hWd t ht
  · exact hW start hst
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
    · exact coef_shift_at N V (curve finish) (curve t) (hreg finish hfi) (hreg t ht)
    · exact prof_shift_at N V (curve finish) (curve t) (hreg finish hfi) (hreg t ht)

/-- The chain from the right end of an admitted actual segment is the
logarithmic state displacement to the left end. -/
theorem path_log_total_end (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hlt : start < finish)
    (hsol : ∀ t ∈ Icc start finish, HasDerivAt curve (V.toFun (curve t)) t)
    (hreg : ∀ t ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve t)) ∈ P.region)
    (n : ℕ) (hn : 0 < n)
    (hdom : pointStep N V
      ((Real.log (clockAt P V (curve start)) - Real.log (clockAt P V (curve finish))) / n)
      (curve finish) ∈ (stepDataOf N).chainDom n) :
    (stepDataOf N).total n (pointStep N V
      ((Real.log (clockAt P V (curve start)) - Real.log (clockAt P V (curve finish))) / n)
      (curve finish)) = Real.log (stateAt P V (curve start)) - Real.log (stateAt P V (curve finish)) ∧
    ∀ i ≤ n, ∃ t ∈ Icc start finish, (stepDataOf N).seq (pointStep N V
      ((Real.log (clockAt P V (curve start)) - Real.log (clockAt P V (curve finish))) / n)
      (curve finish)) i = pointStep N V
      ((Real.log (clockAt P V (curve start)) - Real.log (clockAt P V (curve finish))) / n)
      (curve t) := by
  obtain ⟨W, hy0, hy, hWℓ, hpt⟩ := path_passage_end N hc V hV curve start finish hlt hsol hreg n hn
  have hchain := (stepDataOf N).chain_actual n hn _ _ _ _ W hy0 hy fun i hi hseq => by
    rw [← hseq]
    exact hdom i hi
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨?_, fun i hi => ?_⟩
  · have h2 := (hchain n le_rfl).2
    rw [show (n : ℝ) * (Real.log (clockAt P V (curve start)) -
      Real.log (clockAt P V (curve finish))) / n = Real.log (clockAt P V (curve start)) -
      Real.log (clockAt P V (curve finish)) by field_simp, hWℓ] at h2
    exact h2
  · obtain ⟨t, ht, heq⟩ := hpt i hi
    exact ⟨t, ht, by rw [← heq]; exact (hchain i hi).1⟩

/-- The chain from the left end of an admitted actual segment is the
logarithmic state displacement to the right end. -/
theorem path_log_total (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hlt : start < finish)
    (hsol : ∀ t ∈ Icc start finish, HasDerivAt curve (V.toFun (curve t)) t)
    (hreg : ∀ t ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve t)) ∈ P.region)
    (n : ℕ) (hn : 0 < n)
    (hdom : pointStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve start) ∈ (stepDataOf N).chainDom n) :
    (stepDataOf N).total n (pointStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve start)) = Real.log (stateAt P V (curve finish)) - Real.log (stateAt P V (curve start)) := by
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr hlt.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr hlt.le
  have h := path_total N hc V hV curve start finish hlt hsol hreg n hn hdom
  have hUs := N.positive_state _ (hreg start hst)
  have hUf := N.positive_state _ (hreg finish hfi)
  have h2 : Real.exp (Real.log (stateAt P V (curve finish)) - Real.log (stateAt P V (curve start))) =
      stateAt P V (curve finish) / stateAt P V (curve start) := exp_log_ratio hUs hUf
  rw [← h2] at h
  exact Real.exp_injective h

namespace LongLetterData

variable {r k : ℕ} (G : LongLetterData r k)

/-- Packed trim arguments at actual chart values are short-passage arguments
with the given clock ratio. -/
theorem trimRaw_actual (N : AnnulusData P ε) (G : LongLetterData N.profiles.count N.factor.ordinaryCount)
    (hW : LongFit N G.W) (V : PolynomialVectorField) (z : Plane)
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) (c : ℝ) :
    G.trimRaw (N.amplitude (A.parameter V)) (fun j => N.profiles.coefficient j (A.parameter V))
      (N.factor.ordinary (A.parameter V)) (Real.log (clockAt P V z)) (Real.log (stateAt P V z)) c =
      clockPar (coefAt N V z) c (profAt N V z) (N.factor.ordinary (A.parameter V)) := by
  have hT : 0 < clockAt P V z := P.positive_clock _ hz
  have hU : 0 < stateAt P V z := N.positive_state _ hz
  unfold trimRaw
  rw [hW.e, hW.aq, hW.β]
  congr 1
  · rw [Real.exp_add, Real.exp_log hT, exp_mul_log_zpow hU]
    unfold coefAt
    ring
  · funext j
    simp only [profAt, ScalarProfiles.value]
    rw [Real.exp_add, exp_mul_log_rpow hT, exp_mul_log_rpow hU, Real.rpow_eq_pow, Real.rpow_eq_pow]
    ring

end LongLetterData

theorem startStep_clockPar {r k : ℕ} (n : ℕ) (b c : ℝ) (X : Space r) (O : Space k) :
    StepData.startStep (r := r) (k := k) n (clockPar b c X O) = clockPar b (Real.log c / n) X O := by
  simp [StepData.startStep]

#print axioms path_log_total_end
#print axioms path_log_total

end Hilbert16.PowerAnnuli
