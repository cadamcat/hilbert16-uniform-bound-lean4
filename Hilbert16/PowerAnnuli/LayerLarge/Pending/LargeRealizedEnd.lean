import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Large.LargeActual
import Hilbert16.PowerAnnuli.Large.LargeCompact
import Hilbert16.PowerAnnuli.Large.ProdStep
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.Long.LongActual
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortCompact
import Hilbert16.PowerAnnuli.Short.ShortRealized
import Hilbert16.PowerAnnuli.Short.StepActual
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Backward product-step chains of large-weight subarcs: `large_realized_end`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

private theorem log_clock_between_finish (V : PolynomialVectorField) (curve : ℝ → Plane)
    (start finish : ℝ) (h : ScalarSubarc P V curve start finish) (t : ℝ)
    (ht : t ∈ Icc start finish) :
    |Real.log (clockAt P V (curve t)) - Real.log (clockAt P V (curve finish))| ≤
      |Real.log (clockAt P V (curve start)) - Real.log (clockAt P V (curve finish))| := by
  let θ : ℝ → ℝ := fun s => Real.log (clockAt P V (curve s))
  let θ' : ℝ → ℝ := fun s =>
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
      clockAt P V (curve s)
  have hθd : ∀ s ∈ Icc start finish, HasDerivAt θ (θ' s) s := by
    intro s hs
    obtain ⟨hτd, _⟩ := chartAlong_hasDerivAt P V h.degree curve s (h.solution s)
      (h.admissible s hs)
    have hτpos := P.positive_clock _ (h.admissible s hs)
    simpa [θ, θ', clockAt, chartAlong] using hτd.log hτpos.ne'
  have hθ0 : ∀ s ∈ Icc start finish, θ' s ≠ 0 := by
    intro s hs
    have hτpos := P.positive_clock _ (h.admissible s hs)
    exact div_ne_zero (P.clock_nonzero _ (h.admissible s hs)) hτpos.ne'
  obtain ⟨_, hmono, _, _⟩ := clock_reparam_Icc (θ := θ) (θ' := θ')
    (v := fun _ => (0 : ℝ)) (G := fun _ => (0 : ℝ)) h.ordered hθd hθ0
    (fun s _ => by simpa using hasDerivAt_const s (0 : ℝ))
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  change |θ t - θ finish| ≤ |θ start - θ finish|
  rcases hmono with hm | hm
  · have h1 := hm.monotoneOn hst ht ht.1
    have h2 := hm.monotoneOn ht hfi ht.2
    rw [abs_of_nonpos (sub_nonpos.mpr h2),
      abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
    linarith
  · have h1 := hm.antitoneOn ht hfi ht.2
    have h2 := hm.antitoneOn hst ht ht.1
    rw [abs_of_nonneg (sub_nonneg.mpr h1),
      abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
    linarith

/- Proof sketch. Mirror `large_realized` (Large/LargeActual.lean) with the roles of `start` and
`finish` exchanged in the arguments: `TL := clockAt (curve finish)`, `TR := clockAt (curve start)`,
`ℓ := log TR - log TL`, the bounds `hpK`, `hρR`, `hρR'`, `hℓR`, `hℓw` are symmetric in the two
ends (the class `LargeShortClass` is symmetric). Step bounds `hbounds` and admission `hpar` at
every `t ∈ Icc start finish` exactly as there (`subarc_log_between` bounds
`|log T(t) - log T(finish)|` by `|ℓ|` as well: `T` is monotone along the subarc). The chain:
`path_passage_end` (Long/LongActual.lean) gives `W` with `W 0 = 0`, solving
`passField (coefAt (curve finish)) (profAt (curve finish)) O` on `uIcc 0 ℓ`, `W ℓ =
log u(start) - log u(finish)` and the step points equal to `pointStep ... (curve t)`; then
`(stepDataOf N).pchain_actual n hn _ _ _ _ W` (Large/ProdStep.lean) as in `actual_ptotal`
gives the `pseq` points `= pointPStep N V (ℓ / n) (curve t)` for `i ≤ n` (hence in `pparams` by
`hpar`, the third claim) and `exp (ptotal n (pstartStep n (largeArg ...))) = u(start)/u(finish)`
(`pstartStep_largeArg`, `exp_log_ratio`). Membership in `pboundSet` by `mem_boundSet_of_p`. -/
/-- Realized arguments of large-weight subarcs with bounded ratio and bounded
increment, read from the finish: the backward argument lies in the compact
bound set, its chain of product steps is admitted and transfers the finish
state to the start state. Source: 10-terminal.tex:519-530. -/
theorem large_realized_end (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (hm : N.statePower = 1) (hε1 : ε ≤ 1) {C R K M : ℝ} (hC : 0 < C) (hR : 1 ≤ R)
    (hM : ∀ x ∈ P.region, ‖N.factor.ordinary (fun j => x (Fin.castAdd 2 j))‖ ≤ M)
    {n : ℕ} (hn : 0 < n) (hΛn : Real.log R ≤ n)
    (hB : R ^ 2 * K / n * Real.exp (2 + 2 * |(stepDataOf N).e|) * (stepDataOf N).field.bound <
      1 / 2)
    (hεr : ∀ j, ε * Real.exp (2 * |(stepDataOf N).a j| + 2 * |(stepDataOf N).β j|) <
      (stepDataOf N).radius / 2)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hcl : LargeShortClass N C R K V curve start finish) :
    largeArg N V (curve finish) (curve start) ∈ (stepDataOf N).pboundSet n (Real.log R) K
        (R ^ 2 * K / n) ε M n ∧
      (∀ m ≤ n, (stepDataOf N).pseq (StepData.pstartStep n
        (largeArg N V (curve finish) (curve start))) m ∈ (stepDataOf N).pparams) ∧
      (stepDataOf N).popValue n (largeArg N V (curve finish) (curve start)) =
        stateAt P V (curve start) / stateAt P V (curve finish) := by
  obtain ⟨hlo, hhi, hinc⟩ := hcl
  have hreg := h.admissible
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  set S := stepDataOf N with hS
  set B₁ := R ^ 2 * K / n with hB₁
  set TL := clockAt P V (curve finish) with hTL
  set TR := clockAt P V (curve start) with hTR
  set α := N.amplitude (A.parameter V) with hα
  set ℓ := Real.log TR - Real.log TL with hℓ
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hTs : 0 < TL := P.positive_clock _ (hreg finish hfi)
  have hTf : 0 < TR := P.positive_clock _ (hreg start hst)
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hwL : weightAt N V (curve start) = |α| * TR := weightAt_eq N V _
  have hwR : weightAt N V (curve finish) = |α| * TL := weightAt_eq N V _
  have hlo' : C ≤ min (|α| * TL) (|α| * TR) := by
    simpa [hwL, hwR, min_comm] using hlo
  have hhi' : max (|α| * TL) (|α| * TR) ≤ R * min (|α| * TL) (|α| * TR) := by
    simpa [hwL, hwR, max_comm, min_comm] using hhi
  have hinc' : max (|α| * TL) (|α| * TR) - min (|α| * TL) (|α| * TR) ≤ K := by
    simpa [hwL, hwR, max_comm, min_comm] using hinc
  have hαpos : 0 < |α| := by
    by_contra h0
    have : |α| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
    rw [this] at hlo'
    simp at hlo'
    linarith
  have hK : |α| * |TR - TL| = |α * (TR - TL)| := (abs_mul _ _).symm
  have hpK : |α * (TR - TL)| ≤ K := by
    have e : |α * (TR - TL)| = abs (|α| * TR - |α| * TL) := by
      rw [← mul_sub, abs_mul, abs_mul, abs_abs]
    rw [e]
    rcases le_total (|α| * TL) (|α| * TR) with h' | h'
    · rw [max_eq_right h', min_eq_left h'] at hinc'
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left h', min_eq_right h'] at hinc'
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) hpK
  have hρ : 0 < TR / TL := div_pos hTf hTs
  have hρR : TR / TL ≤ R := by
    rw [div_le_iff₀ hTs]
    have h1 : |α| * TR ≤ R * (|α| * TL) :=
      le_trans (le_max_right _ _) (le_trans hhi' (mul_le_mul_of_nonneg_left (min_le_left _ _)
        hR0.le))
    nlinarith
  have hρR' : R⁻¹ ≤ TR / TL := by
    rw [inv_le_iff_one_le_mul₀ hR0, div_mul_eq_mul_div, le_div_iff₀ hTs, one_mul]
    have h1 : |α| * TL ≤ R * (|α| * TR) :=
      le_trans (le_max_left _ _) (le_trans hhi' (mul_le_mul_of_nonneg_left (min_le_right _ _)
        hR0.le))
    nlinarith
  have hlogρ : ℓ = Real.log (TR / TL) := (Real.log_div hTf.ne' hTs.ne').symm
  have hℓR : |ℓ| ≤ Real.log R := by
    rw [hlogρ, abs_le]
    constructor
    · have := Real.log_le_log (inv_pos.mpr hR0) hρR'
      rw [Real.log_inv] at this
      linarith
    · exact Real.log_le_log hρ hρR
  have hℓw : |ℓ| * (|α| * TL) ≤ R * K := by
    have h1 := abs_log_le_mul_abs_sub hρ hρR' hR
    rw [← hlogρ] at h1
    have h2 : |TR / TL - 1| * TL = |TR - TL| := by
      rw [← abs_of_pos hTs, ← abs_mul, abs_of_pos hTs]
      congr 1
      field_simp
    calc
      |ℓ| * (|α| * TL) ≤ R * |TR / TL - 1| * (|α| * TL) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = R * (|α| * |TR - TL|) := by rw [← h2]; ring
      _ ≤ R * K := by rw [hK]; exact mul_le_mul_of_nonneg_left hpK hR0.le
  have hbounds : ∀ t ∈ Icc start finish,
      StepData.StepBounds B₁ ε (pointPStep N V (ℓ / n) (curve t)) := by
    intro t ht
    have hθ := log_clock_between_finish V curve start finish h t ht
    have hθ' : |Real.log (clockAt P V (curve t)) - Real.log TL| ≤ |ℓ| := by
      simpa [hℓ, hTL, hTR] using hθ
    have hTt : 0 < clockAt P V (curve t) := P.positive_clock _ (hreg t ht)
    refine ⟨?_, fun j => ?_⟩
    · rw [cpInc_pointPStep, coefAt_one N hm, abs_mul, abs_mul, abs_div, Nat.abs_cast,
        abs_of_pos hTt]
      have hTtR : clockAt P V (curve t) ≤ R * TL := by
        have h1 : Real.log (clockAt P V (curve t)) - Real.log TL ≤ Real.log R :=
          le_trans (le_abs_self _) (le_trans hθ' hℓR)
        have h2 : Real.log (clockAt P V (curve t)) ≤ Real.log (R * TL) := by
          rw [Real.log_mul hR0.ne' hTs.ne']
          linarith
        exact (Real.log_le_log_iff hTt (by positivity)).mp h2
      calc
        |ℓ| / n * (|α| * clockAt P V (curve t)) ≤ |ℓ| / n * (|α| * (R * TL)) := by
          gcongr
        _ = R * (|ℓ| * (|α| * TL)) / n := by ring
        _ ≤ R * (R * K) / n := by gcongr
        _ = B₁ := by rw [hB₁]; ring
    · rw [cpStart_pointPStep]
      exact (profAt_abs_lt N V _ (hreg t ht) j).le
  have hpar : ∀ t ∈ Icc start finish, pointPStep N V (ℓ / n) (curve t) ∈ S.pparams := by
    intro t ht
    apply S.pparams_of_bounds (hbounds t ht)
    · rw [cpRatio_pointPStep, abs_div, Nat.abs_cast, div_le_one hnR]
      linarith [hℓR]
    · exact hB
    · exact hεr
    · rw [cpOrd_pointPStep]
      exact subset_closure ⟨_, hreg t ht, by rw [append_castAdd_param]⟩
  obtain ⟨W, hy0, hy, hWℓ, hpt⟩ := path_passage_end N hc V h.degree curve start finish
    h.ordered (fun t _ => h.solution t) hreg n hn
  have hchain := S.pchain_actual n hn (coefAt N V (curve finish)) ℓ
    (profAt N V (curve finish)) (N.factor.ordinary (A.parameter V)) W hy0 hy
    (fun i hi _ => by
      obtain ⟨t, ht, heq⟩ := hpt i hi.le
      rw [StepData.pactualStep, heq]
      exact hpar t ht)
  have hstart : StepData.pstartStep n (largeArg N V (curve finish) (curve start)) =
      pointPStep N V (ℓ / n) (curve finish) := by
    rw [pstartStep_largeArg N hm V (curve finish) (curve start) hTs hTf n]
  have h0 : pointPStep N V (ℓ / n) (curve finish) =
      clockPar (ℓ / n * coefAt N V (curve finish)) (ℓ / n)
        (profAt N V (curve finish)) (N.factor.ordinary (A.parameter V)) := by
    simp [pointPStep, StepData.scaleInc, pointStep]
  refine ⟨mem_boundSet_of_p S ?_ (fun i hi => ?_) n le_rfl, ?_⟩
  · refine ⟨?_, ?_, ?_, fun j => ?_, ?_, ?_⟩
    · simpa [largeArg] using hpK
    · simp only [largeArg, cpRatio_clockPar]
      rw [Real.exp_neg, Real.exp_log hR0]
      exact hρR'
    · simp only [largeArg, cpRatio_clockPar]
      rw [Real.exp_log hR0]
      exact hρR
    · simp only [largeArg, cpStart_clockPar]
      exact (profAt_abs_lt N V _ (hreg finish hfi) j).le
    · simp only [largeArg, cpOrd_clockPar]
      exact subset_closure ⟨_, hreg finish hfi, by rw [append_castAdd_param]⟩
    · simp only [largeArg, cpOrd_clockPar]
      have := hM _ (hreg finish hfi)
      rwa [append_castAdd_param] at this
  · rw [hstart, h0, (hchain i hi.le).1, StepData.pactualStep]
    obtain ⟨t, ht, heq⟩ := hpt i hi.le
    rw [heq]
    exact hbounds t ht
  · refine ⟨?_, ?_⟩
    · intro m hm
      rw [hstart, h0, (hchain m hm).1, StepData.pactualStep]
      obtain ⟨t, ht, heq⟩ := hpt m hm
      rw [heq]
      exact hpar t ht
    · unfold StepData.popValue
      rw [hstart, h0]
      have htotal := (hchain n le_rfl).2
      have hnR' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hstep : (n : ℝ) * ℓ / n = ℓ := by field_simp
      rw [hstep, hWℓ] at htotal
      rw [htotal]
      exact exp_log_ratio (N.positive_state _ (hreg finish hfi))
        (N.positive_state _ (hreg start hst))

end Hilbert16.PowerAnnuli
