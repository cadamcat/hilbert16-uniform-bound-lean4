import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Large.LargeCompact
import Hilbert16.PowerAnnuli.Large.ProdStep
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.Pending.SubarcLogBetween
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortCompact
import Hilbert16.PowerAnnuli.Short.ShortRealized
import Hilbert16.PowerAnnuli.Short.StepActual
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Realized arguments of large-weight passages with bounded ratio

For annulus data `Du = A T u F(X)` and a subarc whose end weights `w = |A| T`
have ratio at most `R` and difference at most `K`, the product of the
logarithmic clock length and the weight stays below `R² K` at every point.
Hence the chain of `n` product steps of length `log(T_R / T_L) / n` is
admitted, the argument `(A (T_R - T_L), T_R / T_L, X_L, O)` lies in the
compact bound set, and the large-weight transfer of that argument is the
actual state ratio `u_R / u_L`.
Source: 10-terminal.tex:76-95, 519-530.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- The large-weight argument of a subarc. -/
def largeArg (N : AnnulusData P ε) (V : PolynomialVectorField) (zL zR : Plane) :
    ClockPar N.profiles.count N.factor.ordinaryCount :=
  clockPar (N.amplitude (A.parameter V) * (clockAt P V zR - clockAt P V zL))
    (clockAt P V zR / clockAt P V zL) (profAt N V zL) (N.factor.ordinary (A.parameter V))

/-- The product step parameters at a point of a trajectory. -/
def pointPStep (N : AnnulusData P ε) (V : PolynomialVectorField) (ℓ : ℝ) (z : Plane) :
    ClockPar N.profiles.count N.factor.ordinaryCount :=
  StepData.scaleInc (pointStep N V ℓ z)

@[simp] theorem cpInc_pointPStep (N : AnnulusData P ε) (V : PolynomialVectorField) (ℓ : ℝ)
    (z : Plane) : cpInc (pointPStep N V ℓ z) = ℓ * coefAt N V z := by
  simp [pointPStep, StepData.scaleInc]
@[simp] theorem cpRatio_pointPStep (N : AnnulusData P ε) (V : PolynomialVectorField) (ℓ : ℝ)
    (z : Plane) : cpRatio (pointPStep N V ℓ z) = ℓ := by
  simp [pointPStep, StepData.scaleInc]
@[simp] theorem cpStart_pointPStep (N : AnnulusData P ε) (V : PolynomialVectorField) (ℓ : ℝ)
    (z : Plane) : cpStart (pointPStep N V ℓ z) = profAt N V z := by
  simp [pointPStep, StepData.scaleInc]
@[simp] theorem cpOrd_pointPStep (N : AnnulusData P ε) (V : PolynomialVectorField) (ℓ : ℝ)
    (z : Plane) : cpOrd (pointPStep N V ℓ z) = N.factor.ordinary (A.parameter V) := by
  simp [pointPStep, StepData.scaleInc]

/-- An actual subarc is transferred by the chain of `n` product steps when all
intermediate product step parameters are admitted. -/
theorem actual_ptotal (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish) (n : ℕ) (hn : 0 < n)
    (hpar : ∀ t ∈ Icc start finish, pointPStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve t) ∈ (stepDataOf N).pparams) :
    (∀ i ≤ n, ∃ t ∈ Icc start finish, (stepDataOf N).pseq (pointPStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve start)) i = pointPStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve t)) ∧
    Real.exp ((stepDataOf N).ptotal n (pointPStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve start))) = stateAt P V (curve finish) / stateAt P V (curve start) := by
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  obtain ⟨W, hy0, hy, hWℓ, hpt⟩ := path_passage N hc V h.degree curve start finish h.ordered
    (fun t _ => h.solution t) h.admissible n hn
  have hchain := (stepDataOf N).pchain_actual n hn _ _ _ _ W hy0 hy fun i hi _ => by
    obtain ⟨t, ht, heq⟩ := hpt i hi.le
    rw [StepData.pactualStep, heq]
    exact hpar t ht
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h0 : pointPStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve start) = clockPar
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n *
        coefAt N V (curve start))
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (profAt N V (curve start)) (N.factor.ordinary (A.parameter V)) := by
    simp [pointPStep, StepData.scaleInc, pointStep]
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨t, ht, heq⟩ := hpt i hi
    refine ⟨t, ht, ?_⟩
    rw [h0, (hchain i hi).1, StepData.pactualStep, heq]
    rfl
  · have h2 := (hchain n le_rfl).2
    rw [show (n : ℝ) * (Real.log (clockAt P V (curve finish)) -
      Real.log (clockAt P V (curve start))) / n = Real.log (clockAt P V (curve finish)) -
      Real.log (clockAt P V (curve start)) by field_simp, hWℓ] at h2
    rw [h0, h2]
    exact exp_log_ratio (N.positive_state _ (h.admissible start hst))
      (N.positive_state _ (h.admissible finish hfi))

/-- An actual path segment whose chain of product steps is admitted is
transferred by the chain. -/
theorem path_ptotal (N : AnnulusData P ε) (hc : N.clockPower = 1)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (start finish : ℝ)
    (hlt : start < finish)
    (hsol : ∀ t ∈ Icc start finish, HasDerivAt curve (V.toFun (curve t)) t)
    (hreg : ∀ t ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve t)) ∈ P.region)
    (n : ℕ) (hn : 0 < n)
    (hdom : pointPStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve start) ∈ (stepDataOf N).pchainDom n) :
    Real.exp ((stepDataOf N).ptotal n (pointPStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve start))) = stateAt P V (curve finish) / stateAt P V (curve start) := by
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr hlt.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr hlt.le
  obtain ⟨W, hy0, hy, hWℓ, -⟩ := path_passage N hc V hV curve start finish hlt hsol hreg n hn
  have h0 : pointPStep N V
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (curve start) = clockPar
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n *
        coefAt N V (curve start))
      ((Real.log (clockAt P V (curve finish)) - Real.log (clockAt P V (curve start))) / n)
      (profAt N V (curve start)) (N.factor.ordinary (A.parameter V)) := by
    simp [pointPStep, StepData.scaleInc, pointStep]
  rw [h0] at hdom ⊢
  have hchain := (stepDataOf N).pchain_actual n hn _ _ _ _ W hy0 hy fun i hi hseq => by
    rw [← hseq]
    exact hdom i hi
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h2 := (hchain n le_rfl).2
  rw [show (n : ℝ) * (Real.log (clockAt P V (curve finish)) -
    Real.log (clockAt P V (curve start))) / n = Real.log (clockAt P V (curve finish)) -
    Real.log (clockAt P V (curve start)) by field_simp, hWℓ] at h2
  rw [h2]
  exact exp_log_ratio (N.positive_state _ (hreg start hst)) (N.positive_state _ (hreg finish hfi))

/-- For state power one the coefficient is the amplitude times the clock. -/
theorem coefAt_one (N : AnnulusData P ε) (hm : N.statePower = 1) (V : PolynomialVectorField)
    (z : Plane) : coefAt N V z = N.amplitude (A.parameter V) * clockAt P V z := by
  unfold coefAt
  rw [hm]
  simp

/-- The first product step of a large-weight argument is the product step at
the left end. -/
theorem pstartStep_largeArg (N : AnnulusData P ε) (hm : N.statePower = 1)
    (V : PolynomialVectorField) (zL zR : Plane) (hL : 0 < clockAt P V zL)
    (hR : 0 < clockAt P V zR) (n : ℕ) :
    StepData.pstartStep n (largeArg N V zL zR) =
      pointPStep N V ((Real.log (clockAt P V zR) - Real.log (clockAt P V zL)) / n) zL := by
  have hlog : Real.log (clockAt P V zR / clockAt P V zL) =
      Real.log (clockAt P V zR) - Real.log (clockAt P V zL) := Real.log_div hR.ne' hL.ne'
  have hinc : N.amplitude (A.parameter V) * (clockAt P V zR - clockAt P V zL) *
      logSlope (clockAt P V zR / clockAt P V zL) / n =
      (Real.log (clockAt P V zR) - Real.log (clockAt P V zL)) / n * coefAt N V zL := by
    rw [coefAt_one N hm, ← hlog, ← sub_one_mul_logSlope]
    have : clockAt P V zR - clockAt P V zL =
        clockAt P V zL * (clockAt P V zR / clockAt P V zL - 1) := by
      field_simp
    rw [this]
    ring
  simp only [StepData.pstartStep, largeArg, pointPStep, StepData.scaleInc, pointStep,
    cpInc_clockPar, cpRatio_clockPar, cpStart_clockPar, cpOrd_clockPar]
  rw [hinc, hlog]

/-- `|log ρ| ≤ R |ρ - 1|` for `R⁻¹ ≤ ρ ≤ R`. -/
theorem abs_log_le_mul_abs_sub {ρ R : ℝ} (hρ : 0 < ρ) (h1 : R⁻¹ ≤ ρ) (hR1 : 1 ≤ R) :
    |Real.log ρ| ≤ R * |ρ - 1| := by
  rcases le_total 1 ρ with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h), abs_of_nonneg (by linarith)]
    have := Real.log_le_sub_one_of_pos hρ
    nlinarith
  · rw [abs_of_nonpos (Real.log_nonpos hρ.le h), abs_of_nonpos (by linarith)]
    have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hρ)
    rw [Real.log_inv] at h2
    have h3 : ρ⁻¹ - 1 = (1 - ρ) * ρ⁻¹ := by field_simp
    have h4 : ρ⁻¹ ≤ R := by
      rw [inv_le_comm₀ hρ (lt_of_lt_of_le one_pos hR1)]; exact h1
    have h5 : (1 - ρ) * ρ⁻¹ ≤ (1 - ρ) * R := mul_le_mul_of_nonneg_left h4 (by linarith)
    nlinarith

/-- The class of subarcs with large end weights of ratio at most `R` and
difference at most `K`. -/
def LargeShortClass {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusData P ε) (C R K : ℝ)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) : Prop :=
  C ≤ min (weightAt N V (curve start)) (weightAt N V (curve finish)) ∧
    max (weightAt N V (curve start)) (weightAt N V (curve finish)) ≤
      R * min (weightAt N V (curve start)) (weightAt N V (curve finish)) ∧
    max (weightAt N V (curve start)) (weightAt N V (curve finish)) -
      min (weightAt N V (curve start)) (weightAt N V (curve finish)) ≤ K

theorem weightAt_eq (N : AnnulusData P ε) (V : PolynomialVectorField) (z : Plane) :
    weightAt N V z = |N.amplitude (A.parameter V)| * clockAt P V z := by
  unfold weightAt logPowerWeight clockAt
  rw [append_castAdd_param]

theorem mem_boundSet_of_p {r k : ℕ} (S : StepData r k) {n : ℕ} {Λ B B₁ εc M : ℝ}
    {w : ClockPar r k} (hw : w ∈ S.baseBox Λ B εc M)
    (hs : ∀ i < n, StepData.StepBounds B₁ εc (S.pseq (StepData.pstartStep n w) i)) :
    ∀ i ≤ n, w ∈ S.pboundSet n Λ B B₁ εc M i
  | 0, _ => hw
  | i + 1, hi => ⟨mem_boundSet_of_p S hw hs i (by omega), hs i (by omega)⟩

/-- Realized arguments of large-weight subarcs with bounded ratio and bounded
increment: compact bound set and transfer. -/
theorem large_realized (N : AnnulusData P ε) (hc : N.clockPower = 1) (hm : N.statePower = 1)
    (hε1 : ε ≤ 1) {C R K M : ℝ} (hC : 0 < C) (hR : 1 ≤ R)
    (hM : ∀ x ∈ P.region, ‖N.factor.ordinary (fun j => x (Fin.castAdd 2 j))‖ ≤ M)
    {n : ℕ} (hn : 0 < n) (hΛn : Real.log R ≤ n)
    (hB : R ^ 2 * K / n * Real.exp (2 + 2 * |(stepDataOf N).e|) * (stepDataOf N).field.bound <
      1 / 2)
    (hεr : ∀ j, ε * Real.exp (2 * |(stepDataOf N).a j| + 2 * |(stepDataOf N).β j|) <
      (stepDataOf N).radius / 2)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hcl : LargeShortClass N C R K V curve start finish) :
    largeArg N V (curve start) (curve finish) ∈ (stepDataOf N).pboundSet n (Real.log R) K
        (R ^ 2 * K / n) ε M n ∧
      (stepDataOf N).popValue n (largeArg N V (curve start) (curve finish)) =
        stateAt P V (curve finish) / stateAt P V (curve start) := by
  obtain ⟨hlo, hhi, hinc⟩ := hcl
  have hreg := h.admissible
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  set S := stepDataOf N with hS
  set B₁ := R ^ 2 * K / n with hB₁
  set TL := clockAt P V (curve start) with hTL
  set TR := clockAt P V (curve finish) with hTR
  set α := N.amplitude (A.parameter V) with hα
  set ℓ := Real.log TR - Real.log TL with hℓ
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hTs : 0 < TL := P.positive_clock _ (hreg start hst)
  have hTf : 0 < TR := P.positive_clock _ (hreg finish hfi)
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  have hwL : weightAt N V (curve start) = |α| * TL := weightAt_eq N V _
  have hwR : weightAt N V (curve finish) = |α| * TR := weightAt_eq N V _
  -- the amplitude is nonzero
  have hlo' : C ≤ min (|α| * TL) (|α| * TR) := by
    have := hlo; rwa [hwL, hwR] at this
  have hhi' : max (|α| * TL) (|α| * TR) ≤ R * min (|α| * TL) (|α| * TR) := by
    have := hhi; rwa [hwL, hwR] at this
  have hinc' : max (|α| * TL) (|α| * TR) - min (|α| * TL) (|α| * TR) ≤ K := by
    have := hinc; rwa [hwL, hwR] at this
  have hαpos : 0 < |α| := by
    by_contra h0
    have : |α| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
    rw [this] at hlo'
    simp at hlo'
    linarith
  have hK : |α| * |TR - TL| = |α * (TR - TL)| := (abs_mul _ _).symm
  have hpK : |α * (TR - TL)| ≤ K := by
    have e : |α * (TR - TL)| = abs (|α| * TR - |α| * TL) := by rw [← mul_sub, abs_mul, abs_mul, abs_abs]
    rw [e]
    rcases le_total (|α| * TL) (|α| * TR) with h' | h'
    · rw [max_eq_right h', min_eq_left h'] at hinc'
      rw [abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left h', min_eq_right h'] at hinc'
      rw [abs_of_nonpos (by linarith)]; linarith
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) hpK
  -- the clock ratio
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
      rw [Real.log_inv] at this; linarith
    · exact Real.log_le_log hρ hρR
  -- the product of the length and the left weight
  have hℓw : |ℓ| * (|α| * TL) ≤ R * K := by
    have h1 := abs_log_le_mul_abs_sub hρ hρR' hR
    rw [← hlogρ] at h1
    have h2 : |TR / TL - 1| * TL = |TR - TL| := by
      rw [← abs_of_pos hTs, ← abs_mul, abs_of_pos hTs]
      congr 1; field_simp
    calc |ℓ| * (|α| * TL) ≤ R * |TR / TL - 1| * (|α| * TL) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = R * (|α| * |TR - TL|) := by rw [← h2]; ring
      _ ≤ R * K := by rw [hK]; exact mul_le_mul_of_nonneg_left hpK hR0.le
  have hbounds : ∀ t ∈ Icc start finish,
      StepData.StepBounds B₁ ε (pointPStep N V (ℓ / n) (curve t)) := by
    intro t ht
    obtain ⟨hθ, -⟩ := subarc_log_between hε1 N hc V curve start finish h t ht
    have hTt : 0 < clockAt P V (curve t) := P.positive_clock _ (hreg t ht)
    refine ⟨?_, fun j => ?_⟩
    · rw [cpInc_pointPStep, coefAt_one N hm, abs_mul, abs_mul, abs_div, Nat.abs_cast,
        abs_of_pos hTt]
      have hTtR : clockAt P V (curve t) ≤ R * TL := by
        have h1 : Real.log (clockAt P V (curve t)) - Real.log TL ≤ Real.log R :=
          le_trans (le_abs_self _) (le_trans hθ hℓR)
        have h2 : Real.log (clockAt P V (curve t)) ≤ Real.log (R * TL) := by
          rw [Real.log_mul hR0.ne' hTs.ne']; linarith
        exact (Real.log_le_log_iff hTt (by positivity)).mp h2
      calc |ℓ| / n * (|α| * clockAt P V (curve t)) ≤ |ℓ| / n * (|α| * (R * TL)) := by
            gcongr
        _ = R * (|ℓ| * (|α| * TL)) / n := by ring
        _ ≤ R * (R * K) / n := by gcongr
        _ = B₁ := by rw [hB₁]; ring
    · rw [cpStart_pointPStep]
      exact (profAt_abs_lt N V _ (hreg t ht) j).le
  have hpar : ∀ t ∈ Icc start finish, pointPStep N V (ℓ / n) (curve t) ∈ S.pparams := by
    intro t ht
    apply S.pparams_of_bounds (hbounds t ht)
    · rw [cpRatio_pointPStep, abs_div, Nat.abs_cast, div_le_one hnR]; linarith
    · exact hB
    · exact hεr
    · rw [cpOrd_pointPStep]
      exact subset_closure ⟨_, hreg t ht, by rw [append_castAdd_param]⟩
  obtain ⟨hseq, hval⟩ := actual_ptotal N hc V curve start finish h n hn hpar
  have hstart := pstartStep_largeArg N hm V (curve start) (curve finish) hTs hTf n
  refine ⟨mem_boundSet_of_p S ?_ (fun i hi => ?_) n le_rfl, ?_⟩
  · refine ⟨?_, ?_, ?_, fun j => ?_, ?_, ?_⟩
    · simpa [largeArg] using hpK
    · simp only [largeArg, cpRatio_clockPar]
      rw [Real.exp_neg, Real.exp_log hR0]; exact hρR'
    · simp only [largeArg, cpRatio_clockPar]
      rw [Real.exp_log hR0]; exact hρR
    · simp only [largeArg, cpStart_clockPar]
      exact (profAt_abs_lt N V _ (hreg start hst) j).le
    · simp only [largeArg, cpOrd_clockPar]
      exact subset_closure ⟨_, hreg start hst, by rw [append_castAdd_param]⟩
    · simp only [largeArg, cpOrd_clockPar]
      have := hM _ (hreg start hst)
      rwa [append_castAdd_param] at this
  · rw [hstart]
    obtain ⟨t, ht, heq⟩ := hseq i hi.le
    rw [heq]
    exact hbounds t ht
  · unfold StepData.popValue
    rw [hstart]
    exact hval

end Hilbert16.PowerAnnuli
