import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CompatibleRates
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.Envelope
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.LogCorrection
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
/-!
Compatible retained logarithms and the independently corrected preceding
logarithm share one forward cut and one vanishing error modulus. These
are the analytic corrections used in §3, lines 413–422, before the final
angular narrowing.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The independent actual Cauchy correction of a full raw logarithm,
using the clipped full coupled cut as its source domain. -/
noncomputable def correctedFullRawLog (G : CoupledFamily A E p ell)
    (i : ι) (ub : ℝ) (r : Fin m) (z : ℂ) : ℂ :=
  fullRawLog G i r z - (Complex.I / 2) * areaCauchyTransform
    (zeroExtendedPathDefect
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩ {w : ℂ | ub < w.re})
      (fullRawLog G i r)) z

/-- Use the compatible lift at retained indices and the independent
correction at preceding indices. -/
noncomputable def correctedCoupledLogarithm (G : CoupledFamily A E p ell)
    (i : ι) (ub : ℝ) (r : Fin m) : ℂ → ℂ :=
  if p ≤ r then liftedFullCoupledLogarithm G i ub r else correctedFullRawLog G i ub r

/-- The actual retained scales and retained-or-preceding logarithms have
one common vanishing error on all ready clipped cuts beyond a common
floor. The retained logarithms keep their exact exponential identity. -/
theorem exists_coupled_proxy_corrections_on_ready_cuts (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ) (error : VanishingModulus)
      (cutFloor : ℝ), 0 < K ∧ 0 ≤ cutFloor ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (ub : ℝ), cutFloor ≤ ub → (A.test i).workingAnchor - R.backstep ≤ ub →
        (∀ u, ub ≤ u → far.threshold.Ready (A.test i).path u) →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        (∀ z ∈ U, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r → AnalyticOnNhd ℂ (correctedFullCoupledRate G i ub r) U) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (correctedCoupledLogarithm G i ub r) U) ∧
        (∀ r z, p ≤ r → z ∈ U → Complex.exp (correctedCoupledLogarithm G i ub r z) =
          correctedFullCoupledRate G i ub r z) ∧
        (∀ r z, p ≤ r → z ∈ U →
          ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤ error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ U →
          ‖correctedCoupledLogarithm G i ub r z - fullRawLog G i r z‖ ≤ error.value z.re) ∧
        (∀ r z, p ≤ r →
          ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤
            K * Real.exp (-ub)) := by
  obtain ⟨retainedFar, K, scaleError, logError, cutFloor, hK, hcutFloor, hQ, hretained⟩ :=
    exists_compatible_retained_corrections_on_ready_cuts G Q
  obtain ⟨precedingFar, _, _, precedingError, _, _, _, hpreceding⟩ :=
    exists_fullRawLog_correction_common_error_on_ready_cuts G Q
  let far := combineCoupledFarThreshold retainedFar precedingFar
  let error : VanishingModulus :=
    ⟨fun u => scaleError.value u + logError.value u + precedingError.value u,
      fun u => add_nonneg (add_nonneg (scaleError.nonnegative u) (logError.nonnegative u))
        (precedingError.nonnegative u), by
      simpa only [add_zero] using
        (scaleError.tends_zero.add logError.tends_zero).add precedingError.tends_zero⟩
  have hscaleError (u : ℝ) : scaleError.value u ≤ error.value u := by
    change scaleError.value u ≤ scaleError.value u + logError.value u + precedingError.value u
    linarith [logError.nonnegative u, precedingError.nonnegative u]
  have hlogError (u : ℝ) : logError.value u ≤ error.value u := by
    change logError.value u ≤ scaleError.value u + logError.value u + precedingError.value u
    linarith [scaleError.nonnegative u, precedingError.nonnegative u]
  have hprecedingError (u : ℝ) : precedingError.value u ≤ error.value u := by
    change precedingError.value u ≤ scaleError.value u + logError.value u + precedingError.value u
    linarith [scaleError.nonnegative u, logError.nonnegative u]
  refine ⟨far, K, error, cutFloor, hK, hcutFloor,
    fun i u h => hQ i u (combineCoupledFarThreshold_ready h).1, ?_⟩
  intro i ub hub hanchor hcutReady
  let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
    {z : ℂ | ub < z.re}
  have hretainedOn := hretained i ub hub hanchor
    (fun u hu => (combineCoupledFarThreshold_ready (hcutReady u hu)).1)
  have hprecedingOn (r : Fin m) (hr : r.val + 1 = p.val) :
      AnalyticOnNhd ℂ (correctedFullRawLog G i ub r) U ∧
        ∀ z, ‖correctedFullRawLog G i ub r z - fullRawLog G i r z‖ ≤
          precedingError.value z.re := by
    obtain ⟨_, _, hhol, _, _, hbound, _⟩ :=
      hpreceding i ub (hcutFloor.trans hub) hanchor
        (fun u hu => (combineCoupledFarThreshold_ready (hcutReady u hu)).2) r (by omega)
    refine ⟨hhol, ?_⟩
    intro z
    have heq : correctedFullRawLog G i ub r z - fullRawLog G i r z =
        -((Complex.I / 2) * areaCauchyTransform
          (zeroExtendedPathDefect U (fullRawLog G i r)) z) := by
      dsimp only [correctedFullRawLog, U]
      ring
    rw [heq, norm_neg]
    exact hbound z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hcutReady z.re hz.2.le
  · intro r hr
    obtain ⟨_, hscale, _, _, _, _, _⟩ := hretainedOn r hr
    exact hscale
  · intro r hr
    by_cases hpr : p ≤ r
    · rw [correctedCoupledLogarithm, ite_eq_left hpr]
      obtain ⟨_, _, hlog, _, _, _, _⟩ := hretainedOn r hpr
      exact hlog
    · rw [correctedCoupledLogarithm, ite_eq_right hpr]
      exact (hprecedingOn r (hr.resolve_left hpr)).1
  · intro r z hr hz
    rw [correctedCoupledLogarithm, ite_eq_left hr]
    obtain ⟨_, _, _, hidentity, _, _, _⟩ := hretainedOn r hr
    exact hidentity z hz
  · intro r z hr hz
    obtain ⟨_, _, _, _, hscale, _, _⟩ := hretainedOn r hr
    exact (hscale z hz).trans (hscaleError z.re)
  · intro r z hr hz
    by_cases hpr : p ≤ r
    · rw [correctedCoupledLogarithm, ite_eq_left hpr]
      obtain ⟨_, _, _, _, _, hlog, _⟩ := hretainedOn r hpr
      exact (hlog z hz).trans (hlogError z.re)
    · rw [correctedCoupledLogarithm, ite_eq_right hpr]
      exact ((hprecedingOn r (hr.resolve_left hpr)).2 z).trans (hprecedingError z.re)
  · intro r z hr
    obtain ⟨_, _, _, _, _, _, hcut⟩ := hretainedOn r hr
    exact hcut z

/-- The coupled corrections on all sufficiently late cuts, obtained from
the common cut floor, the member window and eventual readiness. -/
theorem exists_coupled_proxy_corrections (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ) (error : VanishingModulus), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i, ∃ start : ℝ, 0 ≤ start ∧ ∀ ub : ℝ, start ≤ ub →
        let U := fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
          {z : ℂ | ub < z.re}
        (∀ z ∈ U, far.threshold.Ready (A.test i).path z.re) ∧
        (∀ r : Fin m, p ≤ r → AnalyticOnNhd ℂ (correctedFullCoupledRate G i ub r) U) ∧
        (∀ r : Fin m, p ≤ r ∨ r.val + 1 = p.val →
          AnalyticOnNhd ℂ (correctedCoupledLogarithm G i ub r) U) ∧
        (∀ r z, p ≤ r → z ∈ U → Complex.exp (correctedCoupledLogarithm G i ub r z) =
          correctedFullCoupledRate G i ub r z) ∧
        (∀ r z, p ≤ r → z ∈ U →
          ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤ error.value z.re) ∧
        (∀ r z, p ≤ r ∨ r.val + 1 = p.val → z ∈ U →
          ‖correctedCoupledLogarithm G i ub r z - fullRawLog G i r z‖ ≤ error.value z.re) ∧
        (∀ r z, p ≤ r →
          ‖correctedFullCoupledRate G i ub r z - fullCoupledRate G i r z‖ ≤
            K * Real.exp (-ub)) := by
  obtain ⟨far, K, error, cutFloor, hK, hcutFloor, hQ, hcorrection⟩ :=
    exists_coupled_proxy_corrections_on_ready_cuts G Q
  refine ⟨far, K, error, hK, hQ, ?_⟩
  intro i
  obtain ⟨readyStart, hreadyStart⟩ :=
    eventually_atTop.mp (eventually_ready_coupledFarThreshold far i)
  refine ⟨max (max cutFloor readyStart) ((A.test i).workingAnchor - R.backstep),
    hcutFloor.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro ub hub
  have hub' := (le_max_left _ _).trans hub
  exact hcorrection i ub ((le_max_left _ _).trans hub') ((le_max_right _ _).trans hub)
    (fun u hu => hreadyStart u ((le_max_right _ _).trans (hub'.trans hu)))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_coupled_proxy_corrections

#print axioms Hilbert16.Separation.exists_coupled_proxy_corrections_on_ready_cuts
