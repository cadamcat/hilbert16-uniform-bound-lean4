import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffFringe
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.DefectPropagation
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerBackgroundDecay1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerSourceCosts2
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SecondaryCosine
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Background Decay2

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Each actual current background has a uniform decaying defect after the
same rate loss, using the supplied finite source count and precision. -/
theorem exists_band_background_decay_threshold_at (G : CoupledFamily A E p ell)
    (input_far : CoupledFarThreshold G)
    (input_zeroth : [] ∈ R.derivatives)
    (input_polylogPower : ℕ)
    (input_bufferPower : ℕ)
    (input_polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ input_polylogPower)
    (input_buffer_bound : ∀ i, (A.test i).geometry.bufferPower ≤ input_bufferPower)
    (input_leading_buffer : ∀ i (r child : Fin m), r ∉ Set.range F.freeNode → r < child →
    0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
    2 * (1 + ∑ l, |F.coefficient r l|) ≤
      (A.test i).geometry.sideWeight * F.coefficient r child)
    (input_epsilon : Fin m → ℝ)
    (input_epsilon_positive : ∀ j, 0 < input_epsilon j)
    (input_epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = input_epsilon j) (q : Fin m) {D : ℝ} (hD : 0 ≤ D) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re → j ≤ q →
        (A.test i).workingAnchor - R.backstep ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        Real.exp (D * (A.test i).path.referenceLog q z.re) *
          ‖pathDefect (fun w => ((A.test i).geometry.determination sign j).background w r) z‖ ≤
          K * Real.exp (-z.re) := by
  obtain ⟨far, K, hK, hbase, hsource⟩ := (exists_inward_source_decay_threshold_at G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_bufferPower := input_bufferPower) (input_polylog_bound := input_polylog_bound) (input_buffer_bound := input_buffer_bound) (input_leading_buffer := input_leading_buffer) (input_epsilon := input_epsilon) (input_epsilon_positive := input_epsilon_positive) (input_epsilon_fixed := input_epsilon_fixed))  q hD
  refine ⟨far, (G.bounds.sourceCount + 1 : ℝ) * K, mul_pos (by positivity) hK, hbase, ?_⟩
  intro i sign j r z hband hside hjp hanchor hready
  let S := (backgroundPathSources_inputs G (input_zeroth := input_zeroth))  i sign j r
  have hcount : S.count ≤ G.bounds.sourceCount :=
    G.bounds.source_count i sign j (.background sign j r) _ [] input_zeroth .path
  have hterm (a : Fin S.count) :
      Real.exp (D * (A.test i).path.referenceLog q z.re) * ‖(S.source a).value z‖ ≤
        K * Real.exp (-z.re) :=
    hsource i sign j (S.source a)
      (G.bounds.source_cost_lower i sign j (.background sign j r) _ [] input_zeroth .path a)
      (G.bounds.source_precision i sign j (.background sign j r) _ [] input_zeroth .path a)
      (G.bounds.source_prefactor i sign j (.background sign j r) _ [] input_zeroth .path a)
      hjp z hband hside hready
  rw [(band_background_defect_eq_sources_inputs G (input_zeroth := input_zeroth)) ⟨hband, hside⟩
    ⟨hanchor, far.packet_ready i z.re hready⟩]
  change Real.exp _ * ‖∑ a, (S.source a).value z‖ ≤ _
  calc
    _ ≤ Real.exp (D * (A.test i).path.referenceLog q z.re) * ∑ a, ‖(S.source a).value z‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_pos _).le
    _ = ∑ a, Real.exp (D * (A.test i).path.referenceLog q z.re) * ‖(S.source a).value z‖ :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ _a : Fin S.count, K * Real.exp (-z.re) := Finset.sum_le_sum fun a _ => hterm a
    _ = (S.count : ℝ) * (K * Real.exp (-z.re)) := by simp
    _ ≤ (G.bounds.sourceCount + 1 : ℝ) * (K * Real.exp (-z.re)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ_of_le hcount)
        (mul_nonneg hK.le (Real.exp_pos _).le)
    _ = _ := by ring

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One common exponential envelope controls actual retained logarithms,
actual retained scales, and the immediately preceding logarithm. -/
theorem exists_inward_band_defect_decay_threshold_at (G : CoupledFamily A E p ell)
    (input_far : CoupledFarThreshold G)
    (input_zeroth : [] ∈ R.derivatives)
    (input_polylogPower : ℕ)
    (input_bufferPower : ℕ)
    (input_polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ input_polylogPower)
    (input_buffer_bound : ∀ i, (A.test i).geometry.bufferPower ≤ input_bufferPower)
    (input_leading_buffer : ∀ i (r child : Fin m), r ∉ Set.range F.freeNode → r < child →
    0 < F.coefficient r child → (∀ l, l < child → F.coefficient r l = 0) →
    2 * (1 + ∑ l, |F.coefficient r l|) ≤
      (A.test i).geometry.sideWeight * F.coefficient r child)
    (input_epsilon : Fin m → ℝ)
    (input_epsilon_positive : ∀ j, 0 < input_epsilon j)
    (input_epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = input_epsilon j) (q : Fin m) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j base r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re → j ≤ q →
        q.val ≤ base.val + 1 → base ≤ r → (A.test i).workingAnchor - R.backstep ≤ z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect (((A.test i).geometry.determination sign j).logarithm r) z‖ ≤
            K * Real.exp (-z.re) ∧
          (q ≤ r → ‖pathDefect (((A.test i).geometry.determination sign j).scale r) z‖ ≤
            K * Real.exp (-z.re)) := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_defect_multiplier F
  obtain ⟨background, K, hK, hbase, hbackground⟩ := (exists_band_background_decay_threshold_at G (input_far := input_far) (input_zeroth := input_zeroth) (input_polylogPower := input_polylogPower) (input_bufferPower := input_bufferPower) (input_polylog_bound := input_polylog_bound) (input_buffer_bound := input_buffer_bound) (input_leading_buffer := input_leading_buffer) (input_epsilon := input_epsilon) (input_epsilon_positive := input_epsilon_positive) (input_epsilon_fixed := input_epsilon_fixed))  q hD.le
  obtain ⟨control, hcontrol, herror⟩ := exists_coupled_threshold_error_and_height background zero_lt_one
  let far := enlargeCoupledFarThreshold control 1
  refine ⟨far, (m + 1 : ℝ) * K, mul_pos (by positivity) hK,
    fun i u h => hbase i u (hcontrol i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign j base r z hband hside hjp hpbase hbr hanchor hready
  have hready0 := raiseComparisonThreshold_ready_base hready
  have hreadyBackground := hcontrol i z.re hready0
  have horder := referenceLog_antitone_of_enlarged_ready control zero_le_one hready
  have herr := (herror i z.re hready0
    ( (A.test i).geometry.commonStart_lt_of_mem_room hband)).1
  have hpoint (l : Fin m) := hbackground i sign j l z hband hside hjp hanchor hreadyBackground
  have hsum : Real.exp (D * (A.test i).path.referenceLog q z.re) *
      backgroundDefectMass (A.test i).geometry sign j base z ≤
        ((m + 1 : ℝ) * K) * Real.exp (-z.re) := by
    classical
    unfold backgroundDefectMass
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _l ∈ Finset.univ.filter (base ≤ ·), K * Real.exp (-z.re) :=
        Finset.sum_le_sum fun l _ => hpoint l
      _ ≤ ∑ _l : Fin m, K * Real.exp (-z.re) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => mul_nonneg hK.le (Real.exp_pos _).le)
      _ = (m : ℝ) * (K * Real.exp (-z.re)) := by simp
      _ ≤ (m + 1 : ℝ) * (K * Real.exp (-z.re)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hK.le (Real.exp_pos _).le)
      _ = _ := by ring
  obtain ⟨hlog, hscale⟩ := hmultiplier (A.test i).path (A.test i).geometry sign j q base r z
    hband hjp hpbase hbr horder herr
  exact ⟨hlog.trans hsum, fun hpr => (hscale hpr).trans hsum⟩

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
