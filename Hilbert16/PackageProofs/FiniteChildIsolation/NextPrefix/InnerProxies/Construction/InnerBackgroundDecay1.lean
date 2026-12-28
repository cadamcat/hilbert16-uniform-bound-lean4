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
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerSourceCosts2
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SecondaryCosine
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Background Decay1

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

/-- In a band no later than the retained rate, half the common source
precision absorbs any fixed exponential loss in that rate's logarithm. -/
theorem exists_inward_cutoff_absorption_threshold_at (G : CoupledFamily A E p ell)
    (input_far : CoupledFarThreshold G)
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
    (input_epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = input_epsilon j) (q : Fin m) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        c ≤ s.costLower → j ≤ q → ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < j)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < j → F.coefficient r l = 0)
        (cosineNode : Option (Fin m)) (hlater : ∀ l, cosineNode = some l → j ≤ l),
        s.mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
          far.threshold.Ready (A.test i).path z.re → s.value z ≠ 0 →
          D * (A.test i).path.referenceLog q z.re ≤ (c / 2) * s.cost z ∧
            Real.exp (Real.exp z.re) ≤ s.cost z := by
  obtain ⟨base, hbase, hcost⟩ := (exists_inward_cutoff_cost_threshold_inputs G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_bufferPower := input_bufferPower) (input_polylog_bound := input_polylog_bound) (input_buffer_bound := input_buffer_bound) (input_leading_buffer := input_leading_buffer) (input_epsilon := input_epsilon) (input_epsilon_positive := input_epsilon_positive) (input_epsilon_fixed := input_epsilon_fixed))  hc
  obtain ⟨K, hK, hreference⟩ := exists_secondary_reference_log_bound A
  let level := max 1 (2 * D * K / c)
  have hlevel : 1 ≤ level := le_max_left _ _
  let far := enlargeCoupledFarThreshold base level
  refine ⟨far, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j s hcomparison hjp rule r hrj hr hbefore cosineNode hlater hmechanism
    z hband hside hready hnonzero
  obtain ⟨child, _, hpositive, hchildbefore⟩ := F.leading r hr
  have hcost' := hcost i sign j s hcomparison rule r hrj hr hbefore cosineNode hlater
    hmechanism child hpositive hchildbefore z hband hside
    (raiseComparisonThreshold_ready_base hready) hnonzero
  let f := (A.test i).path.referenceLog child z.re
  let fp := (A.test i).path.referenceLog q z.re
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
  have hf := raiseComparisonThreshold_level hready he
  rw [hexpr] at hf
  change level ≤ f at hf
  have hf1 : 1 ≤ f := hlevel.trans hf
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hband.1
  have horder := referenceLog_antitone_of_enlarged_ready base (zero_le_one.trans hlevel) hready
  have hlog := hreference i r child q z.re hstart hr (hrj.le.trans hjp) hchildbefore horder
  have hfp := (A.test i).geometry.reference_positive sign j q z.re hband.1
  have hupper : fp ≤ K * Real.exp f := by
    have h := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by linarith : 0 < 1 + fp), Real.exp_add,
      Real.exp_log (zero_lt_one.trans hK)] at h
    change 1 + fp ≤ Real.exp f * K at h
    nlinarith
  have hscalar : D * K ≤ c / 2 * Real.exp f := by
    have hraw : 2 * D * K / c ≤ f := (le_max_right _ _).trans hf
    have hmul := (div_le_iff₀ hc).mp hraw
    have hexp : f ≤ Real.exp f := by linarith [Real.add_one_le_exp f]
    have hpay := mul_le_mul_of_nonneg_left hexp hc.le
    nlinarith
  have habsorb : D * fp ≤ c / 2 * s.cost z := by
    calc
      _ ≤ D * (K * Real.exp f) := mul_le_mul_of_nonneg_left hupper hD
      _ = (D * K) * Real.exp f := by ring
      _ ≤ (c / 2 * Real.exp f) * Real.exp f :=
        mul_le_mul_of_nonneg_right hscalar (Real.exp_pos f).le
      _ = c / 2 * Real.exp (2 * f) := by
        rw [mul_assoc, ← Real.exp_add, show f + f = 2 * f by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost' (by positivity)
  have hclock := exp_le_referenceLog_of_enlarged_ready base (zero_le_one.trans hlevel) hready
    (path_start_lt_of_band_mem (A.test i).geometry hband) child
  exact ⟨habsorb, (Real.exp_le_exp.mpr (by change Real.exp z.re ≤ 2 * f; linarith)).trans hcost'⟩

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Any actual join source in an earlier original band absorbs a fixed
exponential rate loss, with a common double-exponential cost remaining. -/
theorem exists_join_source_absorption_threshold_at (G : CoupledFamily A E p ell)
    (input_far : CoupledFarThreshold G)
    (input_polylogPower : ℕ)
    (input_polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ input_polylogPower) (q : Fin m) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        c ≤ s.costLower → j ≤ q → ∀ t (ht : t < j), s.mechanism = .join t ht → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          far.threshold.Ready (A.test i).path z.re → s.value z ≠ 0 →
          D * (A.test i).path.referenceLog q z.re ≤ (c / 2) * s.cost z ∧
            Real.exp ((1 / 2 : ℝ) * Real.exp z.re) ≤ s.cost z := by
  obtain ⟨base, hbase, hcost⟩ := (exists_joinCost_reference_threshold_inputs G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_polylog_bound := input_polylog_bound))  hc
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine (c / 2) 1 (2 * D) 0 0
    (by positivity) zero_lt_one
  let far := enlargeCoupledFarThreshold base (2 * T)
  have hlevel : 0 ≤ 2 * T := by linarith
  refine ⟨far, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j s hcomparison hjp t ht hmechanism z hband hready hnonzero
  let f := (A.test i).path.referenceLog t z.re
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons t
  have hf := raiseComparisonThreshold_level hready he
  rw [hexpr] at hf
  change 2 * T ≤ f at hf
  have hscalar : D * f ≤ c / 2 * Real.exp (f / 2) := by
    have h := hT (f / 2) (by linarith)
    norm_num at h
    nlinarith
  have hcomp := s.cost_comparison z hband (far.packet_ready i z.re hready) hnonzero
  rw [hmechanism] at hcomp
  change s.costLower * (A.test i).path.joinCost t z.re ≤ s.cost z at hcomp
  have hstart := (A.test i).geometry.commonStart_lt_of_mem_room hband
  have hnonneg : 0 ≤ (A.test i).path.joinCost t z.re :=
    div_nonneg (Real.exp_pos _).le
      ((A.test i).geometry.rates_positive sign t z.re (far.room_ready i z.re hstart hready sign t)).le
  have hU : Real.exp (f / 2) ≤ s.cost z :=
    (hcost i t z.re (raiseComparisonThreshold_ready_base hready) hstart).trans
      ((mul_le_mul_of_nonneg_right hcomparison hnonneg).trans hcomp)
  have horder := referenceLog_antitone_of_enlarged_ready base hlevel hready
  have hfp := horder (ht.le.trans hjp)
  have hclock := exp_le_referenceLog_of_enlarged_ready base hlevel hready ((A.test i).geometry.path_start.trans_lt hstart) t
  constructor
  · exact (mul_le_mul_of_nonneg_left hfp hD).trans
      (hscalar.trans (mul_le_mul_of_nonneg_left hU (by positivity)))
  · exact (Real.exp_le_exp.mpr (by linarith)).trans hU

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One common permitted threshold absorbs the rate loss for either actual
source mechanism, retaining its original-band inward restriction. -/
theorem exists_inward_source_absorption_threshold_at (G : CoupledFamily A E p ell)
    (input_far : CoupledFarThreshold G)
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
    (input_epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = input_epsilon j) (q : Fin m) {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        c ≤ s.costLower → j ≤ q → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
          far.threshold.Ready (A.test i).path z.re → s.value z ≠ 0 →
          D * (A.test i).path.referenceLog q z.re ≤ (c / 2) * s.cost z ∧
            Real.exp ((1 / 2 : ℝ) * Real.exp z.re) ≤ s.cost z := by
  obtain ⟨cutoff, hbase, hcutoff⟩ := (exists_inward_cutoff_absorption_threshold_at G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_bufferPower := input_bufferPower) (input_polylog_bound := input_polylog_bound) (input_buffer_bound := input_buffer_bound) (input_leading_buffer := input_leading_buffer) (input_epsilon := input_epsilon) (input_epsilon_positive := input_epsilon_positive) (input_epsilon_fixed := input_epsilon_fixed))  q hc hD
  obtain ⟨join, _, hjoin⟩ := (exists_join_source_absorption_threshold_at G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_polylog_bound := input_polylog_bound))  q hc hD
  let threshold : RateThreshold m := ⟨cutoff.threshold.comparisons ++ join.threshold.comparisons⟩
  have hleft {i : ι} {u : ℝ} (h : threshold.Ready (A.test i).path u) :
      cutoff.threshold.Ready (A.test i).path u :=
    fun e he => h e (List.mem_append_left _ he)
  have hright {i : ι} {u : ℝ} (h : threshold.Ready (A.test i).path u) :
      join.threshold.Ready (A.test i).path u :=
    fun e he => h e (List.mem_append_right _ he)
  let far : CoupledFarThreshold G := {
    threshold := threshold
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact cutoff.expressions e he
      · exact join.expressions e he
    packet_ready := fun i u h => cutoff.packet_ready i u (hleft h) }
  refine ⟨far, fun i u h => hbase i u (hleft h), ?_⟩
  intro i sign j s hcomparison hjp z hband hside hready hnonzero
  cases hmechanism : s.mechanism with
  | cutoff rule r hrj hr hbefore cosineNode hlater =>
    obtain ⟨habsorb, hcost⟩ := hcutoff i sign j s hcomparison hjp rule r hrj hr hbefore
      cosineNode hlater hmechanism z hband hside (hleft hready) hnonzero
    exact ⟨habsorb, (Real.exp_le_exp.mpr (by linarith [Real.exp_pos z.re])).trans hcost⟩
  | join t ht =>
    exact hjoin i sign j s hcomparison hjp t ht hmechanism z hband (hright hready) hnonzero

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual estimate of an individual source decays uniformly after
multiplication by a fixed exponential rate loss. -/
theorem exists_inward_source_decay_threshold_at (G : CoupledFamily A E p ell)
    (input_far : CoupledFarThreshold G)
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
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        G.bounds.sourcePrecision ≤ s.costLower → G.bounds.sourcePrecision ≤ s.precision →
        s.prefactor ≤ G.bounds.constant → j ≤ q → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
          far.threshold.Ready (A.test i).path z.re →
          Real.exp (D * (A.test i).path.referenceLog q z.re) * ‖s.value z‖ ≤ K * Real.exp (-z.re) := by
  let c := G.bounds.sourcePrecision
  have hc : 0 < c := G.bounds.sourcePrecision_positive
  obtain ⟨far, hbase, habsorb⟩ := (exists_inward_source_absorption_threshold_at G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_bufferPower := input_bufferPower) (input_polylog_bound := input_polylog_bound) (input_buffer_bound := input_buffer_bound) (input_leading_buffer := input_leading_buffer) (input_epsilon := input_epsilon) (input_epsilon_positive := input_epsilon_positive) (input_epsilon_fixed := input_epsilon_fixed))  q hc hD
  let amplitude := ((c / 2) * (1 / 2 : ℝ))⁻¹
  have ha : 0 < amplitude := inv_pos.mpr (mul_pos (by positivity) (by norm_num))
  let K := G.bounds.constant * amplitude
  refine ⟨far, K, mul_pos G.bounds.constant_positive ha, hbase, ?_⟩
  intro i sign j s hcomparison hprecision hprefactor hjp z hband hside hready
  by_cases hzero : s.value z = 0
  · rw [hzero, norm_zero, mul_zero]
    exact mul_nonneg (mul_pos G.bounds.constant_positive ha).le (Real.exp_pos _).le
  have hU := s.cost_positive z hband (far.packet_ready i z.re hready) hzero
  obtain ⟨hloss, hcost⟩ := habsorb i sign j s hcomparison hjp z hband hside hready hzero
  have hspare : Real.exp (-(c / 2) * s.cost z) ≤ amplitude * Real.exp (-z.re) :=
    spare_cost_le_exp_neg_of_double_exponential (by positivity) (by norm_num) hcost
  have hprecisionU := mul_le_mul_of_nonneg_right hprecision hU.le
  calc
    _ ≤ Real.exp (D * (A.test i).path.referenceLog q z.re) *
        (s.prefactor * Real.exp (-s.precision * s.cost z)) :=
      mul_le_mul_of_nonneg_left (s.estimate z hband (far.packet_ready i z.re hready)) (Real.exp_pos _).le
    _ = s.prefactor * Real.exp (D * (A.test i).path.referenceLog q z.re + -s.precision * s.cost z) := by
      rw [Real.exp_add]
      ring
    _ ≤ s.prefactor * Real.exp (-(c / 2) * s.cost z) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by change c * s.cost z ≤ _ at hprecisionU; linarith))
        s.prefactor_positive.le
    _ ≤ G.bounds.constant * (amplitude * Real.exp (-z.re)) :=
      mul_le_mul hprefactor hspare (Real.exp_pos _).le G.bounds.constant_positive.le
    _ = K * Real.exp (-z.re) := by dsimp only [K]; ring

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
