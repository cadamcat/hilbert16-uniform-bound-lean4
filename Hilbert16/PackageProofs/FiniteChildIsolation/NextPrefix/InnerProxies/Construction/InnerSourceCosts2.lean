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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffFringe
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerSourceCosts1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SecondaryCosine
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SourceGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Source Costs2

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

/-- A logarithmic upper bound pays for the retained cosine with a loss
linear in the leading reference logarithm and a common fixed power. -/
theorem retained_cosine_ge_exp_leading_inputs (input_bufferPower : ℕ)
    (input_buffer_bound : ∀ i, (A.test i).geometry.bufferPower ≤ input_bufferPower)
    {i : ι} {sign : Bool} {j child l : Fin m} {z : ℂ} {K : ℝ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hjl : j ≤ l)
    (herr : (A.test i).geometry.error.value z.re ≤ 1)
    (hlog : Real.log (1 + (A.test i).path.referenceLog l z.re) ≤
      (A.test i).path.referenceLog child z.re + Real.log K) :
    Real.exp (-1 - (input_bufferPower : ℝ) *
        ((A.test i).path.referenceLog child z.re + Real.log K)) ≤
      Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) := by
  have hl := (A.test i).geometry.reference_positive sign j l z.re hz.1
  have hbase : 0 < 1 + (A.test i).path.referenceLog l z.re := by linarith
  have hpower : ((A.test i).geometry.bufferPower : ℝ) *
      Real.log (1 + (A.test i).path.referenceLog l z.re) ≤
      (input_bufferPower : ℝ) * ((A.test i).path.referenceLog child z.re + Real.log K) :=
    mul_le_mul (by exact_mod_cast input_buffer_bound i) hlog
      (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)
  calc
    _ ≤ Real.exp (-(A.test i).geometry.error.value z.re -
        ((A.test i).geometry.bufferPower : ℝ) *
          Real.log (1 + (A.test i).path.referenceLog l z.re)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-(A.test i).geometry.error.value z.re) /
        (1 + (A.test i).path.referenceLog l z.re) ^ (A.test i).geometry.bufferPower := by
      rw [Real.exp_sub, ← Real.log_pow, Real.exp_log (pow_pos hbase _)]
    _ ≤ _ := retained_cosine_lower_bound (A.test i).geometry hjl hz

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One permitted threshold and one fixed constant give the actual
secondary-cosine payment on every original band of a dependent cutoff. -/
theorem exists_secondary_cosine_threshold_inputs (base : CoupledFarThreshold G)
    (input_bufferPower : ℕ)
    (input_buffer_bound : ∀ i, (A.test i).geometry.bufferPower ≤ input_bufferPower) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 1 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j r child l : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).domain →
        far.threshold.Ready (A.test i).path z.re → r ∉ Set.range F.freeNode →
        r < j → j ≤ l → (∀ t, t < child → F.coefficient r t = 0) →
        Real.exp (-1 - (input_bufferPower : ℝ) *
            ((A.test i).path.referenceLog child z.re + Real.log K)) ≤
          Real.cos ((((A.test i).geometry.determination sign j).logarithm l z).im) := by
  obtain ⟨K, hK, hreference⟩ := exists_secondary_reference_log_bound A
  obtain ⟨base', hbase', hcontrol⟩ := exists_coupled_threshold_error_and_height base zero_lt_one
  let far := enlargeCoupledFarThreshold base' 1
  refine ⟨far, K, hK, fun i u h => hbase' i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j r child l z hz hready hr hrj hjl hbefore
  have horder := referenceLog_antitone_of_enlarged_ready base' zero_le_one hready
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1
  have herr := (hcontrol i z.re (raiseComparisonThreshold_ready_base hready) hstart).1
  exact (retained_cosine_ge_exp_leading_inputs (input_bufferPower := input_bufferPower) (input_buffer_bound := input_buffer_bound))  hz hjl herr
    (hreference i r child l z.re hstart hr (hrj.le.trans hjl) hbefore horder)

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every inward cutoff with a common positive cost comparison retains
an exponential of twice its leading reference logarithm. -/
theorem exists_inward_cutoff_cost_threshold_inputs (G : CoupledFamily A E p ell)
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
    (input_epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = input_epsilon j) {c : ℝ} (hc : 0 < c) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (s : PacketSource (E i) sign j G.bounds.threshold),
        c ≤ s.costLower → ∀ (rule : C.Cutoff) (r : Fin m) (hrj : r < j)
        (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < j → F.coefficient r l = 0)
        (cosineNode : Option (Fin m)) (hlater : ∀ l, cosineNode = some l → j ≤ l),
        s.mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ child : Fin m, 0 < F.coefficient r child →
          (∀ l, l < child → F.coefficient r l = 0) → ∀ z,
          z ∈ ((A.test i).geometry.room sign j).domain →
          signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re →
          far.threshold.Ready (A.test i).path z.re → s.value z ≠ 0 →
          Real.exp (2 * (A.test i).path.referenceLog child z.re) ≤ s.cost z := by
  obtain ⟨a, ha, hcoeff⟩ := exists_positive_coefficient_lower F.coefficient
  obtain ⟨base, hbase, _, hlog⟩ := (exists_inward_cutoff_log_threshold_inputs G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_bufferPower := input_bufferPower) (input_polylog_bound := input_polylog_bound) (input_buffer_bound := input_buffer_bound) (input_leading_buffer := input_leading_buffer) (input_epsilon := input_epsilon) (input_epsilon_positive := input_epsilon_positive) (input_epsilon_fixed := input_epsilon_fixed))
  obtain ⟨base', K, hK, hbase', hcosine⟩ := (exists_secondary_cosine_threshold_inputs base (input_bufferPower := input_bufferPower) (input_buffer_bound := input_buffer_bound))
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine a (2 * (A.commonBound + 1))
    (2 + (input_bufferPower : ℝ))
    ((R.taylorOrder + 2 : ℝ) * A.commonBound + 1 +
      (input_bufferPower : ℝ) * Real.log K - Real.log c)
    (input_bufferPower + 5) ha (by linarith [A.commonBound_positive])
  let far := enlargeCoupledFarThreshold base' T
  refine ⟨far, fun i u h => hbase i u (hbase' i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign j s hcomparison rule r hrj hr hbefore cosineNode hlater hmechanism
    child hpositive hchildbefore z hband hside hready hnonzero
  have hjchild := cutoff_leading_at_or_after_band hpositive hbefore
  have hready' := raiseComparisonThreshold_ready_base hready
  have hready0 := hbase' i z.re hready'
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons child
  have hfT := raiseComparisonThreshold_level hready he
  rw [hexpr] at hfT
  change T ≤ (A.test i).path.referenceLog child z.re at hfT
  let f := (A.test i).path.referenceLog child z.re
  let g := (((A.test i).geometry.determination sign j).logarithm r z).re
  let H := -1 - (input_bufferPower : ℝ) * (f + Real.log K)
  have hf1 : 1 ≤ f := hT1.trans hfT
  have hH : H ≤ 0 := by
    have hlogK := Real.log_nonneg hK.le
    have hproduct : 0 ≤ (input_bufferPower : ℝ) * (f + Real.log K) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    dsimp only [H]
    linarith
  have hleading := hlog i sign j r child z hband hside hready0 hr hrj hjchild
    hpositive hchildbefore
  have hden : 0 < 2 * (A.commonBound + 1) * (1 + f) ^ (input_bufferPower + 5) :=
    mul_pos (by linarith [A.commonBound_positive]) (pow_pos (by linarith) _)
  have hnum := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hcoeff r child hpositive) (Real.exp_pos f).le) hden.le
  have hloglower : a * Real.exp f /
      (2 * (A.commonBound + 1) * (1 + f) ^ (input_bufferPower + 5)) -
        (R.taylorOrder + 2 : ℝ) * A.commonBound ≤ g :=
    (sub_le_sub_right hnum _).trans hleading
  have hscalar := hT f hfT
  have hlogcost : 2 * f ≤ Real.log c + g + H := by
    dsimp only [H]
    linarith
  have hcost := s.cost_comparison z hband (far.packet_ready i z.re hready) hnonzero
  rw [hmechanism] at hcost
  have hbaseline : Real.exp (2 * f) ≤ c *
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    cases cosineNode with
    | none =>
      change Real.exp (2 * f) ≤ c * Real.exp g
      calc
        _ ≤ Real.exp (Real.log c + g) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log hc]
    | some l =>
      have hcos := hcosine i sign j r child l z hband hready' hr hrj (hlater l rfl) hchildbefore
      change Real.exp H ≤ Real.cos _ at hcos
      change Real.exp (2 * f) ≤ c * (Real.exp g * Real.cos _)
      calc
        _ ≤ Real.exp (Real.log c + g + H) := Real.exp_le_exp.mpr hlogcost
        _ = c * (Real.exp g * Real.exp H) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hc]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le) hc.le
  have hbasenonneg : 0 ≤
      (SourceMechanism.cutoff rule r hrj hr hbefore cosineNode hlater).baseline sign (A.test i) z := by
    have hproduct := (Real.exp_pos (2 * f)).trans_le hbaseline
    exact ((mul_pos_iff_of_pos_left hc).mp hproduct).le
  exact hbaseline.trans ((mul_le_mul_of_nonneg_right hcomparison hbasenonneg).trans hcost)

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A common positive cost factor retains the half-exponential of every
actual join reference logarithm on one permitted threshold. -/
theorem exists_joinCost_reference_threshold_inputs (G : CoupledFamily A E p ell)
    (input_far : CoupledFarThreshold G)
    (input_polylogPower : ℕ)
    (input_polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ input_polylogPower) {c : ℝ} (hc : 0 < c) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      ∀ i (j : Fin m) u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        Real.exp ((A.test i).path.referenceLog j u / 2) ≤ c * (A.test i).path.joinCost j u := by
  obtain ⟨T, hT1, hT⟩ := exists_exp_half_le_scaled_exp_div_of_polylog
    A.commonBound c input_polylogPower A.commonBound_positive hc
  let far := enlargeCoupledFarThreshold input_far T
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i j u hready hstart
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
  have hfT := raiseComparisonThreshold_level hready he
  rw [hexpr] at hfT
  change T ≤ (A.test i).path.referenceLog j u at hfT
  have hroom := far.room_ready i u hstart hready true j
  have hrate := ((A.test i).geometry.real_rate_bounds true j j u hroom).2
  have hfpos : 0 < (A.test i).path.referenceLog j u := zero_lt_one.trans_le (hT1.trans hfT)
  have hlog := Real.log_nonneg (hT1.trans hfT)
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log ((A.test i).path.referenceLog j u) by linarith)
    (input_polylog_bound i)
  have hrate' : (A.test i).path.rate j u ≤ A.commonBound * (A.test i).path.referenceLog j u *
      (1 + Real.log ((A.test i).path.referenceLog j u)) ^ input_polylogPower := by
    calc
      _ ≤ (A.test i).geometry.constant * (A.test i).path.referenceLog j u *
          (1 + Real.log ((A.test i).path.referenceLog j u)) ^ (A.test i).geometry.polylogPower := hrate
      _ ≤ A.commonBound * (A.test i).path.referenceLog j u *
          (1 + Real.log ((A.test i).path.referenceLog j u)) ^ (A.test i).geometry.polylogPower :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (A.geometry_bound i) hfpos.le) (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hfpos.le)
  exact hT _ _ hfT ((A.test i).geometry.rates_positive true j u hroom) hrate'

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual source decomposition for a current background is part of
every controlled request, with its path direction and zeroth jet retained. -/
noncomputable def backgroundPathSources_inputs (G : CoupledFamily A E p ell)
    (input_zeroth : [] ∈ R.derivatives) (i : ι) (sign : Bool) (j r : Fin m) :
    SourceDecomposition (E i) sign j (.background sign j r) [] .path G.bounds.threshold :=
  G.bounds.sources i sign j (.background sign j r) (Or.inr (Or.inl ⟨r, rfl⟩)) [] input_zeroth .path

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The defect of the actual current background is exactly its supported
finite source sum below the side of the band and in the forward window,
without assuming individual source measurability.
Source: 03-separation.tex:91–147,174–205. -/
theorem band_background_defect_eq_sources_inputs (G : CoupledFamily A E p ell)
    (input_zeroth : [] ∈ R.derivatives) {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    pathDefect (fun w => ((A.test i).geometry.determination sign j).background w r) z =
      ∑ q, (((backgroundPathSources_inputs G (input_zeroth := input_zeroth))  i sign j r).source q).value z := by
  have hlocal : (fun w => ((A.test i).geometry.determination sign j).background w r) =ᶠ[𝓝 z]
      ((E i).background sign j r).jet [] := by
    filter_upwards [(bandRoom_domain_isOpen ((A.test i).geometry.room sign j)).mem_nhds hz.1]
      with w hw
    exact ((E i).background_identity sign j r w hw).symm
  rw [pathDefect_congr hlocal]
  exact ((backgroundPathSources_inputs G (input_zeroth := input_zeroth))  i sign j r).exact_sum z
    ⟨⟨hz, hwin⟩, trivial⟩

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
