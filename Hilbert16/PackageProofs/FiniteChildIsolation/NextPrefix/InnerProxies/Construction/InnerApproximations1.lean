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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.BackgroundSensitivity
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.BandComparisons
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffFringe
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SecondaryCosine
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Approximations1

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
  {p : Fin m} {ell : Space m}

/-- Join costs dominate the exponential of half the reference logarithm, for
base controls. -/
theorem exists_inner_joinCost_reference (G : CoupledFamily A E p ell)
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
  have hpow := pow_le_pow_right₀
    (show 1 ≤ 1 + Real.log ((A.test i).path.referenceLog j u) by linarith) (input_polylog_bound i)
  have hrate' : (A.test i).path.rate j u ≤ A.commonBound * (A.test i).path.referenceLog j u *
      (1 + Real.log ((A.test i).path.referenceLog j u)) ^ input_polylogPower := by
    calc
      _ ≤ (A.test i).geometry.constant * (A.test i).path.referenceLog j u *
          (1 + Real.log ((A.test i).path.referenceLog j u)) ^
            (A.test i).geometry.polylogPower := hrate
      _ ≤ A.commonBound * (A.test i).path.referenceLog j u *
          (1 + Real.log ((A.test i).path.referenceLog j u)) ^
            (A.test i).geometry.polylogPower :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (A.geometry_bound i) hfpos.le) (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hfpos.le)
  exact hT _ _ hfT ((A.test i).geometry.rates_positive true j u hroom) hrate'

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Across a selected join `j`, the logarithms and scales of every index `r ≥ j`
of the two adjacent determinations differ by `O(exp (−Re z))`: the background
join error `exp (−c V_j)` beats the triangular multiplier and, for the scale
of index `j`, the size `exp (referenceLog j)` of that scale. -/
theorem exists_inner_join_difference (G : CoupledFamily A E p ell)
    (input_far : CoupledFarThreshold G)
    (input_polylogPower : ℕ)
    (input_polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ input_polylogPower) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).collar → j ≤ r →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).logarithm r z‖ ≤
            K * Real.exp (-z.re) ∧
        ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale r z‖ ≤
            K * Real.exp (-z.re) := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_difference_multiplier F
  have hβ : 0 < G.bounds.joinPrecision / 4 := div_pos G.bounds.joinPrecision_positive (by norm_num)
  obtain ⟨base, hbase, herror⟩ := exists_coupled_threshold_error_and_height input_far zero_lt_one
  obtain ⟨join, hjoinBase, hjoin⟩ := (exists_inner_joinCost_reference G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_polylog_bound := input_polylog_bound))  hβ
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine 1 1 (2 * (D + 1))
    (2 + G.bounds.constant) 0 zero_lt_one zero_lt_one
  let combined := combineCoupledFarThreshold base join
  let level := max (2 * T) 1
  have hlevel : 0 ≤ level := zero_le_one.trans (le_max_right _ _)
  let far := enlargeCoupledFarThreshold combined level
  have hCb := G.bounds.constant_positive
  refine ⟨far, 2 * G.bounds.constant, by positivity, fun i u h =>
    hbase i u (combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base h)).1, ?_⟩
  intro i sign j hj r z hz hjr hready
  have hcombined := raiseComparisonThreshold_ready_base hready
  obtain ⟨hbaseReady, hjoinReady⟩ := combineCoupledFarThreshold_ready hcombined
  have hpacket := far.packet_ready i z.re hready
  have hstart := (A.test i).geometry.commonStart_lt_of_mem_room hz.1
  let P := (A.test i).path
  let next : Fin m := ⟨j.val + 1, hj⟩
  let f := P.referenceLog j z.re
  let J := P.joinCost j z.re
  let V := (G.bounds.joinPrecision / 4) * J
  let B := G.bounds.constant * Real.exp (-G.bounds.joinPrecision * J)
  have hB : 0 ≤ B := mul_nonneg hCb.le (Real.exp_pos _).le
  -- the second adjacent room
  have hnextpos : 0 < next.val := by dsimp only [next]; omega
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp only [next]
    omega
  have hz' : z ∈ ((A.test i).geometry.room sign next).domain := by
    apply (A.test i).geometry.entering_overlap sign next hnextpos
    simpa only [hprev] using hz
  have hbackground (l : Fin m) (_hrl : r ≤ l) :
      ‖((A.test i).geometry.determination sign j).background z l -
        ((A.test i).geometry.determination sign next).background z l‖ ≤ B := by
    have h := G.bounds.background_join i sign j hj l z hz hpacket
    rw [(E i).background_identity sign j l z hz.1,
      (E i).background_identity sign next l z hz'] at h
    exact h
  have horder := referenceLog_antitone_of_enlarged_ready combined hlevel hready
  have herr := (herror i z.re hbaseReady hstart).1
  obtain ⟨hlog, hscale⟩ := hmultiplier P (A.test i).geometry sign sign j next next r r z B
    hz.1 hz' (by change j.val ≤ j.val + 1; omega) le_rfl
    (by change j.val + 1 ≤ r.val + 1; have := hjr; change j.val ≤ r.val at this; omega)
    le_rfl horder herr hB hbackground
  -- the size of the reference logarithm and of the join cost
  have hfnext : P.referenceLog next z.re ≤ f := horder (show j ≤ next by
    change j.val ≤ j.val + 1; omega)
  have hclock : Real.exp z.re ≤ f := exp_le_referenceLog_of_enlarged_ready combined hlevel hready ((A.test i).geometry.path_start.trans_lt hstart) j
  have hf0 : 0 ≤ f := (Real.exp_pos z.re).le.trans hclock
  have hfT : 2 * T ≤ f := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  have hupper : Real.exp (f / 2) ≤ V := hjoin i j z.re hjoinReady hstart
  have hpoly : (D + 1) * f + (2 + G.bounds.constant) ≤ Real.exp (f / 2) := by
    have h := hT (f / 2) (by linarith)
    norm_num at h
    linarith
  have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
    ((A.test i).geometry.rates_positive true j z.re (far.room_ready i z.re hstart hready true j)).le
  have hV : 0 ≤ V := mul_nonneg hβ.le hJ
  have hspare : Real.exp (-V) ≤ 2 * Real.exp (-z.re) := by
    have hcost : Real.exp ((1 / 2 : ℝ) * Real.exp z.re) ≤ V :=
      (Real.exp_le_exp.mpr (by change (1 / 2 : ℝ) * Real.exp z.re ≤ f / 2; linarith)).trans hupper
    have h := spare_cost_le_exp_neg_of_double_exponential zero_lt_one
      (show (0 : ℝ) < 1 / 2 by norm_num) hcost
    norm_num at h
    exact h
  have hβJ : G.bounds.joinPrecision * J = 4 * V := by dsimp only [V]; ring
  -- the common exponential bound
  have hmain : Real.exp (D * P.referenceLog next z.re) * B ≤ G.bounds.constant * Real.exp (-V) := by
    have hexp : D * P.referenceLog next z.re + -G.bounds.joinPrecision * J ≤ -V := by
      have := mul_le_mul_of_nonneg_left hfnext hD.le
      nlinarith
    calc
      _ = G.bounds.constant * Real.exp (D * P.referenceLog next z.re + -G.bounds.joinPrecision * J) := by
        dsimp only [B]; rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hCb.le
  have hK : G.bounds.constant * Real.exp (-V) ≤ 2 * G.bounds.constant * Real.exp (-z.re) := by
    calc
      _ ≤ G.bounds.constant * (2 * Real.exp (-z.re)) := mul_le_mul_of_nonneg_left hspare hCb.le
      _ = _ := by ring
  refine ⟨hlog.trans (hmain.trans hK), ?_⟩
  by_cases hnr : next ≤ r
  · exact (hscale hnr).trans (hmain.trans hK)
  · -- the scale of index `r = j` across the join `j`
    have hrj : r = j := by
      apply Fin.ext
      have h1 := hjr; have h2 := hnr
      change j.val ≤ r.val at h1
      change ¬ (j.val + 1 ≤ r.val) at h2
      omega
    subst hrj
    set a := ((A.test i).geometry.determination sign r).logarithm r z
    set c := ((A.test i).geometry.determination sign next).logarithm r z
    have hδ : ‖a - c‖ ≤ G.bounds.constant * Real.exp (-V) := hlog.trans hmain
    have hδ1 : ‖a - c‖ ≤ 1 := by
      refine hδ.trans ?_
      have hDf : 0 ≤ (D + 1) * f := mul_nonneg (by linarith) hf0
      have hVC : G.bounds.constant ≤ V := by linarith
      calc
        G.bounds.constant * Real.exp (-V) ≤ G.bounds.constant * Real.exp (-G.bounds.constant) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCb.le
        _ ≤ 1 := by
          have := Real.add_one_le_exp G.bounds.constant
          rw [Real.exp_neg]
          rw [mul_inv_le_iff₀ (Real.exp_pos _)]
          linarith
    have hare : a.re ≤ f + 1 := by
      have h := (abs_le.mp ((A.test i).geometry.angular_real sign r r z le_rfl hz.1)).2
      change a.re - f ≤ _ at h
      linarith
    have hcre : c.re ≤ f + 2 := by
      have h1 : (c - a).re ≤ ‖c - a‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, norm_sub_rev] at h1
      linarith
    have hexp := norm_exp_sub_exp_le_of_re_le (hare.trans (by linarith)) hcre
    change ‖Complex.exp a - Complex.exp c‖ ≤ _
    calc
      ‖Complex.exp a - Complex.exp c‖ ≤ Real.exp (f + 2) * ‖a - c‖ := hexp
      _ ≤ Real.exp (f + 2) * (Real.exp (D * P.referenceLog next z.re) * B) :=
        mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
      _ ≤ G.bounds.constant * Real.exp (-V) := by
        have hexp2 : f + 2 + (D * P.referenceLog next z.re + -G.bounds.joinPrecision * J) ≤ -V := by
          have := mul_le_mul_of_nonneg_left hfnext hD.le
          nlinarith
        calc
          _ = G.bounds.constant * (Real.exp (f + 2) *
              (Real.exp (D * P.referenceLog next z.re) * Real.exp (-G.bounds.joinPrecision * J))) := by
            dsimp only [B]; ring
          _ = G.bounds.constant *
              Real.exp (f + 2 + (D * P.referenceLog next z.re + -G.bounds.joinPrecision * J)) := by
            rw [Real.exp_add (f + 2), Real.exp_add (D * P.referenceLog next z.re)]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp2) hCb.le
      _ ≤ _ := hK

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
