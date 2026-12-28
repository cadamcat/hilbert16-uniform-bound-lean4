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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.BandComparisons
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CutoffFringe
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerSourceCosts2
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SecondaryCosine
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Collar Defects1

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

/-- Adjacent actual logarithms and scales retain their common exponential
join error, up to one fixed exponential multiplier in the retained logarithm. -/
theorem exists_adjacent_band_join_estimate_at (G : CoupledFamily A E p ell)
    (input_far : CoupledFarThreshold G) (q : Fin m) :
    ∃ (far : CoupledFarThreshold G) (D : ℝ), 0 < D ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j < q) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).collar → q.val ≤ r.val + 1 →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
            G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog q z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) ∧
        (q ≤ r → ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).scale r z‖ ≤
            G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog q z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_difference_multiplier F
  obtain ⟨base, hbase, herror⟩ := exists_coupled_threshold_error_and_height input_far zero_lt_one
  let far := enlargeCoupledFarThreshold base 1
  refine ⟨far, D, hD, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j hj r z hz hpr hready
  have hjnext : j.val + 1 < m := by have := q.isLt; change j.val < q.val at hj; omega
  let next : Fin m := ⟨j.val + 1, hjnext⟩
  have hnext : 0 < next.val := by dsimp only [next]; omega
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp only [next]
    omega
  have hz' : z ∈ ((A.test i).geometry.room sign next).domain := by
    apply (A.test i).geometry.entering_overlap sign next hnext
    simpa only [hprev] using hz
  have hnextp : next ≤ q := by
    change j.val + 1 ≤ q.val
    exact Nat.succ_le_of_lt hj
  have hbackground (l : Fin m) (_hrl : r ≤ l) :
      ‖((A.test i).geometry.determination sign j).background z l -
        ((A.test i).geometry.determination sign next).background z l‖ ≤
      G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) := by
    have h := G.bounds.background_join i sign j hjnext l z hz (far.packet_ready i z.re hready)
    rw [(E i).background_identity sign j l z hz.1,
      (E i).background_identity sign next l z hz'] at h
    exact h
  obtain ⟨hlog, hscale⟩ := hmultiplier (A.test i).path (A.test i).geometry sign sign j next q r r z
    (G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost j z.re))
    hz.1 hz' hj.le hnextp hpr le_rfl
    (referenceLog_antitone_of_enlarged_ready base zero_le_one hready)
    (herror i z.re (raiseComparisonThreshold_ready_base hready)
      ((A.test i).geometry.commonStart_lt_of_mem_room hz.1)).1
    (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le) hbackground
  have heq : Real.exp (D * (A.test i).path.referenceLog q z.re) *
      (G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) =
      G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog q z.re -
        G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) := by
    rw [sub_eq_add_neg, Real.exp_add, neg_mul]
    ring
  exact ⟨hlog.trans_eq heq, fun h => (hscale h).trans_eq heq⟩

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The supplied actual directional losses bound the whole cutoff defect. -/
theorem join_cutoff_defect_le_inputs (input_far : CoupledFarThreshold G)
    (input_cutoffLoss : VanishingModulus)
    (input_join_cutoff_loss : ∀ i sign j (hj : j < p) z,
    z ∈ ((A.test i).geometry.room sign j).collar → input_far.threshold.Ready (A.test i).path z.re →
    ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ ((G.packet i sign).joinRule j hj).value
        z direction) ≤ input_cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) {i : ι} {sign : Bool} {j : Fin m}
    (hj : j < p) {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).collar)
    (hready : input_far.threshold.Ready (A.test i).path z.re) :
    ‖pathDefect ((G.packet i sign).joinRule j hj).value z‖ ≤
      2 * Real.exp (input_cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) := by
  have hI := norm_le_exp_of_logPlusNorm_le
    (input_join_cutoff_loss i sign j hj z hz hready Complex.I (by simp))
  have h1 := norm_le_exp_of_logPlusNorm_le
    (input_join_cutoff_loss i sign j hj z hz hready 1 (by simp))
  calc
    _ ≤ ‖fderiv ℝ ((G.packet i sign).joinRule j hj).value z Complex.I‖ +
        ‖Complex.I * fderiv ℝ ((G.packet i sign).joinRule j hj).value z 1‖ := norm_sub_le _ _
    _ = ‖fderiv ℝ ((G.packet i sign).joinRule j hj).value z Complex.I‖ +
        ‖fderiv ℝ ((G.packet i sign).joinRule j hj).value z 1‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ _ := by linarith

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Part of the actual join precision uniformly absorbs a fixed rate loss
and the selected cutoff's common vanishing derivative loss. -/
theorem exists_join_damping_threshold_at (G : CoupledFamily A E p ell)
    (input_far : CoupledFarThreshold G)
    (input_polylogPower : ℕ)
    (input_polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ input_polylogPower)
    (input_cutoffLoss : VanishingModulus) (q : Fin m) (base : CoupledFarThreshold G) {D : ℝ} (hD : 0 ≤ D) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i (j : Fin m) u, j ≤ q → far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        Real.exp (D * (A.test i).path.referenceLog q u - G.bounds.joinPrecision * (A.test i).path.joinCost j u +
          input_cutoffLoss.value u * (A.test i).path.joinCost j u) ≤ 2 * Real.exp (-u) := by
  have hbeta : 0 < G.bounds.joinPrecision / 4 := div_pos G.bounds.joinPrecision_positive (by norm_num)
  obtain ⟨join, _, hjoin⟩ := (exists_joinCost_reference_threshold_inputs G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_polylog_bound := input_polylog_bound))  hbeta
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine 1 1 (2 * D) 0 0 zero_lt_one zero_lt_one
  obtain ⟨U, hU⟩ := eventually_atTop.mp (input_cutoffLoss.tends_zero.eventually (gt_mem_nhds hbeta))
  let combined := combineCoupledFarThreshold base join
  let level := max (2 * T) (Real.exp U)
  have hlevel : 0 ≤ level := (Real.exp_pos U).le.trans (le_max_right _ _)
  let far := enlargeCoupledFarThreshold combined level
  refine ⟨far, fun _ _ h => (combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base h)).1, ?_⟩
  intro i j u hjp hready hstart
  have hcombined := raiseComparisonThreshold_ready_base hready
  have hjoinReady := (combineCoupledFarThreshold_ready hcombined).2
  let P := (A.test i).path
  let f := P.referenceLog j u
  let J := P.joinCost j u
  let V := (G.bounds.joinPrecision / 4) * J
  have hscalar : D * f ≤ Real.exp (f / 2) := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
    have hf := raiseComparisonThreshold_level hready he
    rw [hexpr] at hf
    change level ≤ f at hf
    have h := hT (f / 2) (by have := (le_max_left _ _).trans hf; linarith)
    norm_num at h
    nlinarith
  have hclock := exp_le_referenceLog_of_enlarged_ready combined hlevel hready ((A.test i).geometry.path_start.trans_lt hstart) j
  have hupper := hjoin i j u hjoinReady hstart
  have horder := referenceLog_antitone_of_enlarged_ready combined hlevel hready
  have hfixed : D * P.referenceLog q u ≤ V :=
    (mul_le_mul_of_nonneg_left (horder hjp) hD).trans (hscalar.trans hupper)
  have hu : U ≤ u := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons P.smallestNode
    have heval := raiseComparisonThreshold_level hready he
    rw [hexpr] at heval
    change level ≤ P.referenceLog P.smallestNode u at heval
    rw [P.smallest_log u ((A.test i).geometry.path_start.trans_lt hstart)] at heval
    exact Real.exp_le_exp.mp ((le_max_right _ _).trans heval)
  have hloss := (hU u hu).le
  have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
    ((A.test i).geometry.rates_positive true j u (far.room_ready i u hstart hready true j)).le
  have hV : 0 ≤ V := mul_nonneg hbeta.le hJ
  have hspare : Real.exp (-V) ≤ 2 * Real.exp (-u) := by
    have hcost : Real.exp ((1 / 2 : ℝ) * Real.exp u) ≤ V :=
      (Real.exp_le_exp.mpr (by change (1 / 2 : ℝ) * Real.exp u ≤ f / 2; linarith)).trans hupper
    have h := spare_cost_le_exp_neg_of_double_exponential zero_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hcost
    norm_num at h
    exact h
  apply (Real.exp_le_exp.mpr ?_).trans hspare
  have hpay := mul_le_mul_of_nonneg_right hloss hJ
  change D * P.referenceLog q u - G.bounds.joinPrecision * J + input_cutoffLoss.value u * J ≤ -V
  dsimp only [V] at *
  nlinarith

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One permitted threshold makes every actual adjacent retained or
preceding logarithm gap at most one, with a common exponential envelope. -/
theorem exists_adjacent_logarithm_decay_at (G : CoupledFamily A E p ell)
    (input_far : CoupledFarThreshold G)
    (input_polylogPower : ℕ)
    (input_polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ input_polylogPower)
    (input_cutoffLoss : VanishingModulus) (q : Fin m) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j < q) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).collar → q.val ≤ r.val + 1 →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
            K * Real.exp (-z.re) ∧
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤ 1 := by
  obtain ⟨comparison, D, hD, hQ, hcomparison⟩ := (exists_adjacent_band_join_estimate_at G (input_far := input_far))  q
  obtain ⟨damping, hdampingBase, hdamping⟩ := (exists_join_damping_threshold_at G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_polylog_bound := input_polylog_bound) (input_cutoffLoss := input_cutoffLoss))  q comparison hD.le
  let K := 2 * G.bounds.constant
  let far := enlargeCoupledFarThreshold damping K
  have hK : 0 < K := mul_pos (by norm_num) G.bounds.constant_positive
  refine ⟨far, K, hK, fun i u h => hQ i u
    (hdampingBase i u (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i sign j hj r z hz hpr hready
  have hbase := raiseComparisonThreshold_ready_base hready
  have hcompare := hdampingBase i z.re hbase
  have hstart := (A.test i).geometry.commonStart_lt_of_mem_room hz.1
  have hcost : 0 ≤ (A.test i).path.joinCost j z.re := div_nonneg (Real.exp_pos _).le
    (((A.test i).geometry.rates_positive sign j z.re
      (far.room_ready i z.re hstart hready sign j)).le)
  have hloss : 0 ≤ input_cutoffLoss.value z.re * (A.test i).path.joinCost j z.re :=
    mul_nonneg (input_cutoffLoss.nonnegative _) hcost
  have hbound : ‖((A.test i).geometry.determination sign j).logarithm r z -
      ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
        K * Real.exp (-z.re) := by
    calc
      _ ≤ G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog q z.re -
          G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) :=
        (hcomparison i sign j hj r z hz hpr hcompare).1
      _ ≤ G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog q z.re -
          G.bounds.joinPrecision * (A.test i).path.joinCost j z.re +
            input_cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_add_of_nonneg_right hloss))
          G.bounds.constant_positive.le
      _ ≤ G.bounds.constant * (2 * Real.exp (-z.re)) :=
        mul_le_mul_of_nonneg_left (hdamping i j z.re hj.le hbase hstart)
          G.bounds.constant_positive.le
      _ = _ := by dsimp only [K]; ring
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
  have heval := raiseComparisonThreshold_level hready he
  rw [hexpr] at heval
  change K ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode z.re at heval
  rw [(A.test i).path.smallest_log z.re ((A.test i).geometry.path_start.trans_lt hstart)] at heval
  have hsmall : K * Real.exp (-z.re) ≤ 1 := by
    simpa only [Real.exp_neg, div_eq_mul_inv] using
      (div_le_one (Real.exp_pos z.re)).mpr heval
  exact ⟨hbound, hbound.trans hsmall⟩

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Combine a permitted threshold with one permitted threshold per level. -/
noncomputable def combineCoupledFarThresholds (base : CoupledFarThreshold G)
    (family : Fin m → CoupledFarThreshold G) : CoupledFarThreshold G where
  threshold := ⟨base.threshold.comparisons ++
    (List.finRange m).flatMap (fun q => (family q).threshold.comparisons)⟩
  expressions := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact base.expressions e he
    · obtain ⟨q, -, hq⟩ := List.mem_flatMap.mp he
      exact (family q).expressions e hq
  packet_ready := fun i u h => base.packet_ready i u (fun e he => h e (List.mem_append_left _ he))

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
