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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CoupledCover
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CoupledRegions
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerBackgroundDecay2
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerCollarDefects1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerCollarDefects2
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerFullGlue
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerGluings
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerLateralGlue
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.OpenDomains
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RawLogGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RootNarrowing1
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Defects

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

/-- The glued level-`q` scales and logarithms have one common exponentially
decaying defect on the root-clipped level-`q` domain. On a closed pure piece
the defect is a band defect at level `q`; on a collar it is a convex
interpolation of two band defects plus the difference of the adjacent
determinations times the cutoff defect, which the join precision damps. -/
theorem exists_inner_defect_decay (G : CoupledFamily A E p ell) (input_far : CoupledFarThreshold G)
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
    (input_epsilon_fixed : ∀ i j, (A.test i).geometry.epsilon j = input_epsilon j)
    (input_cutoffLoss : VanishingModulus)
    (input_join_cutoff_smooth : ∀ i sign j (hj : j < p) z,
    z ∈ ((A.test i).geometry.room sign j).collar →
    ContDiffAt ℝ 1 ((G.packet i sign).joinRule j hj).value z)
    (input_join_cutoff_loss : ∀ i sign j (hj : j < p) z,
    z ∈ ((A.test i).geometry.room sign j).collar → input_far.threshold.Ready (A.test i).path z.re →
    ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
      logPlusNorm (fderiv ℝ ((G.packet i sign).joinRule j hj).value
        z direction) ≤ input_cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      ∀ i (l q : Fin m) (hq : q ≤ p) z, q ≤ l →
        z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q →
        (A.test i).workingAnchor - R.backstep ≤ z.re → far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect (innerFullScale G i l q hq) z‖ ≤ K * Real.exp (-z.re) ∧
        ‖pathDefect (innerFullLog G i l q hq) z‖ ≤ K * Real.exp (-z.re) := by
  choose band Kb hKb hbandBase hband using fun q : Fin m =>
    (exists_inward_band_defect_decay_threshold_at G (input_far := input_far) (input_zeroth := input_zeroth) (input_polylogPower := input_polylogPower) (input_bufferPower := input_bufferPower) (input_polylog_bound := input_polylog_bound) (input_buffer_bound := input_buffer_bound) (input_leading_buffer := input_leading_buffer) (input_epsilon := input_epsilon) (input_epsilon_positive := input_epsilon_positive) (input_epsilon_fixed := input_epsilon_fixed))  q
  choose comparison D hD _ hcomparison using fun q : Fin m =>
    (exists_adjacent_band_join_estimate_at G (input_far := input_far))  q
  choose damping hdampingBase hdamping using fun q : Fin m =>
    (exists_join_damping_threshold_at G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_polylog_bound := input_polylog_bound) (input_cutoffLoss := input_cutoffLoss))  q
      (combineCoupledFarThreshold (band q) (comparison q)) (hD q).le
  let far := combineCoupledFarThresholds (damping p) damping
  let total : Fin m → ℝ := fun q => 2 * Kb q + 4 * G.bounds.constant
  have htotal (q : Fin m) : Kb q < total q := by
    dsimp only [total]
    linarith [hKb q, G.bounds.constant_positive]
  let K := ∑ q, total q
  have hle (q : Fin m) : total q ≤ K :=
    Finset.single_le_sum (fun a _ => ((hKb a).trans (htotal a)).le) (Finset.mem_univ q)
  refine ⟨far, K, (hKb p).trans ((htotal p).trans_le (hle p)), ?_, ?_⟩
  · intro i u h
    exact hbandBase p i u (combineCoupledFarThreshold_ready
      (hdampingBase p i u (combineCoupledFarThresholds_ready h).1)).1
  intro i l q hq z hql hz hanchor hready
  obtain ⟨sign, hzs⟩ := hz
  have hdampReady := (combineCoupledFarThresholds_ready hready).2 q
  obtain ⟨hbandReady, hcomparisonReady⟩ :=
    combineCoupledFarThreshold_ready (hdampingBase q i z.re hdampReady)
  have hIready := hbandBase q i z.re hbandReady
  have hopen : IsOpen (coupledDomain (rootClippedGeometry (A.test i).geometry) sign q) :=
    rootClipped_coupledDomain_isOpen (A.test i).geometry C.firstBand_zero sign q
      (isOpen_coupledDomain (A.test i).geometry sign q)
  have hd : z ∈ coupledDomain (A.test i).geometry sign q :=
    (rootClippedNarrowing (A.test i).geometry q).coupled_subset sign hzs
  obtain ⟨hscaleEq, hlogEq, -⟩ := innerFullGlue_local G i q hq l
  let vs : Fin m → ℂ → ℂ := fun j => ((A.test i).geometry.determination sign j).scale l
  let vl : Fin m → ℂ → ℂ := fun j => ((A.test i).geometry.determination sign j).logarithm l
  have hscaleGerm : innerFullScale G i l q hq =ᶠ[𝓝 z] innerLateralGlue G i sign q hq vs :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hzs) (hscaleEq sign)
  have hlogGerm : innerFullLog G i l q hq =ᶠ[𝓝 z] innerLateralGlue G i sign q hq vl :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hzs) (hlogEq sign)
  rw [pathDefect_congr hscaleGerm, pathDefect_congr hlogGerm]
  have hql' : q.val ≤ l.val + 1 := by change q.val ≤ l.val at hql; omega
  have hmono : total q * Real.exp (-z.re) ≤ K * Real.exp (-z.re) :=
    mul_le_mul_of_nonneg_right (hle q) (Real.exp_pos _).le
  rcases coupled_domain_closed_cover (A.test i).geometry sign q z hd with
    ⟨j, hjq, hzj⟩ | ⟨j, hj, hzj⟩
  · have hside := (coupledClosedInterior_below_own_side (A.test i).geometry hjq hzj hd).le
    obtain ⟨hlogBound, hscaleBound⟩ :=
      hband q i sign j l l z hzj.1 hside hjq hql' le_rfl hanchor hbandReady
    have hKbK : Kb q * Real.exp (-z.re) ≤ K * Real.exp (-z.re) :=
      (mul_le_mul_of_nonneg_right (htotal q).le (Real.exp_pos _).le).trans hmono
    rw [pathDefect_congr ((innerLateralGlue_local G i sign q hq vs).1 j hjq z hzj),
      pathDefect_congr ((innerLateralGlue_local G i sign q hq vl).1 j hjq z hzj)]
    exact ⟨(hscaleBound hql).trans hKbK, hlogBound.trans hKbK⟩
  · have hjp : j < p := lt_of_lt_of_le hj hq
    have hjnext : j.val + 1 < m := by have := q.isLt; change j.val < q.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    obtain ⟨hnextBand, hownSide, hnextSide⟩ := collar_inward_next (A.test i).geometry hjnext hzj
    have hnextq : next ≤ q := by change j.val + 1 ≤ q.val; exact Nat.succ_le_of_lt hj
    obtain ⟨hlogA, hscaleA⟩ :=
      hband q i sign j l l z hzj.1 hownSide.le hj.le hql' le_rfl hanchor hbandReady
    obtain ⟨hlogB, hscaleB⟩ :=
      hband q i sign next l l z hnextBand hnextSide.le hnextq hql' le_rfl hanchor hbandReady
    obtain ⟨hgapLog, hgapScale⟩ := hcomparison q i sign j hj l z hzj hql' hcomparisonReady
    have hcutoff := (join_cutoff_defect_le_inputs (input_far := input_far) (input_cutoffLoss := input_cutoffLoss) (input_join_cutoff_loss := input_join_cutoff_loss))  hjp hzj hIready
    have hdamp := hdamping q i j z.re hj.le hdampReady
      ((A.test i).geometry.commonStart_lt_of_mem_room hzj.1)
    have hproduct {x y : ℂ}
        (hxy : ‖x - y‖ ≤ G.bounds.constant * Real.exp (D q * (A.test i).path.referenceLog q z.re -
          G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) :
        ‖y - x‖ * ‖pathDefect ((G.packet i sign).joinRule j hjp).value z‖ ≤
          4 * G.bounds.constant * Real.exp (-z.re) := by
      calc
        _ = ‖x - y‖ * ‖pathDefect ((G.packet i sign).joinRule j hjp).value z‖ := by
          rw [norm_sub_rev]
        _ ≤ (G.bounds.constant * Real.exp (D q * (A.test i).path.referenceLog q z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re)) *
            (2 * Real.exp (input_cutoffLoss.value z.re * (A.test i).path.joinCost j z.re)) :=
          mul_le_mul hxy hcutoff (norm_nonneg _)
            (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le)
        _ = (2 * G.bounds.constant) * Real.exp (D q * (A.test i).path.referenceLog q z.re -
              G.bounds.joinPrecision * (A.test i).path.joinCost j z.re +
                input_cutoffLoss.value z.re * (A.test i).path.joinCost j z.re) := by
          rw [Real.exp_add]
          ring
        _ ≤ (2 * G.bounds.constant) * (2 * Real.exp (-z.re)) :=
          mul_le_mul_of_nonneg_left hdamp (mul_nonneg (by norm_num) G.bounds.constant_positive.le)
        _ = _ := by ring
    have hχ : DifferentiableAt ℝ ((G.packet i sign).joinRule j hjp).value z :=
      (input_join_cutoff_smooth i sign j hjp z hzj).differentiableAt (by norm_num)
    obtain ⟨hχ0, hχ1⟩ := join_cutoff_norms G hjp hzj
    have hla := band_logarithm_differentiableAt (A.test i).geometry hzj.1 l
    have hlb := band_logarithm_differentiableAt (A.test i).geometry hnextBand l
    have hfinal : 2 * (Kb q * Real.exp (-z.re)) + 4 * G.bounds.constant * Real.exp (-z.re) =
        total q * Real.exp (-z.re) := by
      dsimp only [total]
      ring
    rw [pathDefect_congr ((innerLateralGlue_local G i sign q hq vs).2.1 j hj z hzj),
      pathDefect_congr ((innerLateralGlue_local G i sign q hq vl).2.1 j hj z hzj)]
    exact ⟨((norm_pathDefect_interpolation_le hχ hla.cexp hlb.cexp hχ0 hχ1 (hscaleA hql)
        (hscaleB hql) (hproduct (hgapScale hql))).trans_eq hfinal).trans hmono,
      ((norm_pathDefect_interpolation_le hχ hla hlb hχ0 hχ1 hlogA hlogB
        (hproduct hgapLog)).trans_eq hfinal).trans hmono⟩

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
