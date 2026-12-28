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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.ExponentialInterpolation
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerCollarDefects1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerCollarDefects2
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerFullGlue
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerGluings
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerLateralGlue
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RootNarrowing1
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Corrections1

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

open Complex

/-- On the root-clipped level-`q` domain the real part of each glued
logarithm of an index `l ≥ q` stays above its reference logarithm up to the
angular error, including the collars, where it is a convex combination. -/
theorem innerFullLog_re_lower (G : CoupledFamily A E p ell) {i : ι} {l q : Fin m}
    (hq : q ≤ p) (hql : q ≤ l) {z : ℂ}
    (hz : z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q) :
    (A.test i).path.referenceLog l z.re - (A.test i).geometry.error.value z.re ≤
      (innerFullLog G i l q hq z).re := by
  obtain ⟨sign, hsign⟩ := hz
  have hd := (rootClippedNarrowing (A.test i).geometry q).coupled_subset sign hsign
  have hband (j : Fin m) (hjq : j ≤ q)
      (hmem : z ∈ ((A.test i).geometry.room sign j).domain) :
      (A.test i).path.referenceLog l z.re - (A.test i).geometry.error.value z.re ≤
        (((A.test i).geometry.determination sign j).logarithm l z).re := by
    have h := (abs_le.mp ((A.test i).geometry.angular_real sign j l z (hjq.trans hql) hmem)).1
    linarith
  rw [(innerFullGlue_local G i q hq l).2.1 sign hsign]
  rcases coupled_domain_closed_cover (A.test i).geometry sign q z hd with
    ⟨j, hjq, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [((innerLateralGlue_local G i sign q hq
      (fun j => ((A.test i).geometry.determination sign j).logarithm l)).1 j hjq z
        hpiece).eq_of_nhds]
    exact hband j hjq hpiece.1
  · have hjnext : j.val + 1 < m := by have := q.isLt; change j.val < q.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    have hnext := (collar_inward_next (A.test i).geometry hjnext hcollar).1
    have hnextq : next ≤ q := by change j.val + 1 ≤ q.val; exact Nat.succ_le_of_lt hj
    have ha := hband j hj.le hcollar.1
    have hb := hband next hnextq hnext
    obtain ⟨θ, hθ, heq⟩ :=
      ((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).real_range z hcollar
    rw [((innerLateralGlue_local G i sign q hq
      (fun j => ((A.test i).geometry.determination sign j).logarithm l)).2.1 j hj z
        hcollar).eq_of_nhds]
    beta_reduce
    rw [← heq]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.ofReal_re, Complex.one_im, Complex.ofReal_im, sub_self, zero_mul, sub_zero]
    have hfirst := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2)
    have hsecond := mul_le_mul_of_nonneg_left hb hθ.1
    nlinarith

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

open Complex

/-- The glued level-`q` scale of index `q` divided by the exponential of the
glued logarithm tends uniformly to one on a common threshold: it is one on
the pure pieces, and on a collar the logarithm gap decays exponentially. -/
theorem exists_inner_ratio_decay (G : CoupledFamily A E p ell) (input_far : CoupledFarThreshold G)
    (input_polylogPower : ℕ)
    (input_polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ input_polylogPower)
    (input_cutoffLoss : VanishingModulus) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      ∀ i (q : Fin m) (hq : q ≤ p) z,
        z ∈ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) q →
        far.threshold.Ready (A.test i).path z.re →
        ‖innerFullScale G i q q hq z / Complex.exp (innerFullLog G i q q hq z) - 1‖ ≤
          K * Real.exp (-z.re) := by
  choose gap Kg hKg hgapBase hgap using fun q : Fin m => (exists_adjacent_logarithm_decay_at G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_polylog_bound := input_polylog_bound) (input_cutoffLoss := input_cutoffLoss))  q
  let K := ∑ q, 2 * Kg q
  have hle (q : Fin m) : 2 * Kg q ≤ K :=
    Finset.single_le_sum (fun a _ => (mul_pos two_pos (hKg a)).le) (Finset.mem_univ q)
  refine ⟨combineCoupledFarThresholds (gap p) gap, K, (mul_pos two_pos (hKg p)).trans_le (hle p),
    fun i u h => hgapBase p i u (combineCoupledFarThresholds_ready h).1, ?_⟩
  rintro i q hq z ⟨sign, hz⟩ hready
  have hgapReady := (combineCoupledFarThresholds_ready hready).2 q
  have hd := (rootClippedNarrowing (A.test i).geometry q).coupled_subset sign hz
  obtain ⟨hscaleEq, hlogEq, -⟩ := innerFullGlue_local G i q hq q
  rw [hscaleEq sign hz, hlogEq sign hz]
  rcases coupled_domain_closed_cover (A.test i).geometry sign q z hd with
    ⟨j, hjq, hpiece⟩ | ⟨j, hj, hcollar⟩
  · rw [((innerLateralGlue_local G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).scale q)).1 j hjq z
          hpiece).eq_of_nhds,
      ((innerLateralGlue_local G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).logarithm q)).1 j hjq z
          hpiece).eq_of_nhds]
    beta_reduce
    rw [BandDetermination.scale, div_self (Complex.exp_ne_zero _), sub_self, norm_zero]
    exact mul_nonneg ((mul_pos two_pos (hKg p)).le.trans (hle p)) (Real.exp_pos _).le
  · obtain ⟨hbound, hsmall⟩ := hgap q i sign j hj q z hcollar (by omega) hgapReady
    have hsmall' : ‖((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm q z -
        ((A.test i).geometry.determination sign j).logarithm q z‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact hsmall
    obtain ⟨θ, hθ, heq⟩ :=
      ((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).real_range z hcollar
    rw [((innerLateralGlue_local G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).scale q)).2.1 j hj z
          hcollar).eq_of_nhds,
      ((innerLateralGlue_local G i sign q hq
        (fun j => ((A.test i).geometry.determination sign j).logarithm q)).2.1 j hj z
          hcollar).eq_of_nhds]
    beta_reduce
    rw [← heq]
    apply (norm_exp_interpolation_ratio_sub_one_le
      (((A.test i).geometry.determination sign j).logarithm q z)
      (((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm q z)
      hθ hsmall').trans
    rw [norm_sub_rev]
    exact ((mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (hle q) (Real.exp_pos _).le)

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
