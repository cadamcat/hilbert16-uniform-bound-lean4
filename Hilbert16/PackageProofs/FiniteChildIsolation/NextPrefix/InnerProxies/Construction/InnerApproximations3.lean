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
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerApproximations1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerApproximations2
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerFullGlue
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerGluings
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RootNarrowing1
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Approximations3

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

/-- The same glued scales and logarithms approximate each owning band
determination, with one common vanishing error.
Source: 03-separation.tex:321–433,450–472. -/
theorem exists_inner_glue_approximation (G : CoupledFamily A E p ell) (input_far : CoupledFarThreshold G)
    (input_polylogPower : ℕ)
    (input_polylog_bound : ∀ i, (A.test i).geometry.polylogPower ≤ input_polylogPower) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus),
      (∀ i u, far.threshold.Ready (A.test i).path u → input_far.threshold.Ready (A.test i).path u) ∧
      (∀ i (q l : Fin m) (hl : l ≤ p) sign (j : Fin m) z, q < p → q ≤ l →
        l.val ≤ q.val + 1 → j.val ≤ q.val + 1 →
        z ∈ innerProxyDomain (A.test i).geometry q →
        0 ≤ signedHeight sign z →
        signedHeight sign z < ((A.test i).geometry.room sign q).good z.re +
          ((A.test i).geometry.room sign q).collarWidth z.re →
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z < ((A.test i).geometry.room sign j).good z.re +
          ((A.test i).geometry.room sign j).collarWidth z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖innerFullScale G i l l hl z - ((A.test i).geometry.determination sign j).scale l z‖ ≤
          error.value z.re) ∧
      (∀ i (q : Fin m) (hq : q ≤ p) sign (j : Fin m) z, q < p → j ≤ q →
        z ∈ innerProxyDomain (A.test i).geometry q →
        0 ≤ signedHeight sign z →
        signedHeight sign z < ((A.test i).geometry.room sign q).good z.re +
          ((A.test i).geometry.room sign q).collarWidth z.re →
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z < ((A.test i).geometry.room sign j).good z.re +
          ((A.test i).geometry.room sign j).collarWidth z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖innerFullLog G i q q hq z - ((A.test i).geometry.determination sign j).logarithm q z‖ ≤
          error.value z.re) := by
  obtain ⟨far, K, hK, hbase, hdiff⟩ := (exists_inner_join_difference G (input_far := input_far) (input_polylogPower := input_polylogPower) (input_polylog_bound := input_polylog_bound))
  let error : VanishingModulus :=
    { value := fun u => K * Real.exp (-u)
      nonnegative := fun u => mul_nonneg hK.le (Real.exp_pos _).le
      tends_zero := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K }
  refine ⟨far, error, hbase, ?_, ?_⟩
  · intro i q l hl sign j z hqp hql hlq hjq hzq hh0 hhq hz htop hready
    have hstart : (A.test i).geometry.commonStart < z.re := hzq.1
    have hjL : j.val ≤ l.val + 1 := by
      have := hql; change q.val ≤ l.val at this; omega
    have hLtop : j.val = l.val + 1 → signedHeight sign z <
        ((A.test i).geometry.room sign l).good z.re +
          ((A.test i).geometry.room sign l).collarWidth z.re := by
      intro hjv
      have hlq' : l = q := by
        apply Fin.ext
        have := hql; change q.val ≤ l.val at this; omega
      rw [hlq']; exact hhq
    have hmem := mem_rootClipped_level (A.test i).geometry sign l j z hstart hz hh0 htop hjL hLtop
    rw [(innerFullGlue_local G i l hl l).1 sign hmem]
    rcases innerLateralGlue_cases G i sign l hl
        (fun k => ((A.test i).geometry.determination sign k).scale l) j z hstart hz htop hjL hLtop
      with h1 | ⟨hjl, hj1, χ, hχ, hcol, h2⟩ | ⟨hj0, χ, hχ, hcol, h3⟩
    · rw [h1, sub_self, norm_zero]; exact error.nonnegative _
    · rw [h2, add_sub_cancel_left, norm_mul]
      have hd := (hdiff i sign j hj1 l z hcol hjl.le hready).2
      rw [norm_sub_rev] at hd
      calc ‖χ‖ * _ ≤ 1 * (K * Real.exp (-z.re)) :=
            mul_le_mul hχ hd (norm_nonneg _) zero_le_one
        _ = error.value z.re := one_mul _
    · rw [h3, add_sub_cancel_left, norm_mul]
      let jm : Fin m := ⟨j.val - 1, by omega⟩
      have hjm1 : jm.val + 1 < m := by change j.val - 1 + 1 < m; have := j.isLt; omega
      have hjml : jm ≤ l := by
        change j.val - 1 ≤ l.val; have := hql; change q.val ≤ l.val at this; omega
      have hidx : (⟨jm.val + 1, hjm1⟩ : Fin m) = j :=
        Fin.ext (by change j.val - 1 + 1 = j.val; omega)
      have hd := (hdiff i sign jm hjm1 l z hcol hjml hready).2
      rw [hidx] at hd
      calc ‖χ‖ * _ ≤ 1 * (K * Real.exp (-z.re)) :=
            mul_le_mul hχ hd (norm_nonneg _) zero_le_one
        _ = error.value z.re := one_mul _
  · intro i q hq sign j z hqp hjq hzq hh0 hhq hz htop hready
    have hstart : (A.test i).geometry.commonStart < z.re := hzq.1
    have hjL : j.val ≤ q.val + 1 := by have := hjq; change j.val ≤ q.val at this; omega
    have hLtop : j.val = q.val + 1 → signedHeight sign z <
        ((A.test i).geometry.room sign q).good z.re +
          ((A.test i).geometry.room sign q).collarWidth z.re := by
      intro hjv; have := hjq; change j.val ≤ q.val at this; omega
    have hmem := mem_rootClipped_level (A.test i).geometry sign q j z hstart hz hh0 htop hjL hLtop
    rw [(innerFullGlue_local G i q hq q).2.1 sign hmem]
    rcases innerLateralGlue_cases G i sign q hq
        (fun k => ((A.test i).geometry.determination sign k).logarithm q) j z hstart hz htop
        hjL hLtop
      with h1 | ⟨hjl, hj1, χ, hχ, hcol, h2⟩ | ⟨hj0, χ, hχ, hcol, h3⟩
    · rw [h1, sub_self, norm_zero]; exact error.nonnegative _
    · rw [h2, add_sub_cancel_left, norm_mul]
      have hd := (hdiff i sign j hj1 q z hcol hjl.le hready).1
      rw [norm_sub_rev] at hd
      calc ‖χ‖ * _ ≤ 1 * (K * Real.exp (-z.re)) :=
            mul_le_mul hχ hd (norm_nonneg _) zero_le_one
        _ = error.value z.re := one_mul _
    · rw [h3, add_sub_cancel_left, norm_mul]
      let jm : Fin m := ⟨j.val - 1, by omega⟩
      have hjm1 : jm.val + 1 < m := by change j.val - 1 + 1 < m; have := j.isLt; omega
      have hjmq : jm ≤ q := by
        change j.val - 1 ≤ q.val; have := hjq; change j.val ≤ q.val at this; omega
      have hidx : (⟨jm.val + 1, hjm1⟩ : Fin m) = j :=
        Fin.ext (by change j.val - 1 + 1 = j.val; omega)
      have hd := (hdiff i sign jm hjm1 q z hcol hjmq hready).1
      rw [hidx] at hd
      calc ‖χ‖ * _ ≤ 1 * (K * Real.exp (-z.re)) :=
            mul_le_mul hχ hd (norm_nonneg _) zero_le_one
        _ = error.value z.re := one_mul _

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
