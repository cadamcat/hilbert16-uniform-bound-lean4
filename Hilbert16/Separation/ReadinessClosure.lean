import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ForwardDomains
/-!
Closed numerical readiness and the real rays of coupled domains.
Continuous comparisons force readiness at the left endpoint of every
domain ray. The same closed readiness then holds throughout the closed
real ray of a holomorphic proxy.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k}

/-- The real path rate is continuous, including at its starting point. -/
theorem continuous_path_rate (P : FreePath F) (j : Fin m) : Continuous (P.rate j) := by
  exact (P.referenceLog_smooth j).continuous_deriv (by simp)

/-- The logarithm, scale, speed, logarithmic gap and speed gap comparisons
are continuous on the entire real line. -/
theorem continuous_basic_rate_comparisons (P : FreePath F) (j l : Fin m) :
    Continuous ((RateExpression.logarithm j).eval P) ∧
      Continuous ((RateExpression.scale j).eval P) ∧
      Continuous ((RateExpression.speed j).eval P) ∧
      Continuous ((RateExpression.add (.logarithm j)
        (.mul (.constant (-1)) (.logarithm l))).eval P) ∧
      Continuous ((RateExpression.add (.speed j)
        (.mul (.constant (-1)) (.speed l))).eval P) := by
  have hj := (P.referenceLog_smooth j).continuous
  have hl := (P.referenceLog_smooth l).continuous
  exact ⟨hj, Real.continuous_exp.comp hj, continuous_path_rate P j,
    hj.add (continuous_const.mul hl),
    (continuous_path_rate P j).add (continuous_const.mul (continuous_path_rate P l))⟩

/-- Nonstrict numerical thresholds in continuous comparisons define a
closed set of real points. -/
theorem isClosed_ready_of_continuous (P : FreePath F) (H : RateThreshold m)
    (hcontinuous : ∀ e ∈ H.comparisons, Continuous (e.1.eval P)) :
    IsClosed {u : ℝ | H.Ready P u} := by
  have heq : {u : ℝ | H.Ready P u} =
      ⋂ (e : RateExpression m × ℝ), ⋂ (_ : e ∈ H.comparisons),
        {u : ℝ | e.2 ≤ e.1.eval P u} := by
    ext u
    simp only [RateThreshold.Ready, mem_setOf_eq, mem_iInter]
  rw [heq]
  exact isClosed_iInter fun e => isClosed_iInter fun he =>
    isClosed_le continuous_const (hcontinuous e he)

/-- Closed readiness on every point strictly after c extends to c. -/
theorem ready_at_endpoint_of_isClosed (P : FreePath F) (H : RateThreshold m) (c : ℝ)
    (hclosed : IsClosed {u : ℝ | H.Ready P u})
    (hray : ∀ u : ℝ, c < u → H.Ready P u) : H.Ready P c := by
  have hsub : Ioi c ⊆ {u : ℝ | H.Ready P u} := fun u hu => hray u hu
  exact closure_minimal hsub hclosed (by simp)

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- A permitted threshold inherits closed readiness from continuity of
the original family's allowed comparison expressions. -/
theorem isClosed_far_ready_of_continuous (far : CoupledFarThreshold G) (i : ι)
    (hcontinuous : ∀ e ∈ A.threshold.comparisons, Continuous (e.1.eval (A.test i).path)) :
    IsClosed {u : ℝ | far.threshold.Ready (A.test i).path u} := by
  apply isClosed_ready_of_continuous
  intro e he
  obtain ⟨t, ht, hexpr⟩ := far.expressions e he
  rw [hexpr]
  exact hcontinuous t ht

/-- Closed readiness on the proxy's open real ray extends to its common
starting endpoint. -/
theorem proxy_ready_at_commonStart_of_closed_readiness (B : CoupledProxyFamily G) (i : ι)
    (hclosed : IsClosed {u : ℝ | B.far.threshold.Ready (A.test i).path u}) :
    B.far.threshold.Ready (A.test i).path (B.narrowing i).geometry.commonStart := by
  apply ready_at_endpoint_of_isClosed _ _ _ hclosed
  intro u hu
  exact B.ready i u ((real_mem_fullCoupledDomain_iff (B.narrowing i).geometry p u).mpr hu)

/-- Continuous allowed comparisons give readiness on the proxy's entire
closed real ray, including its starting endpoint. -/
theorem proxy_ready_on_closed_ray_of_continuous (B : CoupledProxyFamily G) (i : ι)
    (hcontinuous : ∀ e ∈ A.threshold.comparisons, Continuous (e.1.eval (A.test i).path))
    {u : ℝ} (hu : (B.narrowing i).geometry.commonStart ≤ u) :
    B.far.threshold.Ready (A.test i).path u := by
  rcases eq_or_lt_of_le hu with heq | hlt
  · rw [← heq]
    exact proxy_ready_at_commonStart_of_closed_readiness B i
      (isClosed_far_ready_of_continuous B.far i hcontinuous)
  · exact B.ready i u ((real_mem_fullCoupledDomain_iff (B.narrowing i).geometry p u).mpr hlt)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.continuous_basic_rate_comparisons
#print axioms Hilbert16.Separation.isClosed_ready_of_continuous
#print axioms Hilbert16.Separation.isClosed_far_ready_of_continuous
#print axioms Hilbert16.Separation.proxy_ready_at_commonStart_of_closed_readiness
#print axioms Hilbert16.Separation.proxy_ready_on_closed_ray_of_continuous
