import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.FlagSequences.PromotionLog
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.AffineLinearForms
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearArguments
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.ReducedMap
import Hilbert16.Separation.Flags
/-! # Actual primary combinations and bounded linear ordinary inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- A restriction of independent product domains also restricts the ordinary
domain, since the smaller chart has an actual free reference point. -/
theorem realFlagCoordinates_ordinary_subset_of_domain_subset
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C C' : RealFlagCoordinates F n b} (hsub : C'.domain ⊆ C.domain) :
    C'.ordinaryDomain ⊆ C.ordinaryDomain := by
  intro t ht
  let s : Space k := fun j => C'.reference 0 (Fin.natAdd n j)
  have hx : Fin.append t s ∈ C'.domain := by
    constructor
    · simpa only [Fin.append_left] using ht
    · simpa only [Fin.append_right] using C'.reference_free 0
  simpa only [Fin.append_left] using (hsub hx).1

/-- A fixed ball gives a positive uniform norm bound on the ordinary room. -/
theorem ordinary_norm_bound_of_ball_subset {n : ℕ} {O : Set (Space n)}
    (b : Space n) (radius : ℝ) (hpositive : 0 < radius)
    (hsub : O ⊆ Metric.ball b radius) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ O, ‖t‖ ≤ M := by
  refine ⟨‖b‖ + radius + 1, by positivity, ?_⟩
  intro t ht
  have hdist : ‖t - b‖ < radius := by simpa only [Metric.mem_ball, dist_eq_norm] using hsub ht
  have hnorm : ‖t‖ ≤ ‖t - b‖ + ‖b‖ := by
    simpa only [sub_add_cancel] using norm_add_le (t - b) b
  linarith

/-- A retained linear ordinary expression is bounded on a fixed norm room. -/
def boundedOrdinaryLinear {n : ℕ} (O : Set (Space n))
    (M : ℝ) (hM : 0 < M) (hbound : ∀ t ∈ O, ‖t‖ ≤ M)
    (L : Space n →L[ℝ] ℝ) : BoundedOrdinaryInput O where
  value := L
  analytic := fun t _ => L.analyticAt t
  bound := ‖L‖ * M + 1
  bound_positive := by positivity
  bounded := by
    intro t ht
    have h := (L.le_opNorm t).trans (mul_le_mul_of_nonneg_left (hbound t ht) (norm_nonneg L))
    simpa only [Real.norm_eq_abs] using h.trans (le_add_of_nonneg_right zero_le_one)

/-- Every positive divergent original linear reading is an actual primary
combination on the retained chart, with the same independent-input values
and both required logarithmic support clauses.
Source: 02-flags.tex:109–133; 11-counting.tex:838–854. -/
theorem retainedAffineMap_primary {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (hdependent : ∀ i, E.oldNode i ∉ range E.signature.freeNode)
    (hlogs : ∀ i j, E.signature.coefficient (E.oldNode i) j ≠ 0 →
      j ∉ range E.signature.freeNode)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ t ∈ C.ordinaryDomain, ‖t‖ ≤ M)
    (L : Space d →L[ℝ] ℝ)
    (hdiverges : Tendsto (fun q => L (retainedAffineMap D E C (C.reference q))) atTop atTop) :
    ∃ primary : PrimaryCombination C,
      ∀ x, primary.eval x = L (retainedAffineMap D E C x) := by
  obtain ⟨c, ordinary, hdep, hpoly, hidentity⟩ :=
    retainedAffineMap_linear_form D E C hdependent hlogs L
  have hleading := divergent_affine_leading (orderedOfFlag C.flag)
    (fun q => L (retainedAffineMap D E C (C.reference q))) hdiverges c
    (fun q => ordinary (fun j => C.reference q (Fin.castAdd E.freeCount j)))
    (ordinary E.flag.ordinaryLimit)
    ((ordinary.continuous.tendsto _).comp C.ordinary_limit) (fun q => by
      simpa only [orderedOfFlag, C.reference_scale q] using hidentity (C.reference q))
  refine ⟨{
    coefficient := c
    ordinary := boundedOrdinaryLinear C.ordinaryDomain M hM hbound ordinary
    positive_leading := hleading
    primary_logs := hdep
    polynomial_logs := hpoly
  }, fun x => (hidentity x).symm⟩

/-- A finite original scalar limit supplies the same bounded ordinary
clock on the whole independent chart.
Source: 02-flags.tex:109–118; 11-counting.tex:855–862. -/
theorem retainedAffineMap_ordinary_clock {d : ℕ} {input : ℕ → Space d}
    (D : LinearFlagReduction input) (E : RetainingExtension D.flag)
    (C : RealFlagCoordinates E.signature E.ordinaryCount E.flag.ordinaryLimit)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ t ∈ C.ordinaryDomain, ‖t‖ ≤ M)
    (L : Space d →L[ℝ] ℝ) (v : ℝ)
    (hlimit : Tendsto (fun q => L (input q)) atTop (𝓝 v)) :
    ∃ ordinary : BoundedOrdinaryInput C.ordinaryDomain,
      ∀ x, L (retainedAffineMap D E C x) =
        ordinary.value (fun j => x (Fin.castAdd E.freeCount j)) := by
  obtain ⟨ordinary, hordinary⟩ := linearFlagReduction_ordinary_linear_form D L v hlimit
  let remainder := ordinary.comp (ordinaryCoordinateProjection E.retainedOrdinary)
  refine ⟨boundedOrdinaryLinear C.ordinaryDomain M hM hbound remainder, ?_⟩
  intro x
  exact hordinary (fun i => C.scale x (E.oldNode i))
    (fun j => x (Fin.castAdd E.freeCount (E.retainedOrdinary j)))

end Hilbert16.RawPackets
