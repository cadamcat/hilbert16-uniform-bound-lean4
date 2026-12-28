import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LinearLogLift
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.LogarithmicGraph
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.TriangularRealization
/-! # Real charts for saturated flags with ordinary linear backgrounds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- The real independent free inputs are positive. -/
def positiveFreeDomain (k : ℕ) : Set (Space k) := {S | ∀ j, 0 < S j}

theorem positiveFreeDomain_open (k : ℕ) : IsOpen (positiveFreeDomain k) := by
  have h : positiveFreeDomain k = ⋂ j : Fin k, {S : Space k | 0 < S j} := by
    ext S
    simp [positiveFreeDomain]
  rw [h]
  exact isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (continuous_apply j))

/-- The selected positive scale tuple is exactly the triangular analytic
realization with its same ordinary and free values.
Source: 02-flags.tex:25–49,109–133. -/
theorem LinearFlagBackground.realization_reference {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {B : Space n →L[ℝ] Space m}
    (hB : LinearFlagBackground A B) (q : ℕ) :
    A.sequence.scale q = linearFlagRealization F B
      (Fin.append (A.ordinary q) (fun j => A.sequence.scale q (F.freeNode j))) := by
  apply linearFlagRealization_unique
  · exact A.sequence.positive q
  · intro j
    simp only [Fin.append_right]
  · intro i hi
    simpa only [Fin.append_left, ← hB.1 q] using A.sequence.exact_dependency q i hi

/-- A bounded ordinary ball and the positive free domain carry the real
analytic saturated flag with its actual selected reference values.
Source: 02-flags.tex:25–49,92–133; 11-counting.tex:838–854. -/
def boundedLinearRealChart {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (B : Space n →L[ℝ] Space m)
    (hB : LinearFlagBackground A B) (hsaturated : Saturated A.sequence)
    (radius : ℝ) (hradius : 0 < radius)
    (hroom : ∀ q, A.ordinary q ∈ Metric.ball A.ordinaryLimit radius) :
    RealFlagCoordinates F n A.ordinaryLimit where
  ordinaryDomain := Metric.ball A.ordinaryLimit radius
  ordinary_open := Metric.isOpen_ball
  ordinary_contains := Metric.mem_ball_self hradius
  freeDomain := positiveFreeDomain k
  free_open := positiveFreeDomain_open k
  scale := linearFlagRealization F B
  scale_analytic := (linearFlagRealization_analytic F B).mono (subset_univ _)
  background := B
  background_analytic := fun t _ => B.analyticAt t
  backgroundBound := ‖B‖ * (‖A.ordinaryLimit‖ + radius) + 1
  backgroundBound_positive := by positivity
  background_bounded := by
    intro t ht
    have hnorm : ‖t‖ ≤ ‖A.ordinaryLimit‖ + radius := by
      have hdist : ‖t - A.ordinaryLimit‖ < radius := by
        simpa only [Metric.mem_ball, dist_eq_norm] using ht
      calc
        ‖t‖ = ‖A.ordinaryLimit + (t - A.ordinaryLimit)‖ := by congr 1; abel
        _ ≤ ‖A.ordinaryLimit‖ + ‖t - A.ordinaryLimit‖ := norm_add_le _ _
        _ ≤ ‖A.ordinaryLimit‖ + radius := add_le_add le_rfl hdist.le
    exact (B.le_opNorm t).trans ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg B)).trans
      (le_add_of_nonneg_right zero_le_one))
  positive := by
    intro t _ S hS i
    exact linearFlagRealization_positive F B (Fin.append t S)
      (fun j => by simpa only [Fin.append_right] using hS j) i
  free_identity := by
    intro t _ S _ j
    simpa only [Fin.append_right] using linearFlagRealization_free F B (Fin.append t S) j
  dependency := by
    intro t _ S _ i hi
    simpa only [Fin.append_left] using linearFlagRealization_dependency F B (Fin.append t S) i hi
  reference := fun q => Fin.append (A.ordinary q) (fun j => A.sequence.scale q (F.freeNode j))
  reference_ordinary := by intro q; simpa only [Fin.append_left] using hroom q
  reference_free := by intro q j; simpa only [Fin.append_right] using A.sequence.positive q (F.freeNode j)
  ordinary_limit := by simpa only [Fin.append_left] using A.ordinary_converges
  flag := A.sequence
  flag_saturated := hsaturated
  reference_scale := hB.realization_reference
  reference_background := by intro q; simpa only [Fin.append_left] using hB.1 q

/-- Convergence selects a tail on any prescribed ordinary ball, and the
same flag admits its concrete analytic real chart there. The ball is chosen
for the fixed family before any per-anchor recovery neighborhoods.
Source: 02-flags.tex:92–133; 11-counting.tex:838–854,911–923. -/
theorem linearRealChart_exists {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (B : Space n →L[ℝ] Space m)
    (hB : LinearFlagBackground A B) (hsaturated : Saturated A.sequence)
    (radius : ℝ) (hradius : 0 < radius) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ),
      ∃ C : RealFlagCoordinates F n A.ordinaryLimit,
        C.ordinaryDomain = Metric.ball A.ordinaryLimit radius ∧
        C.freeDomain = positiveFreeDomain k ∧ C.background = B ∧
        C.scale = linearFlagRealization F B ∧ C.flag = (restrictFlag A σ hσ).sequence ∧
        ∀ q, C.reference q = Fin.append (A.ordinary (σ q))
          (fun j => A.sequence.scale (σ q) (F.freeNode j)) := by
  have heventually : ∀ᶠ q in atTop, A.ordinary q ∈ Metric.ball A.ordinaryLimit radius :=
    A.ordinary_converges.eventually (Metric.ball_mem_nhds A.ordinaryLimit hradius)
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 heventually
  let σ : ℕ → ℕ := fun q => q + Q
  have hσ : StrictMono σ := fun a b hab => Nat.add_lt_add_right hab Q
  have hroom : ∀ q, (restrictFlag A σ hσ).ordinary q ∈
      Metric.ball A.ordinaryLimit radius := fun q => hQ (σ q) (by dsimp [σ]; omega)
  exact ⟨σ, hσ, boundedLinearRealChart (restrictFlag A σ hσ) B (hB.restrict σ hσ)
    (hsaturated.reindex σ hσ) radius hradius hroom, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

end Hilbert16.RawPackets
