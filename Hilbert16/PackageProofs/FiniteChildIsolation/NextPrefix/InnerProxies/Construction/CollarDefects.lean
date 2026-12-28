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
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SourceGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Collar Defects

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

/-- Subtracting a cutoff from one negates its actual defect. -/
theorem pathDefect_one_sub (χ : ℂ → ℂ) (z : ℂ) :
    pathDefect (fun w => 1 - χ w) z = -pathDefect χ z := by
  simp only [pathDefect, fderiv_const_sub, neg_apply]
  ring

end

section

/-- Differentiation of the actual interpolation retains the cutoff defect
multiplied by the difference of the two local values. -/
theorem pathDefect_interpolation {χ a b : ℂ → ℂ} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ z) (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z) :
    pathDefect (fun w => (1 - χ w) * a w + χ w * b w) z =
      (1 - χ z) * pathDefect a z + χ z * pathDefect b z + (b z - a z) * pathDefect χ z := by
  have hχ0 : DifferentiableAt ℝ (fun w => 1 - χ w) z := (differentiableAt_const (1 : ℂ)).sub hχ
  rw [pathDefect_add (f := fun w => (1 - χ w) * a w) (g := fun w => χ w * b w)
      (hχ0.mul ha) (hχ.mul hb),
    pathDefect_mul hχ0 ha, pathDefect_mul hχ hb,
    pathDefect_one_sub]
  ring

end

section

/-- A convex interpolation costs at most two local defect bounds plus the
actual value difference times the cutoff defect. -/
theorem norm_pathDefect_interpolation_le {χ a b : ℂ → ℂ} {z : ℂ} {A B : ℝ}
    (hχ : DifferentiableAt ℝ χ z) (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hχ0 : ‖1 - χ z‖ ≤ 1) (hχ1 : ‖χ z‖ ≤ 1)
    (hDa : ‖pathDefect a z‖ ≤ A) (hDb : ‖pathDefect b z‖ ≤ A)
    (hproduct : ‖b z - a z‖ * ‖pathDefect χ z‖ ≤ B) :
    ‖pathDefect (fun w => (1 - χ w) * a w + χ w * b w) z‖ ≤ 2 * A + B := by
  rw [pathDefect_interpolation hχ ha hb]
  have hfirst : ‖(1 - χ z) * pathDefect a z‖ ≤ A := by
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right hχ0 (norm_nonneg _)).trans_eq (one_mul _)).trans hDa
  have hsecond : ‖χ z * pathDefect b z‖ ≤ A := by
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)).trans_eq (one_mul _)).trans hDb
  calc
    _ ≤ ‖(1 - χ z) * pathDefect a z + χ z * pathDefect b z‖ +
        ‖(b z - a z) * pathDefect χ z‖ := norm_add_le _ _
    _ ≤ (‖(1 - χ z) * pathDefect a z‖ + ‖χ z * pathDefect b z‖) +
        ‖(b z - a z) * pathDefect χ z‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (A + A) + B := add_le_add (add_le_add hfirst hsecond) (by simpa only [norm_mul] using hproduct)
    _ = _ := by ring

end

section

/-- A logarithmic norm bound controls the actual norm. -/
theorem norm_le_exp_of_logPlusNorm_le {x : ℂ} {L : ℝ} (h : logPlusNorm x ≤ L) : ‖x‖ ≤ Real.exp L := by
  have hpos : 0 < max (1 : ℝ) ‖x‖ := zero_lt_one.trans_le (le_max_left _ _)
  calc
    ‖x‖ ≤ max 1 ‖x‖ := le_max_right _ _
    _ = Real.exp (Real.log (max 1 ‖x‖)) := (Real.exp_log hpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr h

end

section

/-- The actual collar lies inward of both original sides and in the next
original band. -/
theorem collar_inward_next {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} (hj : j.val + 1 < m)
    {z : ℂ} (hz : z ∈ (geometry.room sign j).collar) :
    z ∈ (geometry.room sign ⟨j.val + 1, hj⟩).domain ∧
      signedHeight sign z < (geometry.room sign j).side z.re ∧
      signedHeight sign z < (geometry.room sign ⟨j.val + 1, hj⟩).side z.re := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  have hside := (geometry.room sign j).side_positive z.re hz.1.1
  have horder := ((geometry.room sign j).ordered z.re hz.1.1).2.1
  have hown : signedHeight sign z < (geometry.room sign j).side z.re := by linarith
  have hfringe : z ∈ (geometry.room sign j).fringe := ⟨hz.1, by linarith, hown.le⟩
  have hstart : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hz.1.1
  exact ⟨geometry.fringe_overlap sign j hj hfringe, hown,
    hown.trans (side_height_strictMono geometry sign hstart (by change j.val < j.val + 1; omega))⟩

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Combine two permitted finite numerical thresholds. -/
noncomputable def combineCoupledFarThreshold (left right : CoupledFarThreshold G) : CoupledFarThreshold G where
  threshold := ⟨left.threshold.comparisons ++ right.threshold.comparisons⟩
  expressions := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact left.expressions e he
    · exact right.expressions e he
  packet_ready := fun i u h => left.packet_ready i u (fun e he => h e (List.mem_append_left _ he))

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- combineCoupledFarThreshold ready. -/
theorem combineCoupledFarThreshold_ready {left right : CoupledFarThreshold G} {i : ι} {u : ℝ}
    (h : (combineCoupledFarThreshold left right).threshold.Ready (A.test i).path u) :
    left.threshold.Ready (A.test i).path u ∧ right.threshold.Ready (A.test i).path u :=
  ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Both coefficients of the actual selected interpolation have norm at
most one. -/
theorem join_cutoff_norms (G : CoupledFamily A E p ell) {i : ι} {sign : Bool} {j : Fin m}
    (hj : j < p) {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).collar) :
    ‖1 - ((G.packet i sign).joinRule j hj).value z‖ ≤ 1 ∧
      ‖((G.packet i sign).joinRule j hj).value z‖ ≤ 1 := by
  obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hj).real_range z hz
  constructor
  · calc
      _ = ‖((1 - θ : ℝ) : ℂ)‖ := by rw [← heq, Complex.ofReal_sub, Complex.ofReal_one]
      _ = 1 - θ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.2])]
      _ ≤ 1 := by linarith [hθ.1]
  · rw [← heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ.1]
    exact hθ.2

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
