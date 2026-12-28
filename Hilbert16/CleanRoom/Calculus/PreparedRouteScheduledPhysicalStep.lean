import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledActiveSquare
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # A physical change measured at its corrected inputs -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

/-- The selected map is read with all original free arguments
fixed. Its inverse cost is measured at the new samples.
Source: `05-elimination.tex:184–218,383–400,784–816`. -/
structure ScheduledPhysicalStep (D E : ScheduledPreparedEndpoint source)
    (f : Space (D.n+D.k) → Space (E.n+E.k)) (s : ℕ → ℕ) (ρ : ℕ → ℝ) (N : ℕ) : Prop where
  size : D.n + D.k = E.n + E.k
  strict : StrictMono s
  point : ∀ a, f (D.anchors.point a) = E.anchors.point (s a)
  smooth : ∀ᶠ a in atTop, DifferentiableAt ℝ f (D.anchors.point a)
  cost : ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
    0 < ρ a ∧ ScheduledRecovers D E (fderiv ℝ f (D.anchors.point a)) (K * (ρ a ^ N)⁻¹)

namespace ScheduledPhysicalStep

variable {f : Space (D.n+D.k) → Space (E.n+E.k)}
  {s : ℕ → ℕ} {ρ σ : ℕ → ℝ} {N : ℕ} (X : ScheduledPhysicalStep D E f s ρ N)

include X in
theorem rescale {J : ℕ} (pos : ∀ᶠ a in atTop, 0 < σ a) (le : ∀ᶠ a in atTop, σ a ^ J ≤ ρ a) :
    ScheduledPhysicalStep D E f s σ (J*N) := by
  obtain ⟨K, hK, bound⟩ := X.cost
  refine ⟨X.size, X.strict, X.point, X.smooth, K, hK, ?_⟩
  filter_upwards [pos, le, bound] with a ha cmp cap
  refine ⟨ha, fun v hv => ?_⟩
  obtain ⟨d, held, eq, small⟩ := cap.2 v hv
  refine ⟨d, held, eq, small.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ hK.le) (norm_nonneg _))⟩
  rw [pow_mul]
  exact inv_anti₀ (pow_pos (pow_pos ha _) _) (pow_le_pow_left₀ (pow_pos ha _).le cmp _)

include X in
theorem comp {U : ScheduledPreparedEndpoint source}
    {g : Space (E.n+E.k) → Space (U.n+U.k)} {t : ℕ → ℕ} {M J : ℕ}
    (Y : ScheduledPhysicalStep E U g t σ M) (price : ∀ᶠ a in atTop, ρ a ^ J ≤ σ (s a)) :
    ScheduledPhysicalStep D U (g ∘ f) (t ∘ s) ρ (N+J*M) := by
  obtain ⟨K, hK, left⟩ := X.cost
  obtain ⟨L, hL, right⟩ := Y.cost
  have smooth := X.strict.tendsto_atTop.eventually Y.smooth
  refine ⟨X.size.trans Y.size, Y.strict.comp X.strict, fun a => ?_, ?_, K*L, mul_pos hK hL, ?_⟩
  · rw [Function.comp_apply, X.point, Y.point]
    rfl
  · filter_upwards [X.smooth, smooth] with a hf hg
    exact (show DifferentiableAt ℝ g (f (D.anchors.point a)) by rw [X.point]; exact hg).comp _ hf
  filter_upwards [X.smooth, smooth, left, X.strict.tendsto_atTop.eventually right, price]
    with a hf hg u v gap
  have atPoint : DifferentiableAt ℝ g (f (D.anchors.point a)) := by rw [X.point]; exact hg
  rw [fderiv_comp _ atPoint hf, X.point]
  have pos := u.1
  have whole := v.2.comp u.2 (by positivity)
  refine ⟨pos, fun y hy => ?_⟩
  obtain ⟨d, held, eq, small⟩ := whole y hy
  refine ⟨d, held, eq, small.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  rw [pow_add, pow_mul, mul_inv, mul_mul_mul_comm K L]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (inv_anti₀ (pow_pos (pow_pos pos _) _) (pow_le_pow_left₀ (pow_pos pos _).le gap _)) hL.le)
    (by positivity)

end ScheduledPhysicalStep

#print axioms ScheduledPhysicalStep.rescale
#print axioms ScheduledPhysicalStep.comp

end Hilbert16.CleanRoom.Route
