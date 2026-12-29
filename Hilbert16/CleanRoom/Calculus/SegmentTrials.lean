import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.HigherJetTargetStrips
import Hilbert16.CleanRoom.Calculus.TargetTrials
/-! # Trials on the segment between two sheets

At a point of a transition the old raw functions of the deeper band are read on the whole segment between the inner and
the outer sheet. Each condition on a trial target bounds a distance to a centre, so it holds on the segment once it
holds at both ends, with the same constants. The fibres of a comparison tube are convex, so the segment lies in the tube
once both sheets do, and the linearization controls the equation along it. Hence one family of trials runs through all
points of the segments, and its serving has one constant.
Source: `04-calculus.tex:46–77,663–709,825–855,889–925,943–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

section Segment

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The point at the parameter `t` of the segment from `x₀` to `x₁`. -/
def segmentAt (x₀ x₁ : V) (t : ℝ) : V := x₀ + t • (x₁ - x₀)

theorem segmentAt_zero (x₀ x₁ : V) : segmentAt x₀ x₁ 0 = x₀ := by
  simp only [segmentAt, zero_smul, add_zero]

/-- A bound of the distance to a centre holds on a segment when it holds at its two ends. -/
theorem norm_segmentAt_sub_le {x₀ x₁ c : V} {ρ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h₀ : ‖x₀ - c‖ ≤ ρ)
    (h₁ : ‖x₁ - c‖ ≤ ρ) : ‖segmentAt x₀ x₁ t - c‖ ≤ ρ := by
  have split : segmentAt x₀ x₁ t - c = (1 - t) • (x₀ - c) + t • (x₁ - c) := by
    simp only [segmentAt, smul_sub, sub_smul, one_smul]
    abel
  have low : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [split]
  calc ‖(1 - t) • (x₀ - c) + t • (x₁ - c)‖ ≤ ‖(1 - t) • (x₀ - c)‖ + ‖t • (x₁ - c)‖ := norm_add_le _ _
    _ = (1 - t) * ‖x₀ - c‖ + t * ‖x₁ - c‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg low, Real.norm_of_nonneg ht.1]
    _ ≤ (1 - t) * ρ + t * ρ :=
      add_le_add (mul_le_mul_of_nonneg_left h₀ low) (mul_le_mul_of_nonneg_left h₁ ht.1)
    _ = ρ := by ring

end Segment

section Targets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The targets on the segments between the targets of one target datum and a second target for each index with the
same bound. Every other datum is that of the end. Source: `04-calculus.tex:46–77,663–709,943–1004`. -/
def TargetData.segment {D : PacketCore Tag F n b} {order J : ℕ} {M E : ℝ} {N : Set (Space n)} {n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι κ : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    (T : TargetData D order J M E N A κ) (other : κ → ComplexSpace n)
    (error : ∀ a j, ‖other a j - realTaylor (J + 2) (fun t => (T.curve a t j : ℂ)) (T.point a).re (T.point a).im‖ ≤
      E * |(T.point a).im| ^ (J + 3)) :
    TargetData D order J M E N A (κ × Icc (0 : ℝ) 1) where
  member a := T.member a.1
  sign a := T.sign a.1
  band a := T.band a.1
  point a := T.point a.1
  curve a := T.curve a.1
  target a := segmentAt (T.target a.1) (other a.1) a.2
  lower a := T.lower a.1
  usable a := T.usable a.1
  upward a := T.upward a.1
  before a := T.before a.1
  after a := T.after a.1
  ray a := T.ray a.1
  smooth a := T.smooth a.1
  value a := T.value a.1
  jets a := T.jets a.1
  error a j := norm_segmentAt_sub_le a.2.2 (T.error a.1 j) (error a.1 j)
  background a := T.background a.1

end Targets

section Tube

variable {p q : ℕ}

end Tube

end Hilbert16.CleanRoom
