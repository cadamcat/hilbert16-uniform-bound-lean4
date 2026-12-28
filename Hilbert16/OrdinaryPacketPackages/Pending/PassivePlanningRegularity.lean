import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.PlanningRooms
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveRoomFacts
/-! # Regularity of monotone passive planning sets -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/-- The fixed doubling about the germ, written as a self-map of the old complex
ordinary coordinates. It fixes the germ and is affine, hence continuous, and it
carries convex sets to convex sets. -/
private def passivePlanningDilation {n : ℕ} (b : Space n) (t : ComplexSpace n) :
    ComplexSpace n :=
  fun i => (b i : ℂ) + 2 * (t i - (b i : ℂ))

private theorem passivePlanningDilation_continuous {n : ℕ} (b : Space n) :
    Continuous (passivePlanningDilation b) := by
  apply continuous_pi
  intro i
  simp only [passivePlanningDilation]
  exact continuous_const.add
    (continuous_const.mul ((continuous_apply i).sub continuous_const))

private theorem passivePlanningDilation_germ {n : ℕ} (b : Space n) :
    passivePlanningDilation b (fun i => (b i : ℂ)) = fun i => (b i : ℂ) := by
  funext i
  simp [passivePlanningDilation]

private theorem passivePlanningDilation_affine {n : ℕ} (b : Space n)
    (x y : ComplexSpace n) {a c : ℝ} (hac : a + c = 1) :
    passivePlanningDilation b (a • x + c • y) =
      a • passivePlanningDilation b x + c • passivePlanningDilation b y := by
  have hac' : (a : ℂ) + (c : ℂ) = 1 := by
    rw [← Complex.ofReal_add, hac, Complex.ofReal_one]
  funext i
  simp only [passivePlanningDilation, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  linear_combination (b i : ℂ) * hac'

private theorem passivePlanningDilation_convex_preimage {n : ℕ} (b : Space n)
    {S : Set (ComplexSpace n)} (hS : Convex ℝ S) :
    Convex ℝ (passivePlanningDilation b ⁻¹' S) := by
  intro x hx y hy a c ha hc hac
  change passivePlanningDilation b (a • x + c • y) ∈ S
  rw [passivePlanningDilation_affine b x y hac]
  exact hS hx hy ha hc hac

/-- The old tube-room facts already give the slice's openness, convexity and
germ. Pull these back by the invertible affine dilation about that same germ.
No comparison of slack certificates is needed.
Source: 04-calculus.tex:34–77,1089–1144. -/
theorem passivePlanning_regularity {n q : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) : PassivePlanningRegularity r O := by
  have hF := (passiveRoomFacts r O).1
  have hopenL : IsOpen (passivePlanningLarger r O) := by
    change IsOpen (passivePushSmaller r O)
    exact hF.1
  have hconvL : Convex ℝ (passivePlanningLarger r O) := by
    change Convex ℝ (passivePushSmaller r O)
    exact hF.2.2.1
  have hgermL : (fun i => (b i : ℂ)) ∈ passivePlanningLarger r O := by
    change (fun i => (b i : ℂ)) ∈ passivePushSmaller r O
    exact hF.2.2.2.2.1
  refine ⟨?_, hopenL, ?_, hconvL, ?_⟩
  · change IsOpen (passivePlanningDilation b ⁻¹' passivePlanningLarger r O)
    exact hopenL.preimage (passivePlanningDilation_continuous b)
  · change Convex ℝ (passivePlanningDilation b ⁻¹' passivePlanningLarger r O)
    exact passivePlanningDilation_convex_preimage b hconvL
  · change passivePlanningDilation b (fun i => (b i : ℂ)) ∈ passivePlanningLarger r O
    rw [passivePlanningDilation_germ b]
    exact hgermL

end Hilbert16.OrdinaryPacketPackages
