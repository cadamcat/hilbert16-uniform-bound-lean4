import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.PacketTests
/-! # Uniform imaginary-height bounds on the original angular regions -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- The last free clock has speed exp(u) on its actual forward ray.
The derivative is computed from local equality before evaluation. -/
theorem FreePath.smallest_rate_eq_exp {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) {u : ℝ} (hu : P.start < u) :
    P.rate P.smallestNode u = Real.exp u := by
  have heq : P.referenceLog P.smallestNode =ᶠ[𝓝 u] Real.exp := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact P.smallest_log v hv
  simpa only [FreePath.rate, Real.deriv_exp] using heq.deriv_eq

/-- Every band's rate is at least the final free clock's speed. -/
theorem AngularGeometry.rate_ge_exp {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (band i : Fin m) {u : ℝ}
    (hu : (G.room sign band).start < u) : Real.exp u ≤ P.rate i u := by
  have hpath : P.start < u := lt_of_le_of_lt G.path_start (by rwa [G.common_start] at hu)
  have hlast : i ≤ P.smallestNode := by
    have hi := i.isLt
    have hs := P.smallest_last
    change i.val ≤ P.smallestNode.val
    omega
  rw [← P.smallest_rate_eq_exp hpath]
  rcases lt_or_eq_of_le hlast with hi | hi
  · exact (G.real_rate_order sign band i P.smallestNode u hu hi).le
  · rw [hi]

/-- A family's actual angular samples have a common vanishing height
bound, without an assumed relation among different paths or samples.
Source: 02-flags.tex:288–294,581–634; 04-calculus.tex:702–711. -/
def ControlledPacketTests.angularHeightModulus {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) : VanishingModulus where
  value := fun u => A.commonBound / Real.exp u
  nonnegative := fun u => div_nonneg A.commonBound_positive.le (Real.exp_pos u).le
  tends_zero := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using
      Real.tendsto_exp_atTop.inv_tendsto_atTop.const_mul A.commonBound

theorem ControlledPacketTests.angular_height_bound {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (band : Fin m)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign band).domain) :
    |z.im| ≤ A.angularHeightModulus.value z.re := by
  have hstart : ((A.test i).geometry.room sign band).start < z.re := hz.1
  have hrate := (A.test i).geometry.rate_ge_exp sign band band hstart
  calc
    |z.im| ≤ (A.test i).geometry.constant / (A.test i).path.rate band z.re :=
      (A.test i).geometry.angular_width sign band z hz
    _ ≤ (A.test i).geometry.constant / Real.exp z.re :=
      div_le_div_of_nonneg_left (A.test i).geometry.constant_positive.le (Real.exp_pos _) hrate
    _ ≤ A.commonBound / Real.exp z.re :=
      div_le_div_of_nonneg_right (A.geometry_bound i) (Real.exp_pos _).le

end Hilbert16.Blueprint
