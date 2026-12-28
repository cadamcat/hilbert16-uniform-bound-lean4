import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.OuterPhase
import Hilbert16.PackageProofs.SourceRatios.BarrierBounds
import Hilbert16.PackageProofs.SourceRatios.OuterLeadingCutoffs
/-!
# Outer cosine bound at the actual owning band

Source: 03-separation.tex:379–433,640–712.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- At a point of its own band below that band's join, the proxy barrier is
at most the outer scale times the cosine of the outer phase, up to bounded
proxy and adjacent errors. -/
theorem proxy_barrier_le_outer_cos (B : CoupledProxyFamily G) {i : ι} {sign : Bool}
    {j : Fin m} (hjp : j ≤ p) {z : ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hband : z ∈ ((A.test i).geometry.room sign j).domain)
    (hstop : j < p → signedHeight sign z <
      ((A.test i).geometry.room sign j).good z.re + ((A.test i).geometry.room sign j).collarWidth z.re)
    (herr : (A.test i).geometry.error.value z.re ≤ 1)
    (herrB : B.error.value z.re ≤ 1) (hfp : 6 ≤ (A.test i).path.referenceLog p z.re)
    (hΔ : ∀ (j' : Fin m) (hj' : j' < p),
      z ∈ ((A.test i).geometry.room sign j').collar →
      ‖((A.test i).geometry.determination sign
          ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj') p.isLt⟩).scale p z -
        ((A.test i).geometry.determination sign j').scale p z‖ ≤ 1) :
    B.x i z ≤ Real.exp ((A.test i).path.referenceLog p z.re + 1) *
        Real.cos ((((A.test i).geometry.determination sign j).logarithm p z).im) +
      (2 + |B.sideWeight| * (m : ℝ)) := by
  have hfull : z ∈ B.domain i := ⟨sign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sign hz
  have hpos := proxy_barrier_le_pos_part B hfull herr herrB hfp
  have happrox := B.scale_approximation i p z le_rfl hfull
  rw [B.rate_on i sign p le_rfl hz] at happrox
  have hrate := packet_rate_near_own_band (G := G) hjp le_rfl hzo hband hstop zero_le_one hΔ
  set D := (A.test i).geometry.determination sign j with hD
  have hre1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans happrox)).2
  have hre2 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hrate)).2
  simp only [Complex.sub_re] at hre1 hre2
  -- the band scale's real part
  have hscale : (D.scale p z).re ≤ Real.exp ((A.test i).path.referenceLog p z.re + 1) *
      Real.cos ((D.logarithm p z).im) := by
    have hcosnn : 0 ≤ Real.cos ((D.logarithm p z).im) := by
      have hpos := Hilbert16.PackageProofs.HolomorphicProxies.scale_re_pos_on_band (A.test i).geometry hjp hband
      have heq : (D.scale p z).re = Real.exp (D.logarithm p z).re * Real.cos ((D.logarithm p z).im) := by
        simp [BandDetermination.scale, Complex.exp_re]
      rw [heq] at hpos
      exact (pos_of_mul_pos_right hpos (Real.exp_pos _).le).le
    have hreal := (abs_le.mp ((A.test i).geometry.angular_real sign j p z hjp hband)).2
    have heq : (D.scale p z).re = Real.exp (D.logarithm p z).re * Real.cos ((D.logarithm p z).im) := by
      simp [BandDetermination.scale, Complex.exp_re]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hcosnn
  have hcosnn : 0 ≤ Real.exp ((A.test i).path.referenceLog p z.re + 1) *
      Real.cos ((D.logarithm p z).im) := by
    have := Hilbert16.PackageProofs.HolomorphicProxies.scale_re_pos_on_band (A.test i).geometry hjp hband
    linarith
  have hmax : max (B.scale i p z).re 0 ≤ Real.exp ((A.test i).path.referenceLog p z.re + 1) *
      Real.cos ((D.logarithm p z).im) + 1 + B.error.value z.re := by
    have := B.error.nonnegative z.re
    apply max_le <;> linarith
  have hW : |B.sideWeight| * (m : ℝ) * B.error.value z.re ≤ |B.sideWeight| * (m : ℝ) :=
    mul_le_of_le_one_right (by positivity) herrB
  linarith

end Hilbert16.PackageProofs.SourceRatios
