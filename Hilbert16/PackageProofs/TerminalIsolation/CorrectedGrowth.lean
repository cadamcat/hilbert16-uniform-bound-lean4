import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.GoodCoordinates
import Hilbert16.PackageProofs.TerminalIsolation.GoodCorrection
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
/-!
# Growth after the terminal multiplier and a small Cauchy correction

Actual lateral logarithmic bounds give exponential bounds for the same
normalized full value. A correction of norm at most one adds a fixed unit
in the exponent. On a safe left column the free-coordinate comparison
turns the bound into the left-barrier size.
Source: 03-separation.tex:450–481,1065–1147.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

theorem terminalCorrected_norm_le (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool) (lf : Fin k) (a K D : ℝ)
    (hK : 0 ≤ K) (hD : 0 ≤ D) {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hre : 0 ≤ (Complex.exp ((A.test i).path.freeLog z lf)).re)
    (hlog : logPlusNorm ((G.packet i sign).value z) ≤
      K * (Complex.exp ((A.test i).path.freeLog z lf)).re + D)
    (T : ℂ) (hT : ‖T‖ ≤ 1) :
    ‖terminalNormalizedFullValue G i lf a z - T‖ ≤
      Real.exp ((K + |a|) * (Complex.exp ((A.test i).path.freeLog z lf)).re + D + 1) := by
  have hvalue := InnerProxies.Construction.norm_le_exp_of_logPlusNorm_le hlog
  have hnorm : ‖terminalNormalizer (A.test i).path lf a z‖ ≤
      Real.exp (|a| * (Complex.exp ((A.test i).path.freeLog z lf)).re) := by
    simp only [terminalNormalizer, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self a) hre)
  have hprod : ‖terminalNormalizedFullValue G i lf a z‖ ≤
      Real.exp ((K + |a|) * (Complex.exp ((A.test i).path.freeLog z lf)).re + D) := by
    rw [terminalNormalizedFull_eqOn G Q i sign lf a hz, norm_mul]
    calc
      _ ≤ Real.exp (K * (Complex.exp ((A.test i).path.freeLog z lf)).re + D) *
          Real.exp (|a| * (Complex.exp ((A.test i).path.freeLog z lf)).re) :=
        mul_le_mul hvalue hnorm (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hnonneg : 0 ≤ (K + |a|) * (Complex.exp ((A.test i).path.freeLog z lf)).re + D :=
    add_nonneg (mul_nonneg (add_nonneg hK (abs_nonneg a)) hre) hD
  have hExp : Real.exp ((K + |a|) * (Complex.exp ((A.test i).path.freeLog z lf)).re + D) + 1 ≤
      Real.exp ((K + |a|) * (Complex.exp ((A.test i).path.freeLog z lf)).re + D + 1) := by
    rw [Real.exp_add ((K + |a|) * (Complex.exp ((A.test i).path.freeLog z lf)).re + D) 1]
    have h1 := Real.one_le_exp hnonneg
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  exact (norm_sub_le _ _).trans ((add_le_add hprod hT).trans hExp)

theorem terminalCorrected_left_column_bound (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool) (lf : Fin k) (a K : ℝ)
    (hK : 0 ≤ K) {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hre : 0 ≤ (Complex.exp ((A.test i).path.freeLog z lf)).re)
    (hlog : logPlusNorm ((G.packet i sign).value z) ≤
      K * (Complex.exp ((A.test i).path.freeLog z lf)).re)
    (hX : |((A.test i).path.freeLog z lf).re - (A.test i).path.referenceLog p z.re| ≤ 1)
    (hf : 0 ≤ (A.test i).path.referenceLog p z.re) (T : ℂ) (hT : ‖T‖ ≤ 1) :
    ‖terminalNormalizedFullValue G i lf a z - T‖ ≤
      Real.exp ((4 * (K + |a|) + 1) * Real.exp ((A.test i).path.referenceLog p z.re)) := by
  have hbound := terminalCorrected_norm_le G Q i sign lf a K 0 hK le_rfl hz hre
    (by simpa using hlog) T hT
  have hZ : (Complex.exp ((A.test i).path.freeLog z lf)).re ≤
      Real.exp ((A.test i).path.referenceLog p z.re + 1) := by
    calc
      _ ≤ ‖Complex.exp ((A.test i).path.freeLog z lf)‖ := Complex.re_le_norm _
      _ = Real.exp ((A.test i).path.freeLog z lf).re := Complex.norm_exp _
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hX).2])
  have hThree : Real.exp ((A.test i).path.referenceLog p z.re + 1) ≤
      3 * Real.exp ((A.test i).path.referenceLog p z.re) := by
    rw [Real.exp_add]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (Real.exp_one_lt_three).le
        (Real.exp_pos ((A.test i).path.referenceLog p z.re)).le
  have hOne := Real.one_le_exp hf
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  have hS : 0 ≤ K + |a| := add_nonneg hK (abs_nonneg a)
  nlinarith [mul_le_mul_of_nonneg_left (hZ.trans hThree) hS]

end Hilbert16.PackageProofs.TerminalIsolation
