import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.CoupledOpenDomain
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.Separation.RateDefects
/-!
# The exact normalized terminal defect

The last multiplier is holomorphic. Its product rule multiplies each old
supported source and introduces no additional source term.
Source: 03-separation.tex:1065–1116,1226–1238.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Set Filter Hilbert16.Blueprint
open Hilbert16.Separation (pathDefect pathDefect_mul pathDefect_eq_zero_of_differentiableAt)
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The exact old source sum is multiplied by the terminal holomorphic factor in the
forward window. Source: 03-separation.tex:91–112,1065–1116,1226–1238. -/
theorem normalized_coupled_defect (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) (lf : Fin k) (a : ℝ) {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    fderiv ℝ
        (fun w => (G.packet i sign).value w * terminalNormalizer (A.test i).path lf a w)
        z Complex.I - Complex.I * fderiv ℝ
        (fun w => (G.packet i sign).value w * terminalNormalizer (A.test i).path lf a w) z 1 =
      ∑ q, ((G.packet i sign).source q).value z *
        terminalNormalizer (A.test i).path lf a z := by
  have hf : DifferentiableAt ℝ (G.packet i sign).value z :=
    ((G.packet i sign).smooth z hz hwin).differentiableAt (by norm_num)
  have hn := terminalNormalizer_analytic (P := (A.test i).path) lf a z
    (coupledDomain_subset_path (A.test i).geometry sign p hz)
  change pathDefect _ z = _
  rw [pathDefect_mul hf (hn.differentiableAt.restrictScalars ℝ),
    pathDefect_eq_zero_of_differentiableAt hn.differentiableAt, mul_zero, zero_add]
  change terminalNormalizer (A.test i).path lf a z *
    (fderiv ℝ (G.packet i sign).value z Complex.I -
      Complex.I * fderiv ℝ (G.packet i sign).value z 1) = _
  rw [(G.packet i sign).exact_defect z hz hwin, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Normalization retains the same source indices and their owning band support. -/
theorem normalized_source_support (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) (lf : Fin k) (a : ℝ) (q : Fin (G.packet i sign).sourceCount) :
    Function.support (fun z => ((G.packet i sign).source q).value z *
      terminalNormalizer (A.test i).path lf a z) ⊆
        ((A.test i).geometry.room sign ((G.packet i sign).sourceBand q)).domain := by
  intro z hz
  apply (G.packet i sign).source_in_band q
  change ((G.packet i sign).source q).value z ≠ 0
  intro hzero
  exact hz (by simp [hzero])

end Hilbert16.PackageProofs.TerminalIsolation
