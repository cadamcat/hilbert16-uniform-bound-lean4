import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.TerminalCoordinate
/-!
# Holomorphic normalization at the terminal coordinate

One multiplier serves both sides and every old band. It preserves the
smooth coupled value and its overlap on the original domains.
Source: 03-separation.tex:106–112,1065–1147,1226–1238.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The actual last-coordinate multiplier on the original path. -/
def terminalNormalizer (P : FreePath F) (lf : Fin k) (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((a : ℂ) * Complex.exp (P.freeLog z lf))

/-- The multiplier is holomorphic on the whole path domain. -/
theorem terminalNormalizer_analytic (lf : Fin k) (a : ℝ) :
    AnalyticOnNhd ℂ (terminalNormalizer P lf a) P.domain := by
  intro z hz
  exact analyticAt_cexp.comp (analyticAt_const.mul
    (analyticAt_cexp.comp (analyticAt_pi_iff.mp (P.freeLog_analytic z hz) lf)))

/-- The same holomorphic multiplier is smooth as a real function. -/
theorem terminalNormalizer_smooth (lf : Fin k) (a : ℝ) :
    ContDiffOn ℝ 1 (terminalNormalizer P lf a) P.domain :=
  AnalyticOnNhd.contDiffOn_of_completeSpace (n := (1 : ℕ∞))
    (AnalyticOnNhd.restrictScalars (𝕜 := ℝ) (terminalNormalizer_analytic lf a))

/-- The band normalization uses the actual free multiplier. -/
theorem terminalNormalizer_eq_band (geometry : AngularGeometry P)
    {p : Fin m} {lf : Fin k} (hlf : F.freeNode lf = p) (a : ℝ)
    (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) :
    terminalNormalizer P lf a z =
      Complex.exp ((a : ℂ) * (geometry.determination sign j).scale p z) := by
  rw [terminal_scale_eq_free geometry hlf sign j hz]
  rfl

/-- Every point of the coupled domain lies on the original path domain. -/
theorem coupledDomain_subset_path (geometry : AngularGeometry P) (sign : Bool) (p : Fin m) :
    coupledDomain geometry sign p ⊆ P.domain := by
  rintro z ⟨j, _, hz, _⟩
  exact geometry.path_domain sign j hz

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}

/-- Multiplication preserves smoothness at every window point of the
original coupled domain. -/
theorem normalized_coupled_smooth (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) (lf : Fin k) (a : ℝ) :
    ∀ z ∈ coupledDomain (A.test i).geometry sign p,
      (A.test i).InWindow G.bounds.threshold z.re →
      ContDiffAt ℝ 1
        (fun z => (G.packet i sign).value z * terminalNormalizer (A.test i).path lf a z) z :=
  fun z hz hwin => ((G.packet i sign).smooth z hz hwin).mul
    ((terminalNormalizer_smooth lf a).contDiffAt
      ((A.test i).path.domain_open.mem_nhds
        (coupledDomain_subset_path (A.test i).geometry sign p hz)))

/-- Both normalized lateral values agree on their actual common domain. -/
theorem normalized_coupled_overlap (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (lf : Fin k) (a : ℝ) :
    Set.EqOn
      (fun z => (G.packet i true).value z * terminalNormalizer (A.test i).path lf a z)
      (fun z => (G.packet i false).value z * terminalNormalizer (A.test i).path lf a z)
      (coupledDomain (A.test i).geometry true p ∩
        coupledDomain (A.test i).geometry false p) := by
  intro z hz
  exact congrArg (fun v => v * terminalNormalizer (A.test i).path lf a z)
    (Q.value_overlap i hz)

end Hilbert16.PackageProofs.TerminalIsolation
