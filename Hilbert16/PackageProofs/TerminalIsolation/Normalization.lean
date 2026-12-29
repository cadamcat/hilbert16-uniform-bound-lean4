import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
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

end Hilbert16.PackageProofs.TerminalIsolation
