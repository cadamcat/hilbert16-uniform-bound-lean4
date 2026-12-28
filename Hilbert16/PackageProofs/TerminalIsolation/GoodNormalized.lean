import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodSlab
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedDefect
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.RateDefects
/-!
# Actual normalized values on the terminal good domain

The closure of a cut good domain lies inside the original open coupled
union. The actual glued value therefore retains smoothness, continuity,
local lateral readings and its finite normalized source defect there.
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

def terminalNormalizedFullValue (G : CoupledFamily A E p ell) (i : ι)
    (lf : Fin k) (a : ℝ) (z : ℂ) : ℂ :=
  Hilbert16.Separation.fullCoupledValue G i z * terminalNormalizer (A.test i).path lf a z

theorem terminalNormalizedFull_eqOn (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool) (lf : Fin k) (a : ℝ) :
    EqOn (terminalNormalizedFullValue G i lf a)
      (fun z => (G.packet i sign).value z * terminalNormalizer (A.test i).path lf a z)
      (coupledDomain (A.test i).geometry sign p) := by
  intro z hz
  exact congrArg (fun v => v * terminalNormalizer (A.test i).path lf a z)
    (Hilbert16.Separation.fullCoupledValue_eqOn Q i sign hz)

theorem terminalNormalizedFull_smooth (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (lf : Fin k) (a : ℝ) :
    ∀ z ∈ fullCoupledDomain (A.test i).geometry p,
      (A.test i).InWindow G.bounds.threshold z.re →
        ContDiffAt ℝ 1 (terminalNormalizedFullValue G i lf a) z := by
  intro z hz hwin
  refine (Hilbert16.Separation.contDiffOn_fullCoupledValue Q i z hz hwin).mul
    ((terminalNormalizer_smooth lf a).contDiffAt ((A.test i).path.domain_open.mem_nhds ?_))
  obtain ⟨sign, hsign⟩ := hz
  exact coupledDomain_subset_path (A.test i).geometry sign p hsign

/-- The same actual normalized function is continuous on the entire slab
closure and smooth in its interior. -/
theorem terminalGoodSlab_normalized_regular (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (lf : Fin k) (a : ℝ)
    {left : ℝ} (hleft : (A.test i).geometry.commonStart < left)
    (hwin : ∀ u, left ≤ u → (A.test i).InWindow G.bounds.threshold u) :
    ContinuousOn (terminalNormalizedFullValue G i lf a)
        (closure (terminalGoodSlab (A.test i).geometry p left)) ∧
      ContDiffOn ℝ 1 (terminalNormalizedFullValue G i lf a)
        (terminalGoodSlab (A.test i).geometry p left) := by
  have hs : ∀ z ∈ closure (terminalGoodSlab (A.test i).geometry p left),
      ContDiffAt ℝ 1 (terminalNormalizedFullValue G i lf a) z := by
    intro z hz
    have hc := terminalGoodSlab_closure_coverage (A.test i).geometry p hleft hz
    exact terminalNormalizedFull_smooth G Q i lf a z hc.2.2.2.2 (hwin _ hc.1)
  exact ⟨fun z hz => (hs z hz).continuousAt.continuousWithinAt,
    fun z hz => (hs z (subset_closure hz)).contDiffWithinAt⟩

/-- Local equality on an original open lateral domain transports the exact
normalized source sum to the glued function. -/
theorem terminalNormalizedFull_defect (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool) (lf : Fin k) (a : ℝ)
    {z : ℂ} (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hready : (A.test i).InWindow G.bounds.threshold z.re) :
    Hilbert16.Separation.pathDefect (terminalNormalizedFullValue G i lf a) z =
      ∑ q, ((G.packet i sign).source q).value z *
        terminalNormalizer (A.test i).path lf a z := by
  have heq : terminalNormalizedFullValue G i lf a =ᶠ[𝓝 z]
      (fun w => (G.packet i sign).value w * terminalNormalizer (A.test i).path lf a w) := by
    filter_upwards [(Q.domains_open i sign).mem_nhds hz] with w hw
    exact terminalNormalizedFull_eqOn G Q i sign lf a hw
  unfold Hilbert16.Separation.pathDefect
  rw [heq.fderiv_eq]
  exact normalized_coupled_defect G i sign lf a hz hready

end Hilbert16.PackageProofs.TerminalIsolation
