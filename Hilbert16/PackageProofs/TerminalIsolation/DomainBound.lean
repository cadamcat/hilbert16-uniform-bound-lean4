import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.DomainDecomposition
import Hilbert16.PackageProofs.TerminalIsolation.GoodDomain
import Hilbert16.PackageProofs.TerminalIsolation.GoodNormalized
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Domains
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Rooms
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
/-!
# Boundedness on the full terminal domain

Narrowing preserves both good contours. The actual lateral normalized
value is bounded by its collar estimate or by the bound for the same
normalized full function on the inner good domain.
Source: 03-separation.tex:450–481,1065–1147.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

theorem terminalGoodDomain_narrow_eq {P : FreePath F}
    (geometry : AngularGeometry P) (p : Fin m) (last : p.val + 1 = m) :
    terminalGoodDomain (terminalNarrowing geometry p last).geometry p =
      terminalGoodDomain geometry p := by
  ext z
  change (geometry.commonStart < z.re ∧ ∀ sign,
    signedHeight sign z < (terminalNarrowRoom geometry p sign p).good z.re) ↔ _
  simp only [terminalNarrowRoom_good, terminalGoodDomain, mem_setOf_eq]

variable {Tag : Type} {n : ℕ} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

theorem terminal_normalized_domain_bound (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (lf : Fin k) (a : ℝ)
    (last : p.val + 1 = m) (constant left : ℝ)
    (hcollar : ∀ sign z,
      z ∈ (((terminalNarrowing (A.test i).geometry p last).geometry).room sign p).collar →
      left < z.re →
      ‖(G.packet i sign).value z * terminalNormalizer (A.test i).path lf a z‖ ≤ constant)
    (hinner : ∀ z ∈ terminalGoodDomain (A.test i).geometry p, left < z.re →
      ‖terminalNormalizedFullValue G i lf a z‖ ≤ constant) :
    ∀ sign z,
      z ∈ coupledDomain (terminalNarrowing (A.test i).geometry p last).geometry sign p ∩
        {w | signedHeight sign w <
          (((terminalNarrowing (A.test i).geometry p last).geometry).room sign p).good w.re +
          (((terminalNarrowing (A.test i).geometry p last).geometry).room sign p).collarWidth w.re} →
      left < z.re →
      ‖(G.packet i sign).value z * terminalNormalizer (A.test i).path lf a z‖ ≤ constant := by
  intro sign z hz hleft
  by_cases hcol : z ∈ (((terminalNarrowing (A.test i).geometry p last).geometry).room sign p).collar
  · exact hcollar sign z hcol hleft
  · have hgood := terminal_noncollar_mem_goodDomain
      (terminalNarrowing (A.test i).geometry p last).geometry p hz hcol
    rw [terminalGoodDomain_narrow_eq] at hgood
    have hcoupled : z ∈ coupledDomain (A.test i).geometry sign p :=
      (terminalNarrowing (A.test i).geometry p last).coupled_subset sign hz.1
    have hbound := hinner z hgood hleft
    rw [terminalNormalizedFull_eqOn G Q i sign lf a hcoupled] at hbound
    exact hbound

end Hilbert16.PackageProofs.TerminalIsolation
