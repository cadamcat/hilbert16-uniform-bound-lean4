import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.Targets
/-!
# Preceding fringe targets

Source: 03-separation.tex:529–534,556–574,901–907.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

def previousLevel (p : Fin m) (hp : 0 < p.val) : Fin m := ⟨p.val - 1, by omega⟩

def precedingGap (P : FreePath F) (p : Fin m) (hp : 0 < p.val) (u : ℝ) : ℝ :=
  P.referenceLog (previousLevel p hp) u - P.referenceLog p u

def precedingGapSpeed (P : FreePath F) (p : Fin m) (hp : 0 < p.val) (u : ℝ) : ℝ :=
  P.rate (previousLevel p hp) u - P.rate p u

def precedingSlope (P : FreePath F) (p : Fin m) (hp : 0 < p.val) (u : ℝ) : ℝ :=
  precedingGapSpeed P p hp u / P.rate p u

/-- The outer determination is used beyond the old selected entering join.
A more vertical collar is a subset of this preceding fringe.
Source: 03-separation.tex:529–534,901–907. -/
def precedingFringeTargets (B : CoupledProxyFamily G) (i : ι) (sign : Bool)
    (hp : 0 < p.val) : Set ℂ :=
  {z ∈ coupledDomain (B.narrowing i).geometry sign p |
    z ∈ ((A.test i).geometry.room sign (previousLevel p hp)).fringe ∧
    ((A.test i).geometry.room sign (previousLevel p hp)).good z.re +
      ((A.test i).geometry.room sign (previousLevel p hp)).collarWidth z.re < signedHeight sign z}

/-- Every requested preceding-fringe target lies in the original pure
outer piece, strictly above its entering collar. -/
theorem precedingFringeTargets_mem_outer_interior (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} (hp : 0 < p.val) {z : ℂ}
    (hz : z ∈ precedingFringeTargets B i sign hp) :
    z ∈ coupledInterior (A.test i).geometry sign p p := by
  have hnext : (previousLevel p hp).val + 1 < m := by
    dsimp only [previousLevel]
    omega
  have hindex : (⟨(previousLevel p hp).val + 1, hnext⟩ : Fin m) = p := by
    apply Fin.ext
    dsimp only [previousLevel]
    omega
  have hband := (A.test i).geometry.fringe_overlap sign (previousLevel p hp) hnext hz.2.1
  rw [hindex] at hband
  refine ⟨hband, ?_, ?_⟩
  · intro hp'
    exact hz.2.2
  · exact fun h => (lt_irrefl p h).elim

end Hilbert16.PackageProofs.SourceRatios
