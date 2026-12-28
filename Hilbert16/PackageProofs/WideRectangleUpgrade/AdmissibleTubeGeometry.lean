import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
import Hilbert16.PackageProofs.WideRectangleUpgrade.FreeTubeGeometry
import Hilbert16.PackageProofs.WideRectangleUpgrade.TubeGeometry
/-!
# Wide tubes for dependent and original free preceding nodes

A dependent preceding node uses its band estimates; a free preceding node
uses its actual continuation rule. One common threshold and slope cutoff
control either case, uniformly before the member and rule are selected.
Source: 03-separation.tex:959–981; 02-flags.tex:288–336.
-/

noncomputable section
namespace Hilbert16.PackageProofs.WideRectangleUpgrade
open Hilbert16.Blueprint
open Hilbert16.PackageProofs.SourceRatios
  (combineCoupledFarThreshold combineCoupledFarThreshold_ready)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}


/-- The preceding node of member `i` is dependent, or it is free and the member's
path follows its continuation rule. -/
def PrecedingTubeAdmissible (A : ControlledPacketTests F b R ι) (p : Fin m) (i : ι)
    (hp : 0 < p.val) : Prop :=
  previousLevel p hp ∉ Set.range F.freeNode ∨
    ∃ (t : Fin k) (seq : FlagSequence F) (q : ℕ) (backstep : ℝ) (tuning : Fin k → ℝ),
      F.freeNode t = previousLevel p hp ∧ FreeNodeRule seq q (A.test i).path backstep tuning t


theorem exists_preceding_tube_geometry_of_admissible (B : CoupledProxyFamily G)
    (Q : CoupledQuantitativeControl G) (base : CoupledFarThreshold G) {W ε : ℝ}
    (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (hp : 0 < p.val) (z : ℂ), PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        z ∈ B.domain i ∧
        |(B.logarithm i (previousLevel p hp) z).re -
          (A.test i).path.referenceLog (previousLevel p hp) z.re| ≤ ε ∧
        |(B.logarithm i (previousLevel p hp) z).im -
          z.im * (A.test i).path.rate (previousLevel p hp) z.re| ≤ ε ∧
        z ∈ centralCoupledTargets B i ∧
        (|z.im| = 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          W < |(B.logarithm i (previousLevel p hp) z).im|) := by
  obtain ⟨farDep, MDep, hMDep, hMDep64, hbase, hdep⟩ :=
    exists_dependent_preceding_tube_geometry B Q base hW hε hεW
  obtain ⟨farFree, MFree, _, _, _, hfree⟩ :=
    exists_preceding_free_tube_geometry_of_rule B Q farDep hW hε hεW
  let far := combineCoupledFarThreshold farDep farFree
  let M := max MDep MFree
  have hDepM : MDep ≤ M := le_max_left _ _
  have hFreeM : MFree ≤ M := le_max_right _ _
  refine ⟨far, M, hMDep.trans_le hDepM, hMDep64.trans hDepM, ?_, ?_⟩
  · intro i u hready
    exact hbase i u (combineCoupledFarThreshold_ready hready).1
  · intro i hp z hadmissible hstart hready hmargin hslope hheight
    have hboth := combineCoupledFarThreshold_ready hready
    rcases hadmissible with hdependent | ⟨t, seq, q, backstep, tuning, ht, hrule⟩
    · exact hdep i hp z hdependent hstart hboth.1 hmargin (hDepM.trans hslope) hheight
    · exact hfree i hp t seq q backstep tuning ht hrule z hstart hboth.2 hmargin
        (hFreeM.trans hslope) hheight

end Hilbert16.PackageProofs.WideRectangleUpgrade
