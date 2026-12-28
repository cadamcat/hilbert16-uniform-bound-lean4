import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstGlue
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstLateralOverlap
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstOpenDomain
import Hilbert16.Separation.RootLogarithms
/-!
# Original geometric controls for the first coupled family

The same ready bounds pass the working anchors and all original room
starts. The literal interpolation then supplies openness and agreement
of the actual lateral values, rates and central logarithms.
Source: 03-separation.tex:91–112,270–294,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}

/-- The actual first-child family carries its original far threshold and
all geometric overlap controls without an inner-proxy hypothesis. -/
theorem probe_first_family_geometry
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (p : Fin m) (hp : p.val = 1) (hroot : C.firstBand ≤ p) (ell : Space m)
    (G : CoupledFamily S.family S.evaluation p ell)
    (aligned : ∀ i z, z ∈ coupledDomain (S.family.test i).geometry true p ∩
        coupledDomain (S.family.test i).geometry false p →
      ((G.packet i true).piece C.firstBand hroot).jet [] z =
        ((G.packet i false).piece C.firstBand hroot).jet [] z)
    (hready : ∀ i u, G.bounds.threshold.Ready (S.family.test i).path u →
      (S.family.test i).workingAnchor ≤ u)
    (w : ℕ → Bool → ℝ → ℝ)
    (hpos : ∀ i sign u, ((S.family.test i).geometry.room sign C.firstBand).start < u →
      0 < w i sign u)
    (hvalue : ∀ i sign, (G.packet i sign).value =
      probeFirstGlue ((S.family.test i).geometry.room sign C.firstBand) (w i sign)
        (((G.packet i sign).piece C.firstBand hroot).jet [])
        (((G.packet i sign).piece p le_rfl).jet []))
    (hrate : ∀ i sign l, (G.packet i sign).rate l =
      probeFirstGlue ((S.family.test i).geometry.room sign C.firstBand) (w i sign)
        (((S.family.test i).geometry.determination sign C.firstBand).scale l)
        (((S.family.test i).geometry.determination sign p).scale l)) :
    ∃ far : CoupledFarThreshold G,
      far.threshold = G.bounds.threshold ∧
      (∀ i sign, IsOpen (coupledDomain (S.family.test i).geometry sign p)) ∧
      (∀ i, EqOn (G.packet i true).value (G.packet i false).value
        (coupledDomain (S.family.test i).geometry true p ∩
          coupledDomain (S.family.test i).geometry false p)) ∧
      (∀ i l, EqOn ((G.packet i true).rate l) ((G.packet i false).rate l)
        (coupledDomain (S.family.test i).geometry true p ∩
          coupledDomain (S.family.test i).geometry false p)) ∧
      ∀ i l, EqOn (((S.family.test i).geometry.determination true C.firstBand).logarithm l)
        (((S.family.test i).geometry.determination false C.firstBand).logarithm l)
        (((S.family.test i).geometry.room true C.firstBand).domain ∩
          ((S.family.test i).geometry.room false C.firstBand).domain) := by
  let far : CoupledFarThreshold G := {
    threshold := G.bounds.threshold
    expressions := G.bounds.threshold_expressions
    packet_ready := fun _ _ hu => hu }
  refine ⟨far, rfl, ?_, ?_, ?_, ?_⟩
  · exact fun i sign => probe_first_domain_isOpen
      (S.family.test i).geometry sign C.firstBand p C.firstBand_zero hp
  · intro i z hz
    rw [hvalue i true, hvalue i false]
    exact probe_first_glue_value_overlap (S.evaluation i) p hp hroot ell
      (fun sign => (G.packet i sign).piece) (aligned i) (w i) (hpos i) hz
  · intro i l z hz
    rw [hrate i true l, hrate i false l]
    exact probe_first_glue_rate_overlap (S.evaluation i) p hp (w i) (hpos i) l hz
  · intro i l z hz
    exact Hilbert16.Separation.root_logarithms_eq (S.evaluation i) hz.1 hz.2 l

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
