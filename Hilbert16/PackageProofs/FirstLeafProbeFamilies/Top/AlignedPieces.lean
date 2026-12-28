import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.RootTargets.RootPacket
import Hilbert16.Separation.RootLogarithms
/-!
# Common extensions of the requested pieces at an adjacent join

Source: 03-separation.tex:91–147,270–294.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {p : Fin m}

/-- Completing the lateral pieces by their common first-band value preserves the two
jets used at every admitted join. Source: 03-separation.tex:91–147,270–294. -/
theorem probe_aligned_join {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : UniformPacketBounds A E)
    (ell : Space m) (q : ι)
    (piece : ∀ sign (j : Fin m), j ≤ p → FormulaEvaluation (E q) (coupledFormula sign j p ell)
      (((A.test q).geometry.room sign j).domain ∩ (E q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (raw : ∀ sign j, j ≤ p → (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (sign : Bool) (j j' : Fin m) (hj : j ≤ p) (hj' : j' ≤ p) (hstep : j'.val = j.val + 1)
    {z : ℂ} (hz : z ∈ ((A.test q).geometry.room sign j).collar)
    (hw : (A.test q).InWindow B.threshold z.re) :
    (rootAlignedPieces (E q) ell piece sign j hj).jet [] z -
        (rootAlignedPieces (E q) ell piece sign j' hj').jet [] z =
      (piece sign j hj).jet [] z - (piece sign j' hj').jet [] z := by
  have hm := probe_join_membership B ell q sign j j' hstep (raw sign j hj) (raw sign j' hj') hz hw
  exact congrArg₂ (· - ·)
    (completedEvaluation_jet_of_mem (piece sign j hj) _ hm.1 [])
    (completedEvaluation_jet_of_mem (piece sign j' hj') _ hm.2 [])

/-- On the common central room the first-band factors read the same logarithms.
Source: 03-separation.tex:114–120,270–277. -/
theorem probe_aligned_root {T : PacketTest F n b R} (E : PacketEvaluation C T) (ell : Space m)
    (piece : ∀ sign (j : Fin m), j ≤ p → FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hroot : C.firstBand ≤ p) {z : ℂ} (ht : z ∈ (T.geometry.room true C.firstBand).domain)
    (hf : z ∈ (T.geometry.room false C.firstBand).domain) :
    (rootAlignedPieces E ell piece true C.firstBand hroot).jet [] z =
      (rootAlignedPieces E ell piece false C.firstBand hroot).jet [] z := by
  rw [rootAlignedPieces_root_jet E ell piece true hroot ht,
    rootAlignedPieces_root_jet E ell piece false hroot hf]
  have hs : ∀ l, (T.geometry.determination true C.firstBand).scale l z =
      (T.geometry.determination false C.firstBand).scale l z :=
    fun l => congrArg Complex.exp (Hilbert16.Separation.root_logarithms_eq E ht hf l)
  simp only [rootCouplingFactor, hs]

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
