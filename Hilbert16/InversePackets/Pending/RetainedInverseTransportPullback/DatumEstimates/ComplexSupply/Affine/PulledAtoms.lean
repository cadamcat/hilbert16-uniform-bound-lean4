import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Coherence
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Sources
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-! # Atom germs between the actual affine source evaluations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.AffineSupply

open Set Filter Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
  (b c : Space n) (L : Space n ≃L[ℝ] Space n) {C : PacketCore Tag F n b}

/-- A representative of an atom pulled from a full source evaluation is a
representative of that same source atom at the affine image point.
Source: 04-calculus.tex:185–241. -/
def oldPullAtomRepresentative {W : PacketRequest m n k b} {T : PacketTest F n b W}
    (E : PacketEvaluation C T) (a : PacketAtom (affineCore b c L C))
    {x y : ComplexSpace (n + k)}
    (r : RepresentativeAt a.function (a.evaluation (pullEvaluation b c L E)).lift x)
    (hy : complexAffinePacketInput k b c L x = y) :
    RepresentativeAt (oldAtom b c L a).function ((oldAtom b c L a).evaluation E).lift y := by
  cases a <;> exact oldRepresentativeAt b c L r hy

/-- Germ identity between two actual full source evaluations is carried
along the affine input map using their retained representatives.
Source: 04-calculus.tex:185–241,715–745. -/
theorem germ_of_pull_pull {W W' : PacketRequest m n k b}
    {T : PacketTest F n b W} {U : PacketTest F n b W'}
    (E : PacketEvaluation C T) (E' : PacketEvaluation C U)
    (a : PacketAtom (affineCore b c L C)) {x x' y y' : ComplexSpace (n + k)}
    (hy : complexAffinePacketInput k b c L x = y)
    (hy' : complexAffinePacketInput k b c L x' = y')
    (r : RepresentativeAt a.function (a.evaluation (pullEvaluation b c L E)).lift x)
    (r' : RepresentativeAt a.function (a.evaluation (pullEvaluation b c L E')).lift x')
    (h : (oldAtom b c L a).function.value (oldPullAtomRepresentative b c L E a r hy).representative
      =ᶠ[𝓝 y] (oldAtom b c L a).function.value
        (oldPullAtomRepresentative b c L E' a r' hy').representative) :
    a.function.value r.representative =ᶠ[𝓝 x] a.function.value r'.representative := by
  subst hy hy'
  cases a <;> exact h.comp_tendsto ((continuous_complexAffinePacketInput b c L).tendsto x)

end Hilbert16.InversePackets.DatumEstimates.AffineSupply
