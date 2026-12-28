import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.Pending.AngularControlsSameGeometry
import Hilbert16.Blueprint.Pending.AngularControlsSingleScale
import Hilbert16.Blueprint.Systems
/-! # Choosing common angular controls for transported packet families -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {n n' : ℕ} {b : Space n} {b' : Space n'}
  {R : PacketRequest m n k b} {R' : PacketRequest m n' k b'} {ι : Type}

/-- Copy angular controls along exact path and geometry equality.
Source: 02-flags.tex:793–805,824–834; 04-calculus.tex:46–70. -/
def sameGeometryAngularControls
    (tests : ι → PacketTest F n b R) (tests' : ι → PacketTest F n' b' R')
    (control : PacketFamilyAngularControls tests)
    (path : ∀ i, (tests' i).path = (tests i).path)
    (geometry : ∀ i, HEq (tests' i).geometry (tests i).geometry) :
    PacketFamilyAngularControls tests' :=
  Classical.choice (angularControls_sameGeometry tests tests' control path geometry)

/-- Restrict bands, retaining a given common logarithmic exponent bound.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def domainRestrictionAngularControls
    (tests : ι → PacketTest F n b R) (tests' : ι → PacketTest F n' b' R')
    (control : PacketFamilyAngularControls tests)
    (path : ∀ i, (tests' i).path = (tests i).path)
    (domains : ∀ i sign j, ((tests' i).geometry.room sign j).domain ⊆
      ((tests i).geometry.room sign j).domain)
    (power : ℕ) (power_bound : ∀ i, (tests' i).geometry.polylogPower ≤ power)
    (buffer : ℕ) (buffer_bound : ∀ i, (tests' i).geometry.bufferPower ≤ buffer) :
    PacketFamilyAngularControls tests' :=
  Classical.choice (angularControls_domainRestriction tests tests' control path domains power power_bound buffer buffer_bound)

/-- A one-scale family's positive entering-band floor is vacuous.
Source: 02-flags.tex:793–805,824–834; 04-calculus.tex:46–70. -/
def singleScaleAngularControls {n : ℕ} {b : Space n}
    {R : PacketRequest 1 n 1 b} {ι : Type}
    (tests : ι → PacketTest singleFreeSignature n b R)
    (power : ℕ) (power_bound : ∀ i, (tests i).geometry.polylogPower ≤ power)
    (buffer : ℕ) (buffer_bound : ∀ i, (tests i).geometry.bufferPower ≤ buffer) :
    PacketFamilyAngularControls tests :=
  Classical.choice (angularControls_singleScale tests power power_bound buffer buffer_bound)


end Hilbert16.Blueprint
