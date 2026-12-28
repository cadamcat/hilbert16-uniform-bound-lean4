import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionBounds
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionResponse
/-! # Restricted requests with named requirements of their own

A restricted request keeps every demand and control of the pulled-back request, with a list of named
ordinary requirements of its own. Tests and families read no named requirement, so a test of a
restricted request is a test of the pulled-back request, and it is pushed to the old request on the
zero section in the same way.
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–57,1089–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.OrdinaryProducers

variable {m n k : ℕ} {F : FlagSignature m k}

/-- The pulled-back request with given named requirements. -/
def sectionRequest (W : PacketRequest m (n + 1) k (0 : Space (n + 1))) (reqs : List (Set (ComplexSpace n))) :
    PacketRequest m n k (0 : Space n) :=
  { pullbackPacketRequest W with ordinaryDomainRequirements := reqs }

theorem sectionRequest_pullback (W : PacketRequest m (n + 1) k (0 : Space (n + 1))) :
    sectionRequest W ((pullbackPacketRequest W).ordinaryDomainRequirements) = pullbackPacketRequest W := rfl

variable {W : PacketRequest m (n + 1) k (0 : Space (n + 1))} {reqs : List (Set (ComplexSpace n))}

/-- A test of a restricted request as a test of the pulled-back request. -/
def _root_.Hilbert16.Blueprint.PacketTest.unrequire (T : PacketTest F n (0 : Space n) (sectionRequest W reqs)) :
    PacketTest F n (0 : Space n) (pullbackPacketRequest W) :=
  { T with }

/-- The push of a test of a restricted request to the old request. -/
abbrev sectionTest (T : PacketTest F n (0 : Space n) (sectionRequest W reqs)) :
    PacketTest F (n + 1) (0 : Space (n + 1)) W :=
  sectionPacketTest T.unrequire

/-- A family of a restricted request as a family of the pulled-back request. -/
def _root_.Hilbert16.Blueprint.ControlledPacketTests.unrequire {ι : Type} (A : ControlledPacketTests F (0 : Space n) (sectionRequest W reqs) ι) :
    ControlledPacketTests F (0 : Space n) (pullbackPacketRequest W) ι :=
  { A with test := fun i => (A.test i).unrequire }

/-- The push of a family of a restricted request. -/
abbrev pushFamily {ι : Type} (A : ControlledPacketTests F (0 : Space n) (sectionRequest W reqs) ι) :
    ControlledPacketTests F (0 : Space (n + 1)) W ι :=
  pushControlledTests A.unrequire

theorem pushFamily_test {ι : Type} (A : ControlledPacketTests F (0 : Space n) (sectionRequest W reqs) ι) (i : ι) :
    (pushFamily A).test i = sectionTest (A.test i) := rfl

theorem sectionTest_input (T : PacketTest F n (0 : Space n) (sectionRequest W reqs)) :
    (sectionTest T).input = fun z => complexZeroSection n k (T.input z) :=
  funext (sectionPacketTest_input T.unrequire)

end Hilbert16.CleanRoom
