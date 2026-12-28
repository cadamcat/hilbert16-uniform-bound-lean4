import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The cut of a second trial

The datum plan and a selected scalar answer both specify a working
request with an earlier admission. Only these two pieces are needed
to place the marked trials.
Source: `04-calculus.tex:42–77,494–537,839–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

structure ChildCut (m k : ℕ) {n : ℕ} (b : Space n) where
  working : PacketRequest m n k b
  reserve : ℝ
  nonnegative : 0 ≤ reserve

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

def ChildCut.ofDatum (D : PacketData C) (Q : PacketRequest m n k b) : ChildCut m k b :=
  ⟨(D.plan Q).working, D.familyReserve Q, D.familyReserve_nonnegative Q⟩

abbrev ChildCut.Admits (Q : ChildCut m k b) (D : PacketData C) {ι : Type}
    (A : ControlledPacketTests F b Q.working ι) : Prop :=
  FamilyAdmittedAt D.carrier A Q.reserve

end Hilbert16.CleanRoom
