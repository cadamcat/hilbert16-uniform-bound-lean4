import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Atom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.PacketOfData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.LiteralLibraryExtension
import Hilbert16.OwningSymbols.FiniteRequestUnion
/-!
# Selected polynomial packets retaining their library preparation

Source: 03-separation.tex:149–204; 04-calculus.tex:245–313,407–429.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Form framePolyPacketOfData from the supplied actual data and path.
Choose the literal polynomial library extension once for this same tuple.
Its polynomial atom is definitionally this packet's atom. Retain the
core/data/path equalities, whole selected library and preparation equation. -/
/-- Assemble the actual polynomial packet and literal library witnesses
from the already selected data, retaining all their identities together.
Source: 03-separation.tex:149–204; 04-calculus.tex:245–313,407–429. -/
theorem framePolyPacketLibraryOfData_exists {C : PacketCore Tag F n b} (D : PacketData C)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (data : PacketData (framePolyCore A p))
    (supply : PacketPathSupply (framePolyCore A p) data) :
    let Q := frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound
    ∃ (P : FramePolynomialPacket A p)
      (prepare' : PacketRequest m n k b → PacketRequest m n k b)
      (refines' : ∀ R : PacketRequest m n k b, R.Refines (prepare' R))
      (L' : FrameLibraryData D Src prepare' refines' (fun o => Option.elim o P.atom W)),
      P.core = framePolyCore A p ∧ HEq P.data data ∧ HEq P.path_supply supply ∧
      (∀ R, prepare' R = OwningSymbols.unionReq (prepare R) (prepare (Q R))) ∧
      (∀ R, (prepare R).Refines (prepare' R)) := by
  obtain ⟨prepare', refines', L', hformula, hprep, _⟩ :=
    framePolyLibrary_extend_literal D Src prepare refines W L A index hindex p
  exact ⟨framePolyPacketOfData A p data supply, prepare', refines', L', rfl, HEq.rfl, HEq.rfl,
    hformula, hprep⟩

end Hilbert16.FramePolynomial
