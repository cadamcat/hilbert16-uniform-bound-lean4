import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BackgroundNeighborhood
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.StackClosure
import Hilbert16.CleanRoom.Store
/-! # The background bounds on every reached chart

Each calculation uses the law of slot zero at its own independent
inputs. The bound precedes the choice of a promotion or a width.
Source: `04-calculus.tex:141–158,197–231`, `05-elimination.tex:120–131`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem Endpoint.near_background_jets (X : Endpoint source) :
    NearBackgroundJets X.field X.anchors.point :=
  Background.near_jets X.field (X.history.laws 0) X.anchors

theorem Packages.formulaPacketClosure_iff_stack :
    FormulaPacketClosure source ↔ StackCalculus source.prepared :=
  ⟨fun h => h.2.2.1,fun stack =>
    Packages.formulaPacketClosure_iff.mpr ⟨stack,fun X => X.near_background_jets⟩⟩

#print axioms Endpoint.near_background_jets
#print axioms Packages.formulaPacketClosure_iff_stack

end Hilbert16.CleanRoom
