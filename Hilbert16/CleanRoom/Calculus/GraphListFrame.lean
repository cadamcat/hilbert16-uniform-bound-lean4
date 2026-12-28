import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphTailSlot
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common frame of a list pulled back to an implicit graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q s : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}
  {graph : LiftedImplicitGraph S room branch} {tails : AmbientCoefficientTails S}
  {basis : OldImplicitTailBasis S} {library : OldImplicitTailLibrary S tails basis}
  {atlas : ImplicitTailAtlases library graph} {packet : ImplicitGraphPacketAtlases atlas}
  {X : Fin s → RealPacketField Tag F (n + q) (Fin.append b u)}
  {Z : Fin s → PacketCore graph.Lift F n b}

/-- Exact pullbacks share the contextual background frame and real product room.
Source: `04-calculus.tex:210–241,1068–1087`. -/
def graphListAtom (slots : ∀ i, graphSlot packet (X i) (Z i)) (base i : Fin s) :
    FrameAtom (Z base) := by
  have backgrounds :=
    (slots i).2.2.1.trans (slots base).2.2.1.symm
  have domain :=
    (slots i).2.2.2.2.2.1.trans (slots base).2.2.2.2.2.1.symm
  refine ⟨Z i, backgrounds, ?_, (slots i).2.2.2.1.trans (slots base).2.2.2.1.symm,
    (slots i).2.2.2.2.1.trans (slots base).2.2.2.2.1.symm, ?_⟩
  · funext sign j l
    rw [(Z i).background_raw_identity, (Z base).background_raw_identity, backgrounds]
  · have projects {C D : PacketCore graph.Lift F n b} (same : C.realDomain = D.realDomain) :
        C.freeDomain ⊆ D.freeDomain := by
      intro v hv
      have h : Fin.append b v ∈ C.realDomain :=
        (C.real_domain_product _).mpr ⟨by simpa using C.ordinary_contains, by simpa using hv⟩
      rw [same] at h
      simpa using ((D.real_domain_product _).mp h).2
    exact Set.Subset.antisymm (projects domain) (projects domain.symm)

/-- A joint law on the exact pulled-back atoms gives the list on their graph room.
Source: `04-calculus.tex:210–241,1068–1087`. -/
theorem graphList_listed (slots : ∀ i, graphSlot packet (X i) (Z i)) (base : Fin s)
    (joint : JointGrowth.JointLaw (Z base) (graphListAtom slots base)) :
    JointGrowth.Listed (Z base) Z :=
  JointGrowth.Listed.of_joint (graphListAtom slots base)
    (fun i => ((slots base).2.2.2.2.2.1.trans (slots i).2.2.2.2.2.1.symm).subset) joint

#print axioms graphListAtom
#print axioms graphList_listed

end Hilbert16.CleanRoom.Stage
