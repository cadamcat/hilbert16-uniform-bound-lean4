import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.BackgroundClosure
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawInvariant
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.RawSelections
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RawStorage
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawLiveFormation
/-! # Formula and graph closure on a jointly estimated stack -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StackCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open JointGrowth (ListedJoint)

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  (root : RootCertificate P A)

/-- The nonpolynomial producers, the angular datum on the selected result, and the
ordinary moves and square computations. Source: `04-calculus.tex:185–241,356–402,494–605,1068–1137`. -/
structure OtherCases : Prop where
  localFormation : ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core},
    RawStack root Y B → PacketFormula.OtherFormation Y B
  angular : ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
    (H : RawStack root Y B) (f : PacketFormula (d + 1) N M K),
    Stage.wellFormed Y B f →
    ∀ ok : (H.packet f).isSome, ((H.packet f).get ok).Positive →
      AngularDatumLaw ((H.packet f).get ok).core
  ordinary : ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
    (H : RawStack root Y B), H.Ordinary
  solve : ∀ {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {r : Space q}
    {Y : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c r)}
    {B : PacketRegimeWitness (Y 0).core} (H : RawStack root Y B), H.Systems

variable {root}

/-- The formula interpreter keeps the law of the list on its current room, which gives the joint law.
Its selected result drives both ordinary limits and storage. -/
theorem closure (joint : ListedJoint)
    (other : OtherCases root.prepared) : Packages.FormulaPacketClosure root := by
  apply Packages.formulaPacketClosure_iff_stack.mpr
  constructor
  · intro Tag M K l d G c Y B H
    refine ⟨⟨H.common_order, H.ready.2.1, H.ready.2.2.1, H.ready.2.2.2, ?_⟩, other.ordinary H⟩
    intro f wf
    have ok : (H.packet f).isSome := PacketFormula.formation joint (other.localFormation H) H.ready f wf
    refine ⟨ok, H.packet_result f (Option.some_get ok).symm, ?_, H.storage f ok⟩
    intro pos
    exact ⟨H.formula_limit f ok pos, other.angular H f wf ok pos⟩
  · intro Tag M K l d q G c r Y B
    exact ⟨other.solve, fun H idx reg ok _ fs formed => H.carried_regime idx reg ok fs formed⟩

#print axioms closure

end Hilbert16.CleanRoom.StackCases
