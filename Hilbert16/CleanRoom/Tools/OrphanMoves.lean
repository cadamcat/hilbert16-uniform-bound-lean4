import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PassivePull
import Hilbert16.CleanRoom.RawInvariant
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionPull
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawAffineCalculate
import Hilbert16.CleanRoom.Tools.JointLawAffineOpen
import Hilbert16.CleanRoom.Tools.JointLawLiveFormation
import Hilbert16.CleanRoom.Tools.StackGraphCases
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OrdinaryPacketPackages.Passive.Core
/-! # The ordinary moves of a finite raw stack

An ordinary move is an affine change, a passive extension or a zero section. Each one
operates on every old raw expression of the list, including those of negative order, and
only the context must be positive. The affine change keeps the record of the list by the
law of a list under an affine change. For the passive extension and the zero section the
pulled-back cores, their common room, their compatibility and the positivity of the context
are already in place, so each of them needs only the record of the pulled-back list.
Source: `04-calculus.tex:95–109,185–241,1068–1105,1121–1133`;
`05-elimination.tex:35–58,723–748`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StackCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.OrdinaryPacketPackages Hilbert16.OrdinaryProducers
open scoped Topology

/-- A passive extension keeps the record of a list with a positive context.
Source: `04-calculus.tex:95–109,223–241,1121–1133`. -/
def PassiveListedLaw : Prop :=
  ∀ {Tag : Type} {m n k d q : ℕ} {F : FlagSignature m k} {b : Space n}
    (Y : Fin (d + 1) → RealPacketField Tag F n b) (ready : Stage.RawReady Y) (r : Space q),
    JointGrowth.Recorded (passiveCore (prepare (Y 0) (ready.1.complex 0)) q r)
      (fun i => passiveCore (prepare (Y i) (ready.1.complex i)) q r)

/-- The ordinary zero section, with the visible cutoff in the retained variables, keeps the record
of a list with a positive context.
Source: `04-calculus.tex:95–122,223–241,1089–1105`; `05-elimination.tex:723–748`. -/
def SectionListedLaw : Prop :=
  ∀ {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k}
    (Y : Fin (d + 1) → RealPacketField Tag F (n + 1) 0) (_ : Stage.RawReady Y),
    JointGrowth.Recorded (sectionCore (k := k) (Y 0).core) (fun i => sectionCore (k := k) (Y i).core)

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Every ordinary move of a raw stack pulls back the whole list, from the law of a list under an affine change and
the joint laws of the records of the passive extension and of the zero section.
Source: `04-calculus.tex:185–241,1068–1105,1121–1133`. -/
theorem moves_of_listed (record : JointGrowth.AffineListedLaw) (passive : PassiveListedLaw)
    (zeroSection : SectionListedLaw) :
    ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
      {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core},
      RawStack source Y B → ∀ {l : ℕ} {c' : Space l} (mv : Move c c'), mv.RawPull Y := by
  intro Tag M N K d G c Y B H l c' mv
  cases mv with
  | affine _ c₁ L => exact H.affine record c₁ L
  | passive _ r u conv => exact H.passive_of_listed r u conv (passive Y H.ready r)
  | «section» n => exact H.section_of_visible (zeroSection Y H.ready)

/-- The formula calculation of an origin from the four graph and angular inputs, the joint
law of a listed list, the law of a list under an affine change, the local formation, and the
records of the passive extension and the zero section.
Source: `04-calculus.tex:141–158,185–241,1068–1133`. -/
theorem closure_of_listed_moves {root : RootCertificate P A} (joint : JointGrowth.ListedJoint)
    (record : JointGrowth.AffineListedLaw)
    (formation : ∀ {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
      {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core},
      RawStack root.prepared Y B → PacketFormula.OtherFormation Y B)
    (passive : PassiveListedLaw) (zeroSection : SectionListedLaw)
    (pull : JointPullbacks root.prepared) (stage : Angular root.prepared)
    (extraAngular : ExtraAngular root.prepared) (extraSolve : ExtraSolve root.prepared) :
    Packages.FormulaPacketClosure root :=
  closure_of_graphs joint formation (moves_of_listed record passive zeroSection) pull stage
    extraAngular extraSolve

#print axioms moves_of_listed
#print axioms closure_of_listed_moves

end Hilbert16.CleanRoom.StackCases
