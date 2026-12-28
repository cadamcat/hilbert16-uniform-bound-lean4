import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RootCore
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.Retest.FormalArray
/-! # The root representative used by a solved member -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

section Atlas

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Select the central representative at the root while keeping
the tree and the coefficient functions definitionally the same.
Source: `03-separation.tex:115–120,270–277`; `04-calculus.tex:95–109`.
-/
def atlasWithRoot (A : PacketAtlas Tag F n b) (positive : 0 < m) (useCentral : Bool) : PacketAtlas Tag F n b where
  tree := A.tree
  raw sign label := bif useCentral then rootRaw A sign label else A.raw sign label
  raw_independent := by
    cases useCentral
    · exact A.raw_independent
    · exact (rootAtlas A positive).raw_independent
  central := A.central
  central_holomorphic := A.central_holomorphic
  root_coverage := by
    cases useCentral
    · exact A.root_coverage
    · exact (rootAtlas A positive).root_coverage
  root_identity := by
    cases useCentral
    · exact A.root_identity
    · exact (rootAtlas A positive).root_identity
  coefficient := A.coefficient
  terminal_identity := by
    cases useCentral
    · exact A.terminal_identity
    · exact (rootAtlas A positive).terminal_identity
  absent_raw := by
    cases useCentral
    · exact A.absent_raw
    · exact (rootAtlas A positive).absent_raw

/-- Only the root representative of the scalar depends on the choice. -/
def coreWithRoot (C : PacketCore Tag F n b) (useCentral : Bool) : PacketCore Tag F n b :=
  { C with
    toPacketAtlas := atlasWithRoot C.toPacketAtlas (Nat.zero_lt_of_lt C.firstBand.isLt) useCentral
    realRawRoot := by
      cases useCentral
      · exact C.realRawRoot
      · exact (rootCore C).realRawRoot }

theorem coreWithRoot_signed (C : PacketCore Tag F n b) : coreWithRoot C false = C := by
  cases C
  rfl

theorem coreWithRoot_central (C : PacketCore Tag F n b) : coreWithRoot C true = rootCore C :=
  rfl

end Atlas

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Ko}
  {C' : PacketCore G.Lift F n b} (X : SolvedMembers G old C')

/-- Change the root representative of one atom while retaining its
frame, ordinary room and exact fields. -/
def frameAtomWithRoot {K : PacketCore Tag F (n + q) (Fin.append b u)}
    (Y : FrameAtom K) (useCentral : Bool) : FrameAtom K :=
  { Y with core := Series.coreWithRoot Y.core useCentral }

set_option maxHeartbeats 1500000 in
/-- The same solved member data can use the common central function
of its old operand. The old answers retain their original atoms. -/
def SolvedMembers.withOperandRoot (useCentral : Bool) :
    SolvedMembers G (fun e => frameAtomWithRoot (old e) useCentral) C' where
  room := X.room
  Mark := X.Mark
  path := X.path
  clean := X.clean
  positive := X.positive
  inside := X.inside
  marks := X.marks
  tag := X.tag
  direction := X.direction
  backgroundAtlas := X.backgroundAtlas
  background := X.background
  logarithm := X.logarithm
  realLift := X.realLift
  freeDomain := X.freeDomain

set_option maxHeartbeats 1500000 in
/-- At the signed representative the selected atom is the original one. -/
theorem SolvedMembers.withOperandRoot_signed (lists : Fin v → ItemDomainLists m n b) (e : Fin v) :
    (X.withOperandRoot false).atom lists e = X.atom lists e :=
  rfl

#print axioms coreWithRoot_signed
#print axioms coreWithRoot_central
#print axioms SolvedMembers.withOperandRoot_signed

end Hilbert16.CleanRoom.Series
