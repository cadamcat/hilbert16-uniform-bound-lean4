import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealLiftDataCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.Systems
/-! # Physical atom and source indices under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Retain the actual atom's sign, band, label and cutoff index.
Source: 04-calculus.tex:95–109,141–158. -/
def PacketAtom.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain) :
    PacketAtom C → PacketAtom (C.reselectRealLift L hL)
  | .raw sign label => .raw sign label
  | .backgroundRaw node sign label => .backgroundRaw node sign label
  | .background sign band node => .background sign band node
  | .logarithm sign band node => .logarithm sign band node
  | .cutoff c => .cutoff c

/-- Read an atom in the original core without changing its physical index.
Source: 04-calculus.tex:95–109,141–158. -/
def PacketAtom.toOriginalRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain) :
    PacketAtom (C.reselectRealLift L hL) → PacketAtom C
  | .raw sign label => .raw sign label
  | .backgroundRaw node sign label => .backgroundRaw node sign label
  | .background sign band node => .background sign band node
  | .logarithm sign band node => .logarithm sign band node
  | .cutoff c => .cutoff c

/-- Every formula keeps its constants, independent slots and expression tree.
Source: 04-calculus.tex:101–109,141–158. -/
def PacketFormula.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain) :
    PacketFormula C → PacketFormula (C.reselectRealLift L hL)
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom a => .atom (a.reselectRealLift C L hL)
  | .add f g => .add (f.reselectRealLift C L hL) (g.reselectRealLift C L hL)
  | .mul f g => .mul (f.reselectRealLift C L hL) (g.reselectRealLift C L hL)
  | .inv f => .inv (f.reselectRealLift C L hL)
  | .exp f => .exp (f.reselectRealLift C L hL)
  | .differentiate slot f => .differentiate slot (f.reselectRealLift C L hL)

/-- Read the same finite formula in the original complex representatives.
Source: 04-calculus.tex:101–109,141–158. -/
def PacketFormula.toOriginalRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain) :
    PacketFormula (C.reselectRealLift L hL) → PacketFormula C
  | .constant c => .constant c
  | .coordinate j => .coordinate j
  | .atom a => .atom (a.toOriginalRealLift C L hL)
  | .add f g => .add (f.toOriginalRealLift C L hL) (g.toOriginalRealLift C L hL)
  | .mul f g => .mul (f.toOriginalRealLift C L hL) (g.toOriginalRealLift C L hL)
  | .inv f => .inv (f.toOriginalRealLift C L hL)
  | .exp f => .exp (f.toOriginalRealLift C L hL)
  | .differentiate slot f => .differentiate slot (f.toOriginalRealLift C L hL)

/-- Keep the cutoff or selected join and all its permitted cost indices.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–109. -/
def SourceMechanism.reselectRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain) {j : Fin m} :
    SourceMechanism C j → SourceMechanism (C.reselectRealLift L hL) j
  | .cutoff c node earlier dependent child_later cosineNode later =>
      .cutoff c node earlier dependent child_later cosineNode later
  | .join node earlier => .join node earlier

/-- Read the same permitted source mechanism in the original core.
Source: 03-separation.tex:174–205; 04-calculus.tex:101–109. -/
def SourceMechanism.toOriginalRealLift (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain) {j : Fin m} :
    SourceMechanism (C.reselectRealLift L hL) j → SourceMechanism C j
  | .cutoff c node earlier dependent child_later cosineNode later =>
      .cutoff c node earlier dependent child_later cosineNode later
  | .join node earlier => .join node earlier

end Hilbert16.Blueprint
