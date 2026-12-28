import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.BackgroundLeaves
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.PacketCalculus.CanonicalRoom
import Hilbert16.Retest.FormalArray
/-!
# Fixed coefficient rooms for background source requests

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–109,288–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A room chosen once for a background coefficient, independently of the request.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–50,101–109. -/
def frameBackgroundCoefficientRoom (C : PacketCore Tag F n b)
    (x : Fin m × Bool × Space m) : OrdinaryRoom n b :=
  canonicalRoom ((C.backgroundAtlas x.1).coefficient x.2.1 x.2.2).domain
    ((C.backgroundAtlas x.1).coefficient x.2.1 x.2.2).domain_open
    ((C.backgroundAtlas x.1).coefficient x.2.1 x.2.2).contains_germ

/-- A fixed bounded room used even when no terminal coefficient is requested.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–50. -/
def frameBackgroundBoundRoom (n : ℕ) (b : Space n) : OrdinaryRoom n b :=
  canonicalRoom univ isOpen_univ (mem_univ (fun j => (b j : ℂ)))

/-- Intersect both input boxes with the fixed coefficient rooms. Repeating a coefficient
does not make an additional proportional cut of the input boxes.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,101–109. -/
def frameBackgroundFittedRoom (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) : OrdinaryRoom n b :=
  (frameBackgroundTerminalLeaves C R).foldr
    (fun x O => OwningSymbols.roomInter (frameBackgroundCoefficientRoom C x) O)
    (OwningSymbols.roomInter R.ordinary (frameBackgroundBoundRoom n b))

/-- The additional guard attached to a background leaf is its fixed smaller coefficient box.
The larger coefficient box has a compact envelope within the actual coefficient domain.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–50,101–109. -/
def frameBackgroundRoomRequirements (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) : List (Set (ComplexSpace n)) :=
  (frameBackgroundTerminalLeaves C R).map fun x => (frameBackgroundCoefficientRoom C x).smaller

end Hilbert16.FramePolynomial
