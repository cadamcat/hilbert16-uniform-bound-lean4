import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.BackgroundItems
import Hilbert16.FramePolynomial.BackgroundRooms
import Hilbert16.Retest.FormalArray
set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/- Expand the domain flatMap and split membership of its two-element list.
The smaller-box entry is open by OrdinaryRoom.smaller_open; the coefficient
domain is open by OrdinaryCoefficient.domain_open. The final empty-list
membership is impossible. No constants or later choices are needed. -/
/-- Every generated background coefficient domain and smaller-box guard is open.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–50,101–109. -/
theorem framePolyBackgroundTransitionDomains_open (A : PacketTuple C s)
    (p : PacketPolynomial s) (t : TransitionRequest m) (U : Set (ComplexSpace n))
    (hU : U ∈ framePolyBackgroundTransitionDomains A p t) :
    IsOpen U := by
  dsimp only [framePolyBackgroundTransitionDomains] at hU
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hU
  rcases List.mem_cons.mp hx with rfl | hx
  · exact (frameBackgroundCoefficientRoom C x).smaller_open
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ((C.backgroundAtlas x.1).coefficient x.2.1 x.2.2).domain_open
    · cases hx

end Hilbert16.FramePolynomial
