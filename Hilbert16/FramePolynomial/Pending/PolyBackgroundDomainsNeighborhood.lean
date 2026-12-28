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
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/- Membership in the flatMap chooses a leaf and one of two listed sets.
For a smaller coefficient box use OrdinaryRoom.smaller_open and contains_germ;
for the actual coefficient domain use domain_open and contains_germ.
Both are neighbourhoods by IsOpen.mem_nhds. -/
/-- Every generated background domain and smaller-box guard is a neighbourhood of the germ.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–50,101–109. -/
theorem framePolyBackgroundTransitionDomains_nhds (A : PacketTuple C s)
    (p : PacketPolynomial s) (t : TransitionRequest m) (U : Set (ComplexSpace n))
    (hU : U ∈ framePolyBackgroundTransitionDomains A p t) :
    U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  dsimp only [framePolyBackgroundTransitionDomains] at hU
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hU
  rcases List.mem_cons.mp hx with rfl | hx
  · exact (frameBackgroundCoefficientRoom C x).smaller_open.mem_nhds
      (frameBackgroundCoefficientRoom C x).contains_germ
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ((C.backgroundAtlas x.1).coefficient x.2.1 x.2.2).domain_open.mem_nhds
        ((C.backgroundAtlas x.1).coefficient x.2.1 x.2.2).contains_germ
    · cases hx

end Hilbert16.FramePolynomial
