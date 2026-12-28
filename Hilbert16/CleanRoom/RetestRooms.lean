import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RootBasis
/-! # Matched determinations and identity transitions on owning rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag T : Type} {m M N L : ℕ}
  {F' : FlagSignature M L} {b' : Space N} {K : PacketCore T F' N b'}

/-- The two representatives must be present at this very input.
The same affine projection of independent arguments is used for
the whole local germ. Source: `04-calculus.tex:95–109,1107–1117`. -/
def Present {l l' : ℕ} (π : ComplexSpace l' → ComplexSpace l)
    (f : LiftedFunction Tag l) (g : LiftedFunction T l')
    (u : Tag) (v : T) (x : ComplexSpace l') : Prop :=
  ∃ (old : RepresentativeAt f u (π x)) (new : RepresentativeAt g v x),
    g.value new.representative =ᶠ[𝓝 x] f.value old.representative ∘ π

/-- On an inserted transition compare the actual parent and child
determinations, even if they are marked by different bands.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:1038–1051`. -/
def UnusedSeam (atlas : PacketAtlas T F' N b') (j : Fin M)
    (α : Space j.val) (sign : Bool) (x : ComplexSpace (N + L))
    (parent child : T) : Prop :=
  Present id (atlas.raw sign ⟨j.castSucc, α⟩)
    (atlas.raw sign (PacketLabel.child j α 0)) parent child x

variable {R : PacketRequest M N L b'} {t : PacketTest F' N b' R}

/-- Each unused transition compares its two determinations on the
admitted fringe where both raw labels are evaluated. Each background
uses its own parent at prefix zero and its own zero child.
Source: `03-separation.tex:91–112,132–147`, `04-calculus.tex:46–77,1107–1137`. -/
def Unused (node : Fin m ↪o Fin M) (Ev : PacketEvaluation K t) : Prop :=
  ∀ a ∈ R.transitions, a.band ∉ range node →
    ∀ z ∈ t.admittedRegion Ev.coverageThreshold a.sign a.band .fringe,
      let j := a.band
      let x := t.input z
      (z ∈ Ev.domain a.sign ⟨j.castSucc, a.prefixValues⟩ →
        z ∈ Ev.domain a.sign (PacketLabel.child j a.prefixValues 0) →
        UnusedSeam K.toPacketAtlas j a.prefixValues a.sign x (Ev.lift a.sign j)
          (Ev.raw a.sign (PacketLabel.child j a.prefixValues 0)).lift) ∧
      ∀ i, z ∈ Ev.backgroundRawDomain (node i) a.sign ⟨j.castSucc, 0⟩ →
        z ∈ Ev.backgroundRawDomain (node i) a.sign (PacketLabel.child j 0 0) →
        UnusedSeam (K.backgroundAtlas (node i)) j 0 a.sign x (Ev.lift a.sign j)
          (Ev.backgroundRaw (node i) a.sign (PacketLabel.child j 0 0)).lift

end Hilbert16.CleanRoom.Refinement
