import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
/-! # Growth at the requests which a working request asks

A reply grows at every request which its working request enlarges, at the growth constant of that request; the
constant reads only the shape of a request (labels, uses, transitions and derivative words). The growth of the labels
reads only the labels, uses and derivative words of a request. So the reply grows at every request whose labels, uses,
derivative words and transitions the working request asks, whatever its other controls, at its own constant: the
request with the shape of the asked one and the other controls of the working request is enlarged by the working
request and has the constant of the asked one.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:95–109,288–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The request with the labels, uses, derivative words and transitions of `L` and the other controls of `W`. -/
def askedShape (W L : PacketRequest m n k b) : PacketRequest m n k b :=
  { W with
    labels := L.labels
    domainUses := L.domainUses
    derivatives := L.derivatives
    derivatives_sublist := L.derivatives_sublist
    transitions := L.transitions }

theorem askedShape_refines {W L : PacketRequest m n k b} (labels : L.labels ⊆ W.labels)
    (uses : ∀ u ∈ L.domainUses, u ∈ W.domainUses) (words : L.derivatives ⊆ W.derivatives)
    (transitions : ∀ t ∈ L.transitions, t ∈ W.transitions) : (askedShape W L).Refines W :=
  ⟨labels, subset_rfl, words, uses, le_rfl, fun _ => le_rfl, transitions, subset_rfl, le_rfl, le_rfl, le_rfl,
    subset_rfl, subset_rfl, fun _ h => h⟩

theorem askedShape_sameGrowthShape (W L : PacketRequest m n k b) : L.SameGrowthShape (askedShape W L) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Growth at every request which the working request enlarges, at a constant which reads only the shape of a request,
is growth at every request whose labels, uses, derivative words and transitions the working request asks, at its own
constant. -/
theorem labelGrowth_of_asked {R W L : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {G : PacketRequest m n k b → ℝ}
    (shapes : ∀ P Q : PacketRequest m n k b, P.SameGrowthShape Q → G P = G Q)
    (grow : ∀ Q, Q.Refines W → PacketLabelGrowth A E Q (G Q))
    (labels : L.labels ⊆ W.labels) (uses : ∀ u ∈ L.domainUses, u ∈ W.domainUses)
    (words : L.derivatives ⊆ W.derivatives) (transitions : ∀ t ∈ L.transitions, t ∈ W.transitions) :
    PacketLabelGrowth A E L (G L) := by
  obtain ⟨H, hH, g⟩ := grow (askedShape W L) (askedShape_refines labels uses words transitions)
  rw [shapes L (askedShape W L) (askedShape_sameGrowthShape W L)]
  exact ⟨H, hH, ⟨g.raw_growth, g.side_growth, g.background_raw_growth, g.background_raw_side⟩⟩

#print axioms askedShape_refines
#print axioms labelGrowth_of_asked

end Hilbert16.CleanRoom.JointGrowth
