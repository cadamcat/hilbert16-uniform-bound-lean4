import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
/-!
# Polynomial histories with a selected controlled state

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- A selected polynomial state over an actual polynomial history. The request,
member test and lifts agree with that history; the controlled family data and
evaluation can be those chosen together with a whole common family.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127. -/
structure FramePolySelectedHistory {C : PacketCore Tag F n b} (D : PacketData C)
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (prepare Q : PacketRequest m n k b → PacketRequest m n k b)
    (g : PacketRequest m n k b → ℝ) where
  source : FramePolyHistory D A p prepare Q g
  state : PacketPathState (framePolyCore A p)
  request : state.request = source.state.request
  tests : HEq (state.family.test ()) (source.state.family.test ())
  lifts : (state.evaluation ()).lift = (source.state.evaluation ()).lift
  growth : ∀ J : PacketRequest m n k b, J.Refines state.request →
    PacketLabelGrowth state.family state.evaluation J (g J)

/-- Every original polynomial history gives a selected history at its own state.
Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127. -/
def FramePolySelectedHistory.ofHistory {C : PacketCore Tag F n b} {D : PacketData C}
    {A : PacketTuple C s} {p : PacketPolynomial s}
    {prepare Q : PacketRequest m n k b → PacketRequest m n k b}
    {g : PacketRequest m n k b → ℝ} (H : FramePolyHistory D A p prepare Q g) :
    FramePolySelectedHistory D A p prepare Q g where
  source := H
  state := H.state
  request := rfl
  tests := HEq.rfl
  lifts := rfl
  growth := H.growth

/-- Retain one member of a given common evaluation and bound as the exact
state of its selected history. The underlying actual history is unchanged.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127. -/
def framePolySelectedHistoryOfFamily {C : PacketCore Tag F n b} {D : PacketData C}
    {A : PacketTuple C s} {p : PacketPolynomial s}
    {prepare Q : PacketRequest m n k b → PacketRequest m n k b}
    {g : PacketRequest m n k b → ℝ} (H : FramePolyHistory D A p prepare Q g)
    {R : PacketRequest m n k b} (T : ControlledPacketTests F b R ℕ)
    (E : ∀ q, PacketEvaluation (framePolyCore A p) (T.test q))
    (B : DifferentiatedPacketBounds T E) (q : ℕ)
    (hrequest : H.state.request = R)
    (htests : HEq (H.state.family.test ()) (T.test q))
    (hlifts : (H.state.evaluation ()).lift = (E q).lift)
    (hgrowth : ∀ J : PacketRequest m n k b, J.Refines R →
      PacketLabelGrowth (T.reindex (fun _ : Unit => q)) (fun _ => E q) J (g J)) :
    FramePolySelectedHistory D A p prepare Q g where
  source := H
  state := {
    request := R
    family := T.reindex (fun _ : Unit => q)
    evaluation := fun _ => E q
    bounds := B.reindex (fun _ : Unit => q) }
  request := hrequest.symm
  tests := htests.symm
  lifts := hlifts.symm
  growth := hgrowth

end Hilbert16.FramePolynomial
