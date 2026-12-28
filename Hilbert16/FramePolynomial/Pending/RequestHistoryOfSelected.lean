import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.JointRequestKeepsHeld
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedHistory
/-!
# Retaining selected polynomial states as request histories

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–158.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Store H.state itself and H.source.context; use the original working
control request. Copy the source's prepared/refines/joins and H.request/tests.
Its control request keeps the input's retained joins definitionally.
Compose H.lifts with H.source.lifts, and retain H.growth unchanged.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–158. -/
/-- An existing selected state retains its entire state on the request carrier.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–158. -/
theorem framePolyRequestHistoryOfSelected_exists
    {C : PacketCore Tag F n b} {D : PacketData C}
    {A : PacketTuple C s} {p : PacketPolynomial s}
    {prepare Q : PacketRequest m n k b → PacketRequest m n k b}
    {g : PacketRequest m n k b → ℝ}
    (H : FramePolySelectedHistory D A p prepare Q g) :
    ∃ H' : FramePolyRequestHistory D A p prepare Q g,
      H'.working = (framePolyControlPlan A p D H.source.input).working ∧
      H'.context = H.source.context ∧ H'.state = H.state := by
  exact ⟨{
    working := (framePolyControlPlan A p D H.source.input).working
    zeros := framePolyControlPlan_listsFixedZeros A p D H.source.input
    context := H.source.context
    prepared := H.source.prepared
    refines := H.source.refines
    joins := H.source.joins
    state := H.state
    request := H.request
    tests := H.tests
    lifts := H.lifts.trans (funext fun sign => funext fun j => H.source.lifts () sign j)
    growth := H.growth }, rfl, rfl, rfl⟩

end Hilbert16.FramePolynomial
