import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
import Hilbert16.RawPackets.Pending.FrameAtomFlagSeed
/-! # Flag seeds of the selected polynomial inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {T : PacketTest F n b (R.frameOverlay W)}

/-- Project the cutoff determinations of one actual input occurrence from the
polynomial's supplied seed. The retained band determinations come from its
context, at the same independent inputs.
Source: 03-separation.tex:174–204; 04-calculus.tex:90–109,291–313,407–429. -/
theorem frameFlagToInput (X : PacketTuple C s) (p : PacketPolynomial s) (e : Fin s)
    (seed : PacketFlagEvaluation (framePolyCore X p) T) :
    ∃ src : PacketFlagEvaluation (X.core e) (frameTestRetype T),
      src.lift = seed.lift ∧
      ∀ c, src.cutoffDomain c = seed.cutoffDomain (Sum.inr ⟨e, c⟩) ∧
        ∀ word z, (src.cutoff c).jet word z = (seed.cutoff (Sum.inr ⟨e, c⟩)).jet word z := by
  let atom : FrameAtom C := {
    core := X.core e
    backgroundAtlas_frame := X.backgroundAtlas e
    background_frame := X.background e
    logarithm_frame := X.logarithm e
    realLift_frame := X.lift e
    freeDomain_frame := X.free_domain e }
  obtain ⟨src, bands⟩ := Hilbert16.RawPackets.frameAtom_flagSeed_exists atom
    (frameTestRetype T) (frameFlagToBase seed)
  let withCutoffs : PacketFlagEvaluation (X.core e) (frameTestRetype T) := { src with
    cutoffDomain := fun c => seed.cutoffDomain (Sum.inr ⟨e, c⟩)
    cutoff := fun c => seed.cutoff (Sum.inr ⟨e, c⟩) }
  exact ⟨withCutoffs, bands, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩

#print axioms frameFlagToInput

end Hilbert16.FramePolynomial

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Y : Fin t → FrameAtom C} {D : DatumFamily Y}
  {R S : PacketRequest m n k b} {ι : Type}

/-- Read a flag seed on an equal packet core, including its cutoff data. -/
def flagCastCore {K L : PacketCore Tag F n b} {Q : PacketRequest m n k b}
    {T : PacketTest F n b Q} (h : K = L) (flag : PacketFlagEvaluation K T) :
    PacketFlagEvaluation L T :=
  h ▸ flag

end Hilbert16.CleanRoom.JointGrowth
