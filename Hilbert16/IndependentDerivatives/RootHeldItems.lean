import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.OwningSymbols.FiniteRequestHeld
import Hilbert16.OwningSymbols.Tails
/-! # Held items of the guarded root preparation

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:95–127,356–402.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Filtering the original use list by the same owner test preserves the
coverage of those uses at every held join. -/
theorem guardedPart_heldItems {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q) :
    HeldItemsCovered (guardedPart R) (guardedPart Q) := by
  classical
  refine ⟨?_, ?_, kept.normalizations, fun j joined t used near fresh =>
    guardedPart_label (kept.transitions j joined t used near fresh), kept.earlierTransitions⟩
  · intro j joined x listed near
    exact (guardedPart_label_cases listed).elim (fun old => guardedPart_label (kept.labels j joined x old near))
      (fun zero => guardedPart_zeros R zero)
  · intro j joined u used touches
    simp only [guardedPart, List.mem_filter] at used ⊢
    exact ⟨kept.uses j joined u used.1 touches, used.2⟩

/-- At the two actual guarded requests, the root preparation carries the
tail's held receipt to its union with the original request. -/
theorem rootPrepare_heldItems {C : PacketCore Tag F n b} {D : PacketData C} (hm : 0 < m)
    {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D ⟨0, hm⟩ 0 g)
    {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q)
    (tail : HeldItemsCovered (T.demand (guardedPart R) (rootTailRequest hm _))
      (T.demand (guardedPart Q) (rootTailRequest hm _))) :
    HeldItemsCovered (rootPrepare hm T R) (rootPrepare hm T Q) := by
  have joins : R.retainedJoins = (T.demand (guardedPart R) (rootTailRequest hm _)).retainedJoins :=
    (T.demand_loose (guardedPart R) (rootTailRequest hm (guardedPart R))).retainedJoins.symm
  exact heldItemsCovered_unionReq joins kept tail

#print axioms guardedPart_heldItems
#print axioms rootPrepare_heldItems

end Hilbert16.IndependentDerivatives
