import Hilbert16.Blueprint.FlagCalculus.SourceTuples
/-!
# Overlay plans on a base request with a raised side weight

A derived packet prepares its finite demand and hands the base packet that
prepared request with a raised minimum side weight, chosen from the base
growth constant before any family. The overlay plan, its availability and its
anchor families are those of the blueprint overlay construction, with the
raised request in place of the prepared one at the initial plan; later
extensions use the prepared requests themselves.
Source: 04-calculus.tex:245–313,300–310.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The overlay plan on a base plan whose request has the controls of `R`
that a plan must respect. -/
def overlayBasePlan
    {C Q : PacketCore Tag F n b} {R base : PacketRequest m n k b}
    (P₀ : PlannedPacketRequest Q R)
    (P_C : PlannedPacketRequest C base)
    (h_ref : P₀.working.Refines P_C.working)
    (hbuf : base.angularBufferPowers = R.angularBufferPowers)
    (hsafe : base.safeIntervalLength = R.safeIntervalLength)
    (hcollar : base.collarWindowConstant = R.collarWindowConstant) :
    PlannedPacketRequest Q R where
  working := P₀.working.overlay P_C.working
  refines := PacketRequest.overlay_refines_left P₀.refines h_ref
  comparisons := P_C.comparisons
  comparisons_clockFree := P_C.comparisons_clockFree
  buffer_requests p hp := by
    change p ∈ P_C.working.angularBufferPowers
    apply P_C.buffer_requests
    rw [hbuf]
    exact hp
  safe_interval := by
    change P_C.working.safeIntervalLength ≤ R.safeIntervalLength
    exact P_C.safe_interval.trans (le_of_eq hsafe)
  collar_window := by
    change R.collarWindowConstant ≤ P_C.working.collarWindowConstant
    exact (le_of_eq hcollar.symm).trans P_C.collar_window
  truncation := P₀.truncation
  truncation_terms := P₀.truncation_terms
  child_use := P₀.child_use
  backgroundTruncation := P₀.backgroundTruncation
  backgroundTruncation_terms := P₀.backgroundTruncation_terms
  background_child_use := P₀.background_child_use

end Hilbert16.PacketCalculus
