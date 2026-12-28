import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ContinuedReads
import Hilbert16.LocalElimination.TestLaws
/-! # A raw sample of the selected old packet history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.LocalElimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Read the old raw at the prescribed independent input. The request
is fixed before choosing this test, and the evaluation is the one
stored in the selected history of the computed datum.
Source: `04-calculus.tex:34–42,67–77,223–241,839–855`. -/
structure OldBandRead (law : ComplexDatumLaw C) (demand : PacketRequest m n k b)
    (sign : Bool) (band : Fin m) (α : Space band.val) (z : ℂ)
    (target : ComplexSpace (n + k)) where
  path : SelectedPacketPath law
  request : demand.Refines path.state.request
  requested : (sign, ⟨band.castSucc, α⟩) ∈ path.state.request.labels
  /-- The representative is read on the domain of this very raw,
  with the selected lift. Source: 04-calculus.tex:95–109,225–241,839–855. -/
  at_raw : z ∈ (path.state.evaluation ()).domain sign ⟨band.castSucc, α⟩
  input : (path.state.family.test ()).input z = target

namespace OldBandRead

variable {law : ComplexDatumLaw C} {demand : PacketRequest m n k b}
  {sign : Bool} {band : Fin m} {α : Space band.val} {z : ℂ}
  {target : ComplexSpace (n + k)} (read : OldBandRead law demand sign band α z target)

def state : PacketPathState C := read.path.state

def mark : Tag := (read.state.evaluation ()).lift sign band

def jet (word : List (Fin (n + k) × Bool)) : ℂ :=
  ((read.state.evaluation ()).raw sign ⟨band.castSucc, α⟩).jet word z

/-- The selected old tag gives the actual local raw representative at
the target and all its independent jets at that same input.
Source: `04-calculus.tex:95–109,225–241,839–855`. -/
theorem representative :
    ∃ r : RepresentativeAt (C.raw sign ⟨band.castSucc, α⟩) read.mark target,
      ∀ word, read.jet word = complexIndependentJet word
        ((C.raw sign ⟨band.castSucc, α⟩).value r.representative) target := by
  obtain ⟨r, hr⟩ := ((read.state.evaluation ()).raw sign ⟨band.castSucc, α⟩).sample_representative
    read.at_raw
  have tag := (read.state.evaluation ()).raw_lift sign band α
  have input := read.input
  have room : target ∈ (C.raw sign ⟨band.castSucc, α⟩).domain r.representative := by
    exact (congrArg (fun y => y ∈ (C.raw sign ⟨band.castSucc, α⟩).domain r.representative) input).mp
      r.contains
  exact ⟨⟨r.representative, room, r.same_lift.trans tag⟩,
    fun word => (hr word).trans (congrArg (complexIndependentJet word
      ((C.raw sign ⟨band.castSucc, α⟩).value r.representative)) input)⟩

end OldBandRead

#print axioms OldBandRead.representative

end Hilbert16.CleanRoom
