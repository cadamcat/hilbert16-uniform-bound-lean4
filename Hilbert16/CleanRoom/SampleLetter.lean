import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.SampleJets
/-! # Independent argument functions indexed by a finite sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
  {sign : Bool} {α : PacketLabel m} {z : ℂ}

open Classical in
/-- A function table for evaluating finite coefficient sums.
Only the entries at the original paid labels are read.
Source: `04-calculus.tex:95–109,245–285`. -/
def letter (E : PacketEvaluation C T) (sign : Bool) (α : PacketLabel m) (z : ℂ) :
    ComplexSpace (n+k) → ℂ :=
  if h : Paid T sign α z ∧ z ∈ E.domain sign α then
    (C.raw sign α).value ((E.raw sign α).sample_representative h.2).choose.representative
  else 0

theorem Paid.letter_jet (h : Paid T sign α z) (E : PacketEvaluation C T)
    (cover : T.CoverAt E.domain E.backgroundRawDomain z)
    (w : List (ComplexDerivativeSlot (n+k))) :
    complexIndependentJet w (letter E sign α z) (T.input z) = (E.raw sign α).jet w z := by
  have mem := h.domain T E cover
  rw [letter, dite_eq_left (And.intro h mem)]
  exact (((E.raw sign α).sample_representative mem).choose_spec w).symm

theorem Paid.letter_band {j : Fin m} {a : Space j.val}
    (h : Paid T sign ⟨j.castSucc,a⟩ z) (E : PacketEvaluation C T) :
    h.bandGerm E = letter E sign ⟨j.castSucc,a⟩ z := by
  by_cases mem : z ∈ E.domain sign ⟨j.castSucc,a⟩
  · rw [bandGerm, letter, dite_eq_left mem, dite_eq_left (And.intro h mem)]
  · simp only [bandGerm, letter, mem, and_false, dite_false]

#print axioms Paid.letter_jet
#print axioms Paid.letter_band

end Hilbert16.CleanRoom.Refinement
