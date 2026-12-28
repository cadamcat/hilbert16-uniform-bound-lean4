import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.SampleDomain
/-! # Independent jets of paid samples -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement.Paid

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {C : PacketCore Tag F n b}
  {sign : Bool} {j : Fin m} {a : Space j.val} {z : ℂ}
  (h : Paid T sign ⟨j.castSucc,a⟩ z) (E : PacketEvaluation C T)

/-- A fringe may be owned by a different band. Its representative
still uses the determination at the depth of the label.
Source: `04-calculus.tex:95–109,128–134`. -/
def bandAt (h : Paid T sign ⟨j.castSucc,a⟩ z) (E : PacketEvaluation C T)
    (cover : T.CoverAt E.domain E.backgroundRawDomain z) :
    RepresentativeAt (C.raw sign ⟨j.castSucc,a⟩) (E.lift sign j) (T.input z) :=
  let r := ((E.raw sign ⟨j.castSucc,a⟩).sample_representative (h.domain T E cover)).choose
  ⟨r.representative,r.contains,r.same_lift.trans (E.raw_lift sign j a)⟩

open Classical in
/-- On a paid label the germ is read only on the representative's
domain. Its value elsewhere does not enter a formula.
Source: 04-calculus.tex:95–109,128–134,245–285. -/
def bandGerm (_h : Paid T sign ⟨j.castSucc,a⟩ z) (E : PacketEvaluation C T) :
    ComplexSpace (n+k) → ℂ :=
  if mem : z ∈ E.domain sign ⟨j.castSucc,a⟩ then
    (C.raw sign ⟨j.castSucc,a⟩).value
      ((E.raw sign ⟨j.castSucc,a⟩).sample_representative mem).choose.representative
  else 0

/-- At each covered occurrence the table uses the marked representative.
Source: 04-calculus.tex:95–109,128–134. -/
theorem bandGerm_eq (cover : T.CoverAt E.domain E.backgroundRawDomain z) :
    h.bandGerm E = (C.raw sign ⟨j.castSucc,a⟩).value (h.bandAt E cover).representative := by
  rw [bandGerm, dite_eq_left (h.domain T E cover)] <;> rfl

theorem bandGerm_jet (cover : T.CoverAt E.domain E.backgroundRawDomain z)
    (word : List (ComplexDerivativeSlot (n+k))) :
    complexIndependentJet word (h.bandGerm E) (T.input z) =
      (E.raw sign ⟨j.castSucc,a⟩).jet word z := by
  rw [bandGerm, dite_eq_left (h.domain T E cover)]
  exact (((E.raw sign ⟨j.castSucc,a⟩).sample_representative (h.domain T E cover)).choose_spec word).symm

theorem bandGerm_value (cover : T.CoverAt E.domain E.backgroundRawDomain z) :
    h.bandGerm E (T.input z) = (E.raw sign ⟨j.castSucc,a⟩).jet [] z :=
  h.bandGerm_jet E cover []

/-- At fixed sample time each letter is smooth on an open input
neighborhood. Only the representative case is used to evaluate a jet.
Source: 04-calculus.tex:95–109,245–285. -/
theorem bandGerm_room :
    ∃ V : Set (ComplexSpace (n+k)), IsOpen V ∧ T.input z ∈ V ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (h.bandGerm E) V := by
  by_cases mem : z ∈ E.domain sign ⟨j.castSucc,a⟩
  · rw [bandGerm, dite_eq_left mem]
    let r := ((E.raw sign ⟨j.castSucc,a⟩).sample_representative mem).choose
    exact ⟨(C.raw sign ⟨j.castSucc,a⟩).domain r.representative,
      (C.raw sign ⟨j.castSucc,a⟩).domain_open _,r.contains,(C.raw sign ⟨j.castSucc,a⟩).smooth _⟩
  · rw [bandGerm, dite_eq_right mem]
    exact ⟨univ,isOpen_univ,mem_univ _,contDiffOn_const⟩

theorem bandGerm_smooth :
    ContDiffAt ℝ (⊤ : ℕ∞) (h.bandGerm E) (T.input z) := by
  obtain ⟨_,op,mem,sm⟩ := h.bandGerm_room E
  exact sm.contDiffAt (op.mem_nhds mem)

#print axioms bandGerm_jet
#print axioms bandGerm_value
#print axioms bandGerm_smooth

end Hilbert16.CleanRoom.Refinement.Paid
