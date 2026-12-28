import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetainedPath
/-! # The requests which pay for an individual sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} (t : PacketTest F n b R)

/-- Use the band below its side, or the specified collar or fringe.
Source: 03-separation.tex:115–147 and 04-calculus.tex:95–109,128–134. -/
def region (u : PacketDomainUse m) : Set ℂ :=
  t.ownerRegion u.sign u.owner u.region

def owned (u : PacketDomainUse m) : Prop :=
  u.owner.val = u.label.1.val ∨
    (u.owner.val + 1 = u.label.1.val ∧ u.region = .fringe) ∨ u.label.1.val = m

/-- An explicit nonterminal label on its own band or a main
domain request on its actual owning region. A terminal use
can have any owner, and needs no separate explicit label.
Source: `04-calculus.tex:95–109,128–134`. -/
def Paid (sign : Bool) (α : PacketLabel m) (z : ℂ) : Prop :=
  ((sign,α) ∈ R.labels ∧ ∃ j : Fin m, α.1 = j.castSucc ∧
    z ∈ (t.geometry.room sign j).belowSide) ∨
  ∃ u ∈ R.domainUses, u.backgroundNode = none ∧ u.sign = sign ∧
    u.label = α ∧ owned u ∧ z ∈ region t u

variable {T : Type} {C : PacketCore T F n b}

/-- The selected region and the main packet demand name exactly the
same occurrences. Source: 03-separation.tex:91–147 and 04-calculus.tex:95–134. -/
theorem paid_iff_mainDemandAt {sign : Bool} {α : PacketLabel m} {z : ℂ} :
    Paid t sign α z ↔ t.MainDemandAt R sign α z := by
  constructor
  · rintro (⟨hit,j,same,inside⟩ | use)
    · rcases α with ⟨a,β⟩
      change a = j.castSucc at same
      subst a
      exact Or.inl ⟨j,β,rfl,hit,inside⟩
    · exact Or.inr use
  · rintro (⟨j,_,rfl,hit,inside⟩ | use)
    · exact Or.inl ⟨hit,j,rfl,inside⟩
    · exact Or.inr use

/-- At a covered point, the requested main label has its raw evaluation.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–134. -/
theorem Paid.domain (E : PacketEvaluation C t) {sign : Bool} {α : PacketLabel m}
    {z : ℂ} (h : Paid t sign α z) (cover : t.CoverAt E.domain E.backgroundRawDomain z) :
    z ∈ E.domain sign α :=
  cover.1 sign α ((paid_iff_mainDemandAt t).mp h)

/-- The chosen representative at the point carries the same determination
and agrees with the evaluation there. Source: 04-calculus.tex:95–134,223–241. -/
theorem Paid.representative (E : PacketEvaluation C t) {sign : Bool} {α : PacketLabel m}
    {z : ℂ} (h : Paid t sign α z) (cover : t.CoverAt E.domain E.backgroundRawDomain z) :
    ∃ r : RepresentativeAt (C.raw sign α) (E.raw sign α).lift (t.input z),
      (E.raw sign α).jet [] z = r.value := by
  obtain ⟨r,jets⟩ := (E.raw sign α).sample_representative (h.domain t E cover)
  exact ⟨r,jets []⟩

#print axioms Paid.domain
#print axioms Paid.representative

end Hilbert16.CleanRoom.Refinement
