import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.InputChildren
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # The usable region of a requested label -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus.SourceAlgebra

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} (t : PacketTest F n b R)

/-- For a whole-band use, stop at the polynomial side.
For a collar or a fringe, keep the full named region.
Source: `03-separation.tex:115–147`, `04-calculus.tex:95–109,197–205`. -/
def usableRegion (u : PacketDomainUse m) : Set ℂ :=
  match u.region with
  | .band => usablePacketBand t u.sign u.owner
  | .collar => (t.geometry.room u.sign u.owner).collar
  | .fringe => (t.geometry.room u.sign u.owner).fringe

theorem usableRegion_subset (u : PacketDomainUse m) :
    usableRegion t u ⊆ region t u := by
  cases h : u.region <;> simp only [usableRegion,region,h] <;> exact Subset.rfl

theorem usableRegion_owner (u : PacketDomainUse m) :
    usableRegion t u ⊆ usablePacketBand t u.sign u.owner := by
  intro z hz
  unfold usableRegion at hz
  split at hz
  · exact hz
  · let room := t.geometry.room u.sign u.owner
    have le := (abs_lt.mp hz.2).2
    have pos := room.side_positive z.re hz.1.1
    have lt := (room.ordered z.re hz.1.1).2.1
    exact ⟨hz.1,by change signedHeight u.sign z ≤ room.side z.re; unfold room at *; linarith⟩
  · exact ⟨hz.1,hz.2.2⟩

/-- An explicit label or an actual use of that label at
the selected point. A child keeps the preceding owner's
fringe. Source: `04-calculus.tex:95–109,128–134,197–205`. -/
def UsableRead (sign : Bool) (α : PacketLabel m) (z : ℂ) : Prop :=
  ((sign,α) ∈ R.labels ∧ ∃ j : Fin m, α.1 = j.castSucc ∧
    z ∈ usablePacketBand t sign j) ∨
  ∃ u ∈ R.domainUses, u.backgroundNode = none ∧ u.sign = sign ∧
    u.label = α ∧ owned u ∧ z ∈ usableRegion t u

variable {t} {sign : Bool} {α : PacketLabel m} {z : ℂ}

theorem UsableRead.paid (h : UsableRead t sign α z) : Paid t sign α z := by
  rcases h with ⟨l,j,eq,hz⟩ | ⟨u,mem,main,hs,eq,own,hz⟩
  · exact .inl ⟨l,j,eq,hz⟩
  · exact .inr ⟨u,mem,main,hs,eq,own,usableRegion_subset t u hz⟩

/-- The selected point is within the usable band of the
actual operand, also for a child read on the preceding fringe.
Source: `02-flags.tex:581–634`, `04-calculus.tex:141–173,197–205`. -/
theorem UsableRead.at_band {j : Fin m} {a : Space j.val}
    (h : UsableRead t sign ⟨j.castSucc,a⟩ z) :
    z ∈ usablePacketBand t sign j := by
  rcases h with ⟨_,i,eq,hz⟩ | ⟨u,_,_,rfl,eq,own,hz⟩
  · have same : j = i := Fin.ext (congrArg (fun q : Fin (m+1) => q.val) eq)
    exact same.symm ▸ hz
  unfold owned at own
  rw [eq] at own
  change u.owner.val = j.val ∨ (u.owner.val + 1 = j.val ∧ u.region = .fringe) ∨ j.val = m at own
  rcases own with h | ⟨h,fringe⟩ | bad
  · have same : u.owner = j := Fin.ext h
    exact same ▸ usableRegion_owner t u hz
  · have next : u.owner.val + 1 < m := h.trans_lt j.isLt
    have same : (⟨u.owner.val+1,next⟩ : Fin m) = j := Fin.ext h
    have inside : z ∈ (t.geometry.room u.sign u.owner).fringe := by
      simpa only [usableRegion,fringe] using hz
    exact same ▸ (fringe_subset_next_belowSide t.geometry next inside).1
  · exact False.elim (j.isLt.ne bad)

#print axioms usableRegion_owner
#print axioms UsableRead.paid
#print axioms UsableRead.at_band

end Hilbert16.CleanRoom.Refinement
