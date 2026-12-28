import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FactorDomain
import Hilbert16.CleanRoom.FactorRequest
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.LocalElimination.TestLaws
/-! # Owning domains at guarded uses of differentiated coefficients -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set
open Hilbert16.Blueprint Hilbert16.LocalElimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {R W : PacketRequest m n k b} {t : PacketTest F n b W}
  (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k)) (E : PacketEvaluation C t)

/-- A listed main label is read on its own band, at an input point
covered by the finite preparation. Source: 03-separation.tex:91–147
and 04-calculus.tex:95–109,245–268,356–402. -/
theorem factorDomain_label (paid : (factorRequest C law i R).Refines W)
    (s : Bool) (j : Fin m) (α : Space j.val) (requested : (s,⟨j.castSucc,α⟩) ∈ R.labels)
    {z : ℂ} (cover : t.CoverAt E.domain E.backgroundRawDomain z)
    (hz : z ∈ (t.geometry.room s j).belowSide) :
    z ∈ factorDomain law i E s ⟨j.castSucc,α⟩ :=
  requested_factorDomain law i E paid s ⟨j.castSucc,α⟩
    (List.mem_append_left _ (Finset.mem_toList.mpr requested)) j (Or.inl rfl) cover hz

/-- A use on the preceding fringe falls below the next side by nesting.
Terminal coefficients use the band of the given owner.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,128–134,245–268. -/
theorem factorDomain_use (paid : (factorRequest C law i R).Refines W)
    (u : PacketDomainUse m) (hu : u ∈ R.domainUses) (guard : u.Owned)
    {z : ℂ} (cover : t.CoverAt E.domain E.backgroundRawDomain z)
    (hz : z ∈ t.ownerRegion u.sign u.owner u.region) :
    z ∈ factorDomain law i E u.sign u.label := by
  have req : (u.sign,u.label) ∈ requestedLabels R :=
    List.mem_append_right _ (List.mem_map.mpr ⟨u,hu,rfl⟩)
  have covers := requested_factorDomain law i E paid u.sign u.label req
  by_cases last : u.label.1.val = m
  · apply covers u.owner (Or.inr last) cover
    cases reg : u.region with
    | band => rw [reg] at hz; exact hz
    | fringe => rw [reg] at hz; exact BandRoom.fringe_subset_belowSide _ hz
    | collar =>
      rw [reg] at hz
      change z ∈ (t.geometry.room u.sign u.owner).collar at hz
      have side := (t.geometry.room u.sign u.owner).side_positive z.re hz.1.1
      have ord := (t.geometry.room u.sign u.owner).ordered z.re hz.1.1
      exact ⟨hz.1, by linarith [(abs_lt.mp hz.2).2, ord.2.1]⟩
  · have lt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u.label.1.isLt) last
    exact covers ⟨_,lt⟩ (Or.inl rfl) cover
      (Hilbert16.ExponentialMonomial.displayedUse_belowSide t u ⟨_,lt⟩ rfl guard hz)

#print axioms factorDomain_label
#print axioms factorDomain_use

end Hilbert16.CleanRoom.Calculation
