import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.CleanRoom.DerivativeSample
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictedDifferentiatedBounds
/-! # Current factors needed at one monomial sample -/

noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (γ : Space m)

open Classical in
/-- The selected off-path coefficient also needs the zero prefixes
of the current backgrounds in its Taylor domain. List the actual
uses before the continuation points are chosen.
Source: 04-calculus.tex:95–109,245–264,315–354,692–705. -/
def domainAtoms (s : Bool) (a : PacketLabel m) : List (PacketAtom C) :=
  if a.1.val = 0 ∨ a.1.val = m ∨ labelAgrees γ a then []
  else (taylorFactorUses C γ (s,a)).flatMap fun u =>
    match u.backgroundNode with
    | none => []
    | some l => [.backgroundRaw l u.sign u.label]

/-- The finite Taylor domain checks occur at the same signed level as
its displayed coefficient. Source: `04-calculus.tex:95–109,245–264,315–354`. -/
theorem domainAtoms_occursAt {R : PacketRequest m n k b} {t : PacketTest F n b R}
    {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (occurrence : t.RawSampleOccurrence sign α.1 z) :
    ∀ c ∈ domainAtoms C γ sign α, c.OccursAt t z := by
  classical
  intro c required
  unfold domainAtoms at required
  split at required
  · cases required
  · obtain ⟨v, listed, casesNode⟩ := List.mem_flatMap.mp required
    cases node : v.backgroundNode with
    | none => simp [node] at casesNode
    | some l =>
      simp only [node, List.mem_singleton] at casesNode
      subst c
      have same : v.sign = sign ∧ v.label.1 = α.1 := by
        unfold taylorFactorUses at listed
        split at listed
        · rcases List.mem_append.mp listed with hv | hv <;>
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv <;> exact ⟨rfl, rfl⟩
        · cases listed
      change t.RawSampleOccurrence v.sign v.label.1 z
      rwa [same.1, same.2]

variable {C} {Q R : PacketRequest m n k b} {t : PacketTest F n b Q} (E : PacketEvaluation C t)
  {s : Bool} {a : PacketLabel m} {z : ℂ}

/-- Membership in the Taylor domain is exactly the finite list
of domain tests for the active off-path factors.
Source: 04-calculus.tex:95–109,245–264,315–354. -/
theorem domainAtoms_iff :
    z ∈ displayedFactorRegion E γ s a ↔
      ∀ c ∈ domainAtoms C γ s a, z ∈ c.domain E := by
  classical
  unfold displayedFactorRegion domainAtoms
  by_cases direct : a.1.val = 0 ∨ a.1.val = m ∨ labelAgrees γ a
  · rw [if_pos direct, if_pos direct]
    simp
  rw [if_neg direct, if_neg direct]
  constructor
  · intro hit c hc
    obtain ⟨u, hu, atNode⟩ := List.mem_flatMap.mp hc
    have inside := mem_iInter.mp (mem_iInter.mp hit u) (List.mem_toFinset.mpr hu)
    cases hnode : u.backgroundNode with
    | none => simp [hnode] at atNode
    | some l =>
      simp only [hnode, List.mem_singleton] at atNode
      subst c
      rw [hnode] at inside
      exact inside
  · intro paid
    refine mem_iInter.mpr fun u => mem_iInter.mpr fun hu => ?_
    cases hnode : u.backgroundNode with
    | none => exact Set.mem_univ _
    | some l =>
      exact paid (.backgroundRaw l u.sign u.label)
        (List.mem_flatMap.mpr ⟨u, List.mem_toFinset.mp hu, by simp [hnode]⟩)

end Hilbert16.CleanRoom.Calculation.Exponential
