import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeSample
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.CleanRoom.ExponentialFactors
import Hilbert16.CleanRoom.FactorAtoms
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Current factors needed at one monomial sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (γ : Space m)

/-- Nonterminal coefficients use the current band's logarithms
and backgrounds and the finite factors in the Taylor list.
Source: `04-calculus.tex:95–109,245–264,315–354`. -/
def rawList (s : Bool) (a : PacketLabel m) : List (PacketAtom C) :=
  bandAtoms C s a.1 ++
    if h : a.1.val < m then
      (termFactors (labelTerms C γ s a.1.val h.le a.2)).toList.map
        (fun v => .backgroundRaw v.1 s ⟨a.1,v.2⟩)
    else []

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

/-- The raw sample keeps the data for its value and all the
representatives required by its input domain.
Source: 04-calculus.tex:95–109,223–241,315–354. -/
def atoms : PacketAtom (currentCore C γ) → List (PacketAtom C)
  | .raw s a => rawList C γ s a ++ domainAtoms C γ s a
  | .backgroundRaw j s a => [.backgroundRaw j s a]
  | .background s j l => [.background s j l]
  | .logarithm s j l => [.logarithm s j l]
  | .cutoff c => [.cutoff c]

theorem factor_mem (s : Bool) (j : Fin m) (v : Space j.val)
    (f : termFactors (labelTerms C γ s j.val j.isLt.le v)) :
    .backgroundRaw f.val.1 s ⟨j.castSucc,f.val.2⟩ ∈ rawList C γ s ⟨j.castSucc,v⟩ := by
  simp only [rawList,Fin.val_castSucc,dite_eq_left j.isLt]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨f.val,Finset.mem_toList.mpr f.property,rfl⟩)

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

/-- For a raw input we ask only for operands whose actual
domains include that input.
Source: `04-calculus.tex:95–109,223–241,315–354`. -/
theorem raw_pay (band : z ∈ displayedLabelRoom t s a)
    (factors : z ∈ factorDomain γ E s a) :
    ∀ c ∈ rawList C γ s a, z ∈ c.domain E := by
  obtain ⟨d,v⟩ := a
  induction d using Fin.lastCases with
  | last => simp [rawList,bandAtoms]
  | cast j =>
    rw [displayedLabelRoom_band] at band
    simp only [factorDomain,Fin.val_castSucc,dite_eq_left j.isLt] at factors
    intro c hc
    simp only [rawList,bandAtoms,Fin.val_castSucc,dite_eq_left j.isLt,
      List.mem_append,List.mem_flatMap,List.mem_map] at hc
    rcases hc with ⟨l,_,hl⟩ | ⟨f,hf,rfl⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl <;> exact band
    · exact mem_iInter.mp factors ⟨f,Finset.mem_toList.mp hf⟩

theorem paid_atoms (h : (displayedSourceRequest F C γ (coeff C) (rep C) R).Refines Q)
    (u : PacketAtom (currentCore C γ)) (old : z ∈ u.domain (evaluate γ E h)) :
    ∀ c ∈ atoms C γ u, z ∈ c.domain E := by
  let weak := displayedMergeRequest_refines_right F C γ (coeff C) (rep C) R Q h
  cases u with
  | raw s a =>
    intro c hc
    rcases List.mem_append.mp hc with factor | required
    · have inside : z ∈ displayedLabelRoom (t.weaken weak) s a := old.1.1.1.2
      refine raw_pay γ E ?_ old.2.2 c factor
      simpa only [displayedLabelRoom, t.weaken_room_of_backstep weak rfl] using inside
    · exact (domainAtoms_iff γ E).mp old.1.2 c required
  | backgroundRaw j s a =>
    intro c hc
    obtain rfl : c = .backgroundRaw j s a := List.mem_singleton.mp hc
    exact old.1
  | background s j l =>
    intro c hc
    obtain rfl : c = .background s j l := List.mem_singleton.mp hc
    exact t.weaken_domain_subset weak (sign := s) (j := j) old
  | logarithm s j l =>
    intro c hc
    obtain rfl : c = .logarithm s j l := List.mem_singleton.mp hc
    exact t.weaken_domain_subset weak (sign := s) (j := j) old
  | cutoff v =>
    intro c hc
    obtain rfl : c = .cutoff v := List.mem_singleton.mp hc
    exact old

/-- A displayed coefficient reads its Taylor factors in the room of
its own signed level. Source: `04-calculus.tex:95–109,245–264,315–354`. -/
theorem paid_occurrences (h : (displayedSourceRequest F C γ (coeff C) (rep C) R).Refines Q)
    (u : PacketAtom (currentCore C γ)) (old : z ∈ u.domain (evaluate γ E h))
    (occurrence : u.OccursAt (t.weaken
      (displayedMergeRequest_refines_right F C γ (coeff C) (rep C) R Q h)) z) :
    ∀ c ∈ atoms C γ u, c.OccursAt t z := by
  let weak := displayedMergeRequest_refines_right F C γ (coeff C) (rep C) R Q h
  intro c hc
  cases u with
  | raw sign α =>
    have displayed : z ∈ displayedLabelRoom (t.weaken weak) sign α := old.1.1.1.2
    have room : t.RawSampleOccurrence sign α.1 z := by
      by_cases band : α.1.val < m
      · rw [displayedLabelRoom, dif_pos band] at displayed
        exact Or.inr ⟨⟨α.1.val, band⟩, Or.inl ⟨rfl, t.weaken_domain_subset weak displayed⟩⟩
      · exact Or.inl (by omega : α.1.val = m)
    rcases List.mem_append.mp hc with factor | required
    · unfold rawList at factor
      rcases List.mem_append.mp factor with band | used
      · exact bandAtoms_occursAt band _
      · split at used
        · obtain ⟨v, _, rfl⟩ := List.mem_map.mp used
          exact room
        · cases used
    · exact domainAtoms_occursAt C γ room c required
  | backgroundRaw j sign α =>
    obtain rfl : c = .backgroundRaw j sign α := List.mem_singleton.mp hc
    exact PacketTest.RawSampleOccurrence.of_weaken weak occurrence
  | background sign j l =>
    obtain rfl : c = .background sign j l := List.mem_singleton.mp hc
    trivial
  | logarithm sign j l =>
    obtain rfl : c = .logarithm sign j l := List.mem_singleton.mp hc
    trivial
  | cutoff v =>
    obtain rfl : c = .cutoff v := List.mem_singleton.mp hc
    trivial

#print axioms factor_mem
#print axioms paid_atoms

end Hilbert16.CleanRoom.Calculation.Exponential
