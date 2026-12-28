import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledEntryGuard
/-! # The requests for a regular analytic coefficient on a held band

A Taylor factor has the same owner, region and prefix depth as
the raw that asks for it. Earlier factors are therefore already
present. At a later owner the projection of the letter is either
zero or a factor of the announced entering prefix.
Source: `03-separation.tex:132–147,191–205`,
`04-calculus.tex:245–306,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} (A : PacketTuple C s) {R Q : PacketRequest m n k b}

theorem mem_sourceDomainUses {uses : List (PacketDomainUse m)} {v : PacketDomainUse m} :
    v ∈ sourceDomainUses A uses ↔ ∃ u ∈ uses, u.backgroundNode = none ∧
      ∃ β ∈ sourcePrefixes A u.sign u.label.1 u.label.2, { u with label := ⟨u.label.1, β⟩ } = v := by
  constructor
  · intro h
    obtain ⟨u, mem, term⟩ := List.mem_flatMap.mp h
    refine ⟨u, mem, ?_⟩
    cases node : u.backgroundNode with
    | some l => simp [node] at term
    | none =>
      simp only [node] at term
      obtain ⟨β, hβ, eq⟩ := List.mem_map.mp term
      exact ⟨rfl, _, Finset.mem_toList.mp hβ, eq⟩
  · rintro ⟨u, mem, node, β, letter, rfl⟩
    refine List.mem_flatMap.mpr ⟨u, mem, ?_⟩
    simp only [node]
    exact List.mem_map.mpr ⟨β, Finset.mem_toList.mpr letter, rfl⟩

theorem sourceRequest_keeps (held : HeldItemsCovered R Q) :
    HeldItemsCovered (sourceRequest A R) (sourceRequest A Q) := by
  classical
  refine ⟨?_, ?_, held.normalizations, ?_, held.earlierTransitions⟩
  · intro j hj l mem earlier
    rcases Finset.mem_union.mp mem with old | term
    · exact Finset.mem_union_left _ (held.labels j hj l old earlier)
    obtain ⟨⟨sign, label⟩, used, projected⟩ := Finset.mem_biUnion.mp term
    obtain ⟨β, letter, rfl⟩ := Finset.mem_image.mp projected
    exact Finset.mem_union_right _ (sourceLabels_of_letter (held.labels j hj _ used earlier) letter)
  · intro j hj v mem earlier
    rcases List.mem_append.mp mem with old | term
    · exact List.mem_append_left _ (held.uses j hj _ old earlier)
    obtain ⟨u, used, main, β, letter, rfl⟩ := (mem_sourceDomainUses A).mp term
    exact List.mem_append_right _ ((mem_sourceDomainUses A).mpr
      ⟨u, held.uses j hj u used earlier, main, β, letter, rfl⟩)
  · intro j hj t mem before fresh
    exact Finset.mem_union_left _ (held.transitions j hj t mem before fresh)

theorem sourceRequest_entries (entries : HeldEntryPrefixes R Q) :
    HeldEntryPrefixes (sourceRequest A R) (sourceRequest A Q) := by
  classical
  intro j hj
  obtain ⟨labels, uses, transitions⟩ := entries j hj
  refine ⟨?_, ?_, fun t mem fresh deep => Finset.mem_union_left _ (transitions t mem fresh deep)⟩
  · intro l mem fresh deep
    rcases Finset.mem_union.mp mem with old | term
    · exact Finset.mem_union_left _ (labels l old (fun h => fresh (Finset.mem_union_left _ h)) deep)
    obtain ⟨⟨sign, label⟩, used, projected⟩ := Finset.mem_biUnion.mp term
    obtain ⟨β, letter, rfl⟩ := Finset.mem_image.mp projected
    have absent : (sign, label) ∉ R.labels :=
      fun h => fresh (Finset.mem_union_right _ (sourceLabels_of_letter h letter))
    exact Finset.mem_union_right _ (sourceLabels_atDepth letter deep.le (labels _ used absent deep))
  · intro v mem fresh owned later
    rcases List.mem_append.mp mem with old | term
    · exact (uses v old (fun h => fresh (List.mem_append_left _ h)) owned later).imp_right
        (fun h => Finset.mem_union_left _ h)
    obtain ⟨u, used, main, β, letter, rfl⟩ := (mem_sourceDomainUses A).mp term
    have absent : u ∉ R.domainUses :=
      fun h => fresh (List.mem_append_right _ ((mem_sourceDomainUses A).mpr ⟨u, h, main, β, letter, rfl⟩))
    let le := min_le_left u.label.1.val (j.val + 1)
    rcases uses u used absent owned later with zero | present
    · exact Or.inl (sourcePrefixes_zero (sourcePrefixes_atDepth letter le) zero)
    · exact Or.inr (Finset.mem_union_right _ (sourceLabels_atDepth letter le present))

#print axioms sourceRequest_keeps
#print axioms sourceRequest_entries

end Hilbert16.CleanRoom.PositiveAnalytic
