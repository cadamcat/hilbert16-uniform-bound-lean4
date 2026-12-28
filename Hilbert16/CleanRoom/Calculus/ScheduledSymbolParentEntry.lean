import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierFactors
import Hilbert16.CleanRoom.Calculus.ScheduledFactorCoverage
import Hilbert16.CleanRoom.Calculus.ScheduledOldPrefixes
import Hilbert16.CleanRoom.Calculus.ScheduledProjectedParents
import Hilbert16.CleanRoom.Calculus.ScheduledRawAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolParent
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolProjection
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolRequestEntry
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.Retest.PrefixSupport
/-! # The announcements of later symbol parents

An announcement for a deeper parent may use a fixed factor or a
factor of its own label. The first is available unchanged, and the
second projects into the earlier inventory. Thus the enlarged
announcements themselves satisfy the same condition.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:95–109,356–402,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols
open Hilbert16.Retest (FlagExponent)

variable {Tag : Type} {m q n k : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (C : PacketCore Tag F (n + q) (Fin.append b u))
  (clean : Bool) {T T₀ T₁ : Finset (OldItem m q)} {r d : ℕ}
  (j : Fin m) (i : Fin q) (im : Bool)

local notation "prior" => symbolParentRequest symbols C clean (T₀ ∪ T₁) r j i im

theorem symbolParent_entry (h : ProjectsInto T r T₀ T₁) (small : r < m) (lt : r < d) :
    (entryItems (symbolParentRequest symbols C clean (T₀ ∪ T) d j i im)).AtEntry
      prior (max r j.val) := by
  classical
  have known : ∀ o ∈ T₀ ∪ T, o ∈ T₀ ∨ o.rawPrefix r ∈ T₀ ∨ o.rawPrefix r ∈ T₁ := by
    intro o ho
    exact (Finset.mem_union.mp ho).imp id (h o)
  have project {ν : FlagExponent m} (raw : OldItem.raw (.symbol j i im) ν ∈ T₀ ∪ T) :
      OldItem.raw (.symbol j i im) ν ∈ T₀ ∪ T₁ ∨ OldItem.raw (.symbol j i im) (cut r ν) ∈ T₀ ∪ T₁ := by
    rcases known _ raw with fixed | projected
    · exact Or.inl (Finset.mem_union_left _ fixed)
    · exact Or.inr (Finset.mem_union.mpr projected)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y mem le
    change y ∈ symbolParentLabels symbols C clean (T₀ ∪ T) d j i im at mem
    unfold symbolParentLabels at mem
    split_ifs at mem with active
    · have above : max r j.val < d := max_lt lt active.1
      rcases Finset.mem_union.mp mem with prev | projected
      · rcases Finset.mem_union.mp prev with zero | present
        · rcases Finset.mem_union.mp zero with here | there
          · obtain ⟨sign, _, rfl⟩ := Finset.mem_image.mp here
            exact symbolParent_root symbols C clean _ _ j i im sign
          · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp there
            exact (le.elim (not_le_of_gt above) active.2.ne).elim
        · exact symbol_label_earlier (Finset.mem_filter.mp present).1 known small le
      · have dep := (Finset.mem_filter.mp projected).2
        rw [dep] at le
        exact (le.elim (not_le_of_gt above) active.2.ne).elim
    · obtain ⟨sign, _, rfl⟩ := Finset.mem_image.mp mem
      exact symbolParent_root symbols C clean _ _ j i im sign
  · intro w mem
    exact (List.not_mem_nil mem).elim
  · intro y mem fresh deep
    have root (hz : y ∈ zeroPair j) : False := by
      obtain ⟨sign, _, rfl⟩ := Finset.mem_image.mp hz
      exact fresh (symbolParent_root symbols C clean _ _ j i im sign)
    change y ∈ symbolParentLabels symbols C clean (T₀ ∪ T) d j i im at mem
    unfold symbolParentLabels at mem
    split_ifs at mem with active
    · rcases Finset.mem_union.mp mem with prev | projected
      · rcases Finset.mem_union.mp prev with zero | present
        · rcases Finset.mem_union.mp zero with here | there
          · exact (root here).elim
          · obtain ⟨sign, _, rfl⟩ := Finset.mem_image.mp there
            exact symbolParent_zero_projection symbols C clean sign ⟨d, active.2⟩ deep.le
        · obtain ⟨ν, raw, first, sign, p, rfl⟩ := symbol_label_origin (Finset.mem_filter.mp present).1
          exact symbolParent_projection symbols C clean sign p deep.le first (project raw)
      · obtain ⟨ν, seen, sign, p, rfl⟩ := mem_factorLabels_iff.mp (Finset.mem_filter.mp projected).1
        obtain ⟨raw, first⟩ := Finset.mem_filter.mp seen
        exact symbolParent_projection symbols C clean sign p deep.le (ν := ν) first (project raw)
    · exact (root mem).elim
  · intro w mem
    exact (List.not_mem_nil mem).elim
  · intro t mem
    exact (List.not_mem_nil mem).elim

#print axioms symbolParent_entry

end Hilbert16.CleanRoom.Series
