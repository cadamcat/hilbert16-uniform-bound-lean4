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
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedEntry
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolParent
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolProjection
import Hilbert16.CleanRoom.Calculus.ScheduledTransitionParents
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.Retest.PrefixSupport
/-! # Announced prefixes of the retained symbol requests

The tail starts at its owning band. The relevant depth is therefore
the larger of the entering depth and that band. Each new transition
comes from an old factor, or has zero prefix.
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
  (clean : Bool) {T T₀ T₁ : Finset (OldItem m q)} {r : ℕ}
  (j : Fin m) (i : Fin q) (im : Bool)
  {β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ} {bands : List (Bool × Fin m)}

local notation "prior" => symbolParentRequest symbols C clean (T₀ ∪ T₁) r j i im

theorem symbolRequest_entry (h : ProjectsInto T r T₀ T₁) (small : r < m)
    (β : Option (Fin m) → Bool → Fin m → OldItem m q → ℝ) (bands : List (Bool × Fin m)) :
    (entryItems (symbolTailRequest symbols C clean β T bands 0 j i im)).AtEntry
      prior (max r j.val) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y mem le
    exact symbol_label_earlier (T := T) mem (fun o ho => Or.inr (h o ho)) small le
  · intro w mem
    exact (List.not_mem_nil mem).elim
  · intro y mem _ later
    obtain ⟨ν, raw, first, sign, d, rfl⟩ := symbol_label_origin (symbols := symbols) (C := C)
      (clean := clean) (T := T) (j := j) (i := i) (im := im) mem
    exact symbolParent_projection symbols C clean sign d later.le first (Or.inr (Finset.mem_union.mpr (h _ raw)))
  · intro w mem
    exact (List.not_mem_nil mem).elim
  · intro t mem _ le
    change t ∈ symbolTransitions β T j i im bands at mem
    rcases List.mem_append.mp mem with source | zero
    · obtain ⟨ν, B, active, same⟩ := origin_sourceTransition source
      obtain ⟨raw, first⟩ := Finset.mem_filter.mp active
      unfold signedParent
      rw [same]
      exact symbolParent_projection symbols C clean t.sign t.band le (ν := ν) first
        (Or.inr (Finset.mem_union.mpr (h _ raw)))
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp zero
      exact symbolParent_zero_projection symbols C clean y.1 y.2 le

theorem symbolRequest_later (later : ∀ a ∈ bands, r ≤ a.2.val)
    (t : TransitionRequest m) (mem : t ∈ symbolTransitions β T j i im bands) :
    max r j.val ≤ t.band.val := by
  refine max_le ?_ (symbolTransitions_tail mem).1
  obtain ⟨a, ha, _, eq⟩ := band_of_mem_symbolTransitions mem
  rw [eq]
  exact later a ha

#print axioms symbolRequest_entry
#print axioms symbolRequest_later

end Hilbert16.CleanRoom.Series
