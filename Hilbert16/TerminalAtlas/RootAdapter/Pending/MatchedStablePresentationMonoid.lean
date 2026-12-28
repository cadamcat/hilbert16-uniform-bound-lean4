import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockPrimary
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateSlots
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedStableSlotExponents
/-! # Exact transport of the stable presentation support

Every retained ratio has its inserted old exponent. Every inserted ratio
slot repeats the clock exponent, which already occurs at the first slot.
The two generated monoids are therefore related by exact insertion.
Source: `03-separation.tex:62–76`, `04-calculus.tex:1107–1137`,
`07-regular.tex:433–459`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k M N L a : ℕ} {F : FlagSignature m k} {F' : FlagSignature M L}
  {b : Space n} {b' : Space N} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {K : ScalarKernel a} {S : StableSpec} {C : StableCertificate K S}
  {A : PrimitiveFlagMap (.stable S C) D} {A' : PrimitiveFlagMap (.stable S C) D'}

/-- The extra ratio slots of a passive stable retest add no generators. -/
theorem stableExponentMonoid_retest (R : PrimitiveRetest A A')
    (lead : stableLeadNode A' = R.oldNode (stableLeadNode A)) :
    R.insertion.map '' stableExponentMonoid A = stableExponentMonoid A' := by
  classical
  let generator (t : Fin (m + 3)) := exponentOfCoordinates m (stableExponent A t)
  let generator' (t : Fin (M + 3)) := exponentOfCoordinates M (stableExponent A' t)
  have retained (t : Fin (m + 3)) :
      generator' (oneRateRetainedSlots R.oldNode t) = R.insertion.map (generator t) := by
    change exponentOfCoordinates M (stableExponent A' (oneRateRetainedSlots R.oldNode t)) = _
    rw [stableExponent_retest_retained R lead, exponentOfCoordinates_coordinates]
  have row := (retest_primary_clock R 0 (stable_clock_primary A).choose_spec
    (stable_clock_primary A').choose_spec).1
  change (stablePrimary A').coefficient =
    exponentCoordinates M (R.insertion.map (exponentOfCoordinates m (stablePrimary A).coefficient)) at row
  have repeats (i : Fin M) (outside : i ∉ range R.oldNode) : generator' (stableRatioIndex i) = generator' 0 := by
    have zero : (stablePrimary A').coefficient i = 0 :=
      (congrFun row i).trans (R.exponent_zero_elsewhere _ _ outside)
    have large : 3 ≤ (stableRatioIndex i).val := by
      change 3 ≤ i.val + 3
      omega
    have slot : stableRatioNode (stableRatioIndex i) large = i := Fin.ext (by
      change i.val + 3 - 3 = i.val
      omega)
    have notOne : (stableRatioIndex i).val ≠ 1 := by
      change i.val + 3 ≠ 1
      omega
    have notTwo : (stableRatioIndex i).val ≠ 2 := by
      change i.val + 3 ≠ 2
      omega
    have used : ¬ StableRatioUsed A' i := fun h => h.2 zero
    simp [generator', stableExponent, notOne, notTwo, large, slot, used]
  have generators : R.insertion.map '' range generator = range generator' := by
    ext e
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨oneRateRetainedSlots R.oldNode t, retained t⟩
    · rintro ⟨t, rfl⟩
      have forward (u : Fin (m + 3)) : generator' (oneRateRetainedSlots R.oldNode u) ∈
          R.insertion.map '' range generator := ⟨generator u, ⟨u, rfl⟩, (retained u).symm⟩
      rcases oneRateSlot_cases_stable t with rfl | rfl | rfl | ⟨i, rfl⟩
      · simpa only [oneRateRetainedSlots_zero] using forward 0
      · simpa only [oneRateRetainedSlots_one] using forward 1
      · simpa only [oneRateRetainedSlots_two] using forward 2
      · by_cases kept : i ∈ range R.oldNode
        · obtain ⟨u, rfl⟩ := kept
          simpa only [oneRateRetainedSlots_stableRatioIndex] using forward (stableRatioIndex u)
        · rw [repeats i kept]
          simpa only [oneRateRetainedSlots_zero] using forward 0
  change (↑((AddSubmonoid.closure (range generator)).map R.insertion.addMonoidHom) :
    Set (Retest.FlagExponent M)) = (AddSubmonoid.closure (range generator') : Set (Retest.FlagExponent M))
  rw [AddMonoidHom.map_mclosure]
  change (AddSubmonoid.closure (R.insertion.map '' range generator) : Set (Retest.FlagExponent M)) =
    (AddSubmonoid.closure (range generator') : Set (Retest.FlagExponent M))
  rw [generators]

#print axioms stableExponentMonoid_retest

end Hilbert16.OneRateLayers
