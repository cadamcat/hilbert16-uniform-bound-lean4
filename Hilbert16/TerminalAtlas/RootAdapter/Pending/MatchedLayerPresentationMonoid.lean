import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.Pending.LayerClockPrimary
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedLayerSlotExponents
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateSlots
/-! # Exact transport of the layer presentation support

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
  {K : ScalarKernel a} {S : LayerSpec} {C : LayerCertificate K S}
  {A : PrimitiveFlagMap (.layer S C) D} {A' : PrimitiveFlagMap (.layer S C) D'}

/-- The extra ratio slots of a passive layer retest add no generators. -/
theorem layerExponentMonoid_retest (R : PrimitiveRetest A A')
    (lead : layerLeadNode A' = R.oldNode (layerLeadNode A)) :
    R.insertion.map '' layerExponentMonoid A = layerExponentMonoid A' := by
  classical
  let generator (t : Fin (m + 3)) := exponentOfCoordinates m (layerExponent A t)
  let generator' (t : Fin (M + 3)) := exponentOfCoordinates M (layerExponent A' t)
  have retained (t : Fin (m + 3)) :
      generator' (oneRateRetainedSlots R.oldNode t) = R.insertion.map (generator t) := by
    change exponentOfCoordinates M (layerExponent A' (oneRateRetainedSlots R.oldNode t)) = _
    rw [layerExponent_retest_retained R lead, exponentOfCoordinates_coordinates]
  have row := (retest_primary_clock R 0 (layer_clock_primary A).choose_spec
    (layer_clock_primary A').choose_spec).1
  change (layerPrimary A').coefficient =
    exponentCoordinates M (R.insertion.map (exponentOfCoordinates m (layerPrimary A).coefficient)) at row
  have repeats (i : Fin M) (outside : i ∉ range R.oldNode) : generator' (layerRatioIndex i) = generator' 0 := by
    have zero : (layerPrimary A').coefficient i = 0 :=
      (congrFun row i).trans (R.exponent_zero_elsewhere _ _ outside)
    have large : 3 ≤ (layerRatioIndex i).val := by
      change 3 ≤ i.val + 3
      omega
    have slot : layerRatioNode (layerRatioIndex i) large = i := Fin.ext (by
      change i.val + 3 - 3 = i.val
      omega)
    have notZero : (layerRatioIndex i).val ≠ 0 := by
      change i.val + 3 ≠ 0
      omega
    have notOne : (layerRatioIndex i).val ≠ 1 := by
      change i.val + 3 ≠ 1
      omega
    have notTwo : (layerRatioIndex i).val ≠ 2 := by
      change i.val + 3 ≠ 2
      omega
    have used : ¬ LayerRatioUsed A' i := fun h => h.2 zero
    simp [generator', layerExponent, notZero, notOne, notTwo, large, slot, used]
  have generators : R.insertion.map '' range generator = range generator' := by
    ext e
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨oneRateRetainedSlots R.oldNode t, retained t⟩
    · rintro ⟨t, rfl⟩
      have forward (u : Fin (m + 3)) : generator' (oneRateRetainedSlots R.oldNode u) ∈
          R.insertion.map '' range generator := ⟨generator u, ⟨u, rfl⟩, (retained u).symm⟩
      rcases oneRateSlot_cases t with rfl | rfl | rfl | ⟨i, rfl⟩
      · simpa only [oneRateRetainedSlots_zero] using forward 0
      · simpa only [oneRateRetainedSlots_one] using forward 1
      · simpa only [oneRateRetainedSlots_two] using forward 2
      · by_cases kept : i ∈ range R.oldNode
        · obtain ⟨u, rfl⟩ := kept
          simpa only [oneRateRetainedSlots_layerRatioIndex] using forward (layerRatioIndex u)
        · rw [repeats i kept]
          simpa only [oneRateRetainedSlots_zero] using forward 0
  change (↑((AddSubmonoid.closure (range generator)).map R.insertion.addMonoidHom) :
    Set (Retest.FlagExponent M)) = (AddSubmonoid.closure (range generator') : Set (Retest.FlagExponent M))
  rw [AddMonoidHom.map_mclosure]
  change (AddSubmonoid.closure (R.insertion.map '' range generator) : Set (Retest.FlagExponent M)) =
    (AddSubmonoid.closure (range generator') : Set (Retest.FlagExponent M))
  rw [generators]

#print axioms layerExponentMonoid_retest

end Hilbert16.OneRateLayers
