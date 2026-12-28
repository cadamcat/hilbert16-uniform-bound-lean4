import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Complex neighbourhoods with a prescribed real part

The points whose real part lies in an open real room form a neighbourhood of every point of the room. The real input
over a strip test with values in such a neighbourhood, on a ray of free inputs of a chart, lies in the real room of the
chart. Source: `02-flags.tex:33–71`; `04-calculus.tex:36–57,675–687`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {ι : Type}

/-- Points whose real part lies in an open real room. -/
theorem realPart_neighbourhood {r : ℕ} {c : Space r} {U : Set (Space r)} (opened : IsOpen U) (inside : c ∈ U) :
    IsOpen {z : ComplexSpace r | (fun j => (z j).re) ∈ U} ∧
      complexify c ∈ {z : ComplexSpace r | (fun j => (z j).re) ∈ U} ∧
      ∀ x : Space r, complexify x ∈ {z : ComplexSpace r | (fun j => (z j).re) ∈ U} → x ∈ U := by
  have continuous : Continuous fun z : ComplexSpace r => fun j => (z j).re := by fun_prop
  have back (x : Space r) : (fun j => (complexify x j).re) = x := by funext j; simp [complexify]
  refine ⟨opened.preimage continuous, ?_, fun x hx => ?_⟩
  · change (fun j => (complexify c j).re) ∈ U
    rwa [back]
  · change (fun j => (complexify x j).re) ∈ U at hx
    rwa [back] at hx

/-- The real input over a far point lies in the real room of the chart. -/
theorem freePathInput_mem {near : Set (ComplexSpace n)} (N : RealNeighbourhood C near) {O : StripTests n b ι}
    {box : Set (ComplexSpace n)} (inside : box ⊆ near)
    (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box) {P : FreePath F} {lower : ℝ}
    (ray : FreeRay C P lower) (i : ι) {t : ℝ} (past : lower < t) :
    freePathInput P (O.reference i) t ∈ C.realDomain := by
  have strip : (t : ℂ) ∈ interpolationStrip O.width := by
    change |(t : ℂ).im| < O.width
    simpa using O.width_positive
  have hit := inside (range i strip)
  have read : O.value i (t : ℂ) = complexify (O.reference i t) := O.real_value i t
  rw [read] at hit
  refine (C.real_domain_product _).mpr ⟨?_, ?_⟩
  · simpa only [freePathInput, Fin.append_left] using N.real _ hit
  · simpa only [freePathInput, Fin.append_right] using ray t past

#print axioms realPart_neighbourhood
#print axioms freePathInput_mem

end Hilbert16.CleanRoom
