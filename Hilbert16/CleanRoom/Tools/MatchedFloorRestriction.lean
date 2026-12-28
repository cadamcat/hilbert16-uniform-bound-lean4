import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.MatchedThicknessFloorValue
import Hilbert16.CleanRoom.Tools.MatchedThicknessInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.Retest.PrefixSupport
/-! # The initial room on the matched reference sequence

A permitted realization includes a common subsequence of the chosen
active hits. Restrict its flag to that subsequence before applying the
initial-room theorem. Reading the resulting chart on the unselected
extension preserves all added background functions and widths.
Source: `05-elimination.tex:636–673,710–729,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X W : Endpoint source}

/-- The selected flag retains its actual ordinary and scale functions
and samples them at the common reference times. -/
def restrictExtension {m k n : ℕ} {F : FlagSignature m k} {G : OrdinaryFlag F n}
    (S : FlagSaturation G) (a : ℕ → ℕ) (ha : StrictMono a) : FlagSaturation G where
  scaleCount := S.scaleCount
  freeCount := S.freeCount
  ordinaryCount := S.ordinaryCount
  signature := S.signature
  flag := restrictFlag S.flag a ha
  subsequence := S.subsequence ∘ a
  strictMono := S.strictMono.comp ha
  oldNode := S.oldNode
  old_scale q i := S.old_scale (a q) i
  old_dependent := S.old_dependent
  old_background q i h := S.old_background (a q) i h
  old_coefficient := S.old_coefficient
  no_new_old_terms := S.no_new_old_terms
  saturated := S.saturated.reindex a ha
  retainedOrdinary := S.retainedOrdinary
  retained_values q i := S.retained_values (a q) i

def restrictPlan (R : FloorPlan X) (a : ℕ → ℕ) (ha : StrictMono a) : FloorPlan X where
  extension := restrictExtension R.extension a ha
  free := R.free
  preserves := R.preserves
  ordinary := R.ordinary
  retained := R.retained
  centered := R.centered
  exponent := R.exponent
  strict := R.strict
  remainder := R.remainder

/-- Restricting the extension takes the corresponding width subsequence. -/
theorem restrictPlan_value (R : FloorPlan X) (a : ℕ → ℕ) (ha : StrictMono a) (q : ℕ) :
    (restrictPlan R a ha).value q = R.value (a q) := by
  unfold value unit
  simp only [restrictPlan,restrictExtension,restrictFlag,Function.comp_apply]
  cases R.remainder <;> rfl

theorem restrictPlan_subsequence (R : FloorPlan X) (a : ℕ → ℕ) (ha : StrictMono a) :
    (restrictPlan R a ha).extension.subsequence = R.extension.subsequence ∘ a := rfl

theorem restrictPlan_width (R : FloorPlan X) (a : ℕ → ℕ) (ha : StrictMono a) :
    (restrictPlan R a ha).width = R.width := by
  unfold width
  simp only [restrictPlan]
  cases R.remainder <;> rfl

theorem restrictPlan_widthAt (R : FloorPlan X) (a : ℕ → ℕ) (ha : StrictMono a) (d : ℕ) :
    (restrictPlan R a ha).widthAt d = R.widthAt d := by
  unfold widthAt
  simp only [restrictPlan]
  cases R.remainder <;> rfl

/-- The permitted witness gives the same primitive chart for the
restricted flag and the original numerical floor. -/
theorem restrictPlan_realizes (R : FloorPlan X) (B : Segment X X W) (δ : NumericalWidth)
    (a : ℕ → ℕ) (ha : StrictMono a) (ok : R.Realizes B δ) :
    (restrictPlan R a ha).Realizes B δ := by
  obtain ⟨lim,c,K,hc,hK,cmp⟩ := ok
  refine ⟨(lim.comp ha.tendsto_atTop).congr (fun q => (restrictPlan_value R a ha q).symm),c,K,hc,hK,?_⟩
  simpa only [restrictPlan_value,restrictPlan_subsequence,Function.comp_apply] using ha.tendsto_atTop.eventually cmp

theorem restrictPlan_reference (R : FloorPlan X) (a : ℕ → ℕ) (ha : StrictMono a) (q : ℕ) :
    (fun j : Fin (R.restrictPlan a ha).extension.freeCount =>
      (R.restrictPlan a ha).extension.flag.sequence.scale q ((R.restrictPlan a ha).extension.signature.freeNode j)) =
    (fun j : Fin R.extension.freeCount => R.extension.flag.sequence.scale (a q) (R.extension.signature.freeNode j)) := rfl

#print axioms restrictPlan_value
#print axioms restrictPlan_realizes
#print axioms restrictPlan_width
#print axioms restrictPlan_reference

end Hilbert16.CleanRoom.FloorPlan
