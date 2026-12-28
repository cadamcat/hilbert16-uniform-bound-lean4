import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
/-! # Growth of a chart response under smaller demands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

/-- Copying the numerical controls from the public request makes a smaller
demand a growth extension and leaves its growth shape unchanged.
Source: `03-separation.tex:91–105`,
`04-calculus.tex:46–77,288–310`. -/
theorem labelGrowth_of_growthExtensions
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R L S : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b S ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {K : PacketRequest m n k b → ℝ}
    (same : ∀ L L', L.SameGrowthShape L' → K L = K L')
    (extensions : ∀ L, L.GrowthExtension R → PacketLabelGrowth A E L (K L))
    (refines : L.Refines R) : PacketLabelGrowth A E L (K L) := by
  let L' := { R with
    labels := L.labels
    domainUses := L.domainUses
    transitions := L.transitions
    derivatives := L.derivatives
    derivatives_sublist := L.derivatives_sublist }
  have shape : L.SameGrowthShape L' := ⟨rfl, rfl, rfl, rfl⟩
  rcases refines with ⟨labels, _, derivatives, uses, _, _, transitions, _, _, _, _, _, _, _⟩
  have refines' : L'.Refines R :=
    ⟨labels, Finset.Subset.rfl, derivatives, uses, le_rfl, fun _ => le_rfl, transitions,
      Finset.Subset.rfl, le_rfl, le_rfl, le_rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩
  have extension : L'.GrowthExtension R :=
    ⟨refines', rfl, derivatives, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have growth := extensions L' extension
  rw [same L' L shape.symm] at growth
  exact PacketLabelGrowth.of_sameShape shape growth

/-- A planned response supplies the datum's growth constant for any smaller
demand. Source: `03-separation.tex:91–105`, `04-calculus.tex:46–77,288–310`. -/
theorem plannedResponse_growth_of_refines
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (D : PacketData C)
    (R : PacketRequest m n k b) {ι : Type} (A : ControlledPacketTests F b (D.plan R).working ι)
    (cover : A.Covers (D.plan R).comparisons) (rooms : D.familyRooms R ι A)
    (seed : ∀ i, PacketFlagEvaluation C (A.test i))
    (L : PacketRequest m n k b) (refines : L.Refines R) :
    let O := D.planned_response R ι A cover rooms seed
    PacketLabelGrowth O.family O.evaluation L (D.uniform_forward_anchors.growthBound L) :=
  labelGrowth_of_growthExtensions D.uniform_forward_anchors.growthBound_sameShape
    (D.planned_growth R ι A cover rooms seed) refines

#print axioms plannedResponse_growth_of_refines

end Hilbert16.OneRateLayers
