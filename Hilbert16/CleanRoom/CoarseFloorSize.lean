import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorPowers
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RegularFloors
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedLeadingSize
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # A negligible leading monomial after floor realization

At the common input the prescribed realization and any other
regular unit times the same monomial dominate powers of each
other. A negligible leading monomial remains negligible for the
new width without dividing the scalar by this leading monomial.
Source: `05-elimination.tex:593–605,636–649,687–705`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X J : Endpoint source}
  {p : Retention X J} {t : ℕ → ℕ} {i : Fin (X.d + 1)}
  {v w : StageWidth J} {R : FloorPlan X} {δ : NumericalWidth}

theorem FloorPlan.Realizes.negligible_leading (realizes : R.Realizes (Segment.identity X) δ)
    (clock : StrictMono t) (start : p.Starts (R.extension.subsequence ∘ t))
    (old : v.Regular J) (value : ∀ᶠ a in atTop, v.current J (J.anchors.point a) = R.value (t a))
    (new : w.Regular J) (same : w.exponent = v.exponent)
    (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (small : FloorNegligible δ (X.leadingSize i nz)) :
    ∃ nz' : ¬ (J.slots (p.slot i)).core.tree.array.IsZero,
      ∀ M : ℕ, ∀ᶠ a in atTop,
        |J.leadingSize (p.slot i) nz' a| ≤ w.current J (J.anchors.point a) ^ M := by
  obtain ⟨nz', read⟩ := start.leading_size nz
  refine ⟨nz', fun M => ?_⟩
  filter_upwards [read, clock.tendsto_atTop.eventually (realizes.negligible small (2 * M)),
    old.square_le new same.symm, value] with a eq bound comp value
  rw [eq]
  rw [pow_mul, ← value] at bound
  exact bound.trans (pow_le_pow_left₀ (sq_nonneg _) comp M)

#print axioms FloorPlan.Realizes.negligible_leading

end Hilbert16.CleanRoom
