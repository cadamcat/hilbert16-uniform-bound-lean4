import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CoarseFloorSize
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorPowers
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RegularFloors
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Negligibility on the common active reference sequence

The completed coordinate is negligible on its own selected clock.
Every matched realized floor and each regular multiplier of its fixed
monomial preserve all the power bounds on that clock.
Source: `05-elimination.tex:636–649,710–729,875–899`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V J : Endpoint source}
  {B : Segment X I V} {R : FloorPlan I} {δ : NumericalWidth}

/-- The selected sequence must be exactly the sequence used for the
numerical comparison. Negligibility need only hold on the active hits. -/
theorem Realizes.negligible_matched (h : R.Realizes B δ)
    (hits : B.Hits) (f : ℕ → ℝ)
    (small : FloorNegligible (alongFloor δ B.index hits.strict) f)
    (u v : ℕ → ℕ) (hu : StrictMono u) (hv : StrictMono v)
    (clock : ∀ a, R.extension.subsequence (u a) = I.indexAt V B.earlier (v a))
    (M : ℕ) : ∀ᶠ a in atTop, |f (v a)| ≤ R.value (u a) ^ M := by
  obtain ⟨L,_,_,_,powers⟩ := h.powers
  filter_upwards [hu.tendsto_atTop.eventually powers, hv.tendsto_atTop.eventually (small (L * M))] with a ha hv
  rw [Real.norm_eq_abs, pow_mul] at hv
  have compare : δ.value (B.index (v a)) ^ L ≤ R.value (u a) := by
    change δ.value (B.clock (I.indexAt V B.earlier (v a))) ^ L ≤ R.value (u a)
    rw [← clock a]
    exact ha.1
  exact hv.trans (pow_le_pow_left₀ (pow_pos (δ.positive _) _).le compare _)

/-- On a chart of the matched floor, all allowable regular units
preserve the negligibility of the completed coordinate. -/
theorem Realizes.negligible_matched_unit (h : R.Realizes B δ)
    (hits : B.Hits) (f : ℕ → ℝ)
    (small : FloorNegligible (alongFloor δ B.index hits.strict) f)
    (u v : ℕ → ℕ) (hu : StrictMono u) (hv : StrictMono v)
    (clock : ∀ a, R.extension.subsequence (u a) = I.indexAt V B.earlier (v a))
    (old new : StageWidth J) (reg : old.Regular J) (reg' : new.Regular J)
    (same : new.exponent = old.exponent)
    (value : ∀ᶠ a in atTop, old.current J (J.anchors.point a) = R.value (u a))
    (M : ℕ) : ∀ᶠ a in atTop, |f (v a)| ≤ new.current J (J.anchors.point a) ^ M := by
  filter_upwards [h.negligible_matched hits f small u v hu hv clock (2 * M),
    reg.square_le reg' same.symm,value] with a bound comp eq
  rw [pow_mul, ← eq] at bound
  exact bound.trans (pow_le_pow_left₀ (sq_nonneg _) comp M)

#print axioms Realizes.negligible_matched
#print axioms Realizes.negligible_matched_unit

end Hilbert16.CleanRoom.FloorPlan
