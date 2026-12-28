import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorPowers
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RegularFloors
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.MatchedWidthPowers
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Visibility of the retained leading size on the realized width

The active leading factor was chosen visible on its own completed
clock. The matched numerical realization and any allowable regular
unit on the same monomial preserve a single lower power of its
leading size. Source: `05-elimination.tex:593–605,636–649,687–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V J : Endpoint source} {B : Segment X I V} {R : FloorPlan I} {δ : NumericalWidth}

/-- The selected visible leading size has a lower power of the
current regular width at every late matched input. -/
theorem Realizes.visible_matched_unit (h : R.Realizes B δ) (strict : StrictMono B.index)
    (f : ℕ → ℝ) (visible : Visible (alongFloor δ B.index strict) f)
    (u v : ℕ → ℕ) (hu : StrictMono u) (hv : StrictMono v)
    (clock : ∀ a, R.extension.subsequence (u a) = I.indexAt V B.earlier (v a))
    (old new : StageWidth J) (reg : old.Regular J) (reg' : new.Regular J)
    (same : new.exponent = old.exponent)
    (value : ∀ᶠ a in atTop, old.current J (J.anchors.point a) = R.value (u a)) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ a in atTop, new.current J (J.anchors.point a) ^ K ≤ |f (v a)| := by
  obtain ⟨_,N,_,hN,powers⟩ := h.powers
  obtain ⟨L,hL,lower⟩ := visible
  refine ⟨2 * N * L,by positivity,?_⟩
  filter_upwards [hu.tendsto_atTop.eventually powers,hv.tendsto_atTop.eventually lower,
    reg'.square_le reg same,value] with a ha lead scale eq
  have compare : R.value (u a) ^ N ≤ δ.value (B.index (v a)) := by
    change R.value (u a) ^ N ≤ δ.value (B.clock (I.indexAt V B.earlier (v a)))
    rw [← clock a]
    exact ha.2
  rw [eq] at scale
  rw [pow_mul,pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg (sq_nonneg _) _) (pow_le_pow_left₀ (sq_nonneg _) scale N) L).trans
    ((pow_le_pow_left₀ (pow_nonneg (R.positive _).le _) compare L).trans lead)

#print axioms Realizes.visible_matched_unit

end Hilbert16.CleanRoom.FloorPlan
