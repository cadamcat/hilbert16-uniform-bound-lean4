import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.UnboundedResponse
import Hilbert16.CleanRoom.Tools.UnboundedResponseMembers
import Hilbert16.CleanRoom.Tools.UnboundedVisible
/-! # The visible scalar against the half transverse value at unbounded ratio

At unbounded ratio the leading size of the response is small against the power
of the transverse value, and the scalar is bounded by its leading size, since it
is a unit times its first monomial. So the scalar along the hits of the response
is small against the power of half the transverse value, along every strictly
increasing selection of the hits.
Source: `05-elimination.tex:818–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- At unbounded ratio the scalar along the hits is small against the power of
half the transverse value. Source: `05-elimination.tex:818–845`. -/
theorem unboundedRatio_sample_small {Z I E : Endpoint source} {C : Segment Z I E} (hits : C.Hits)
    {j : Fin (Z.d+1)} {l : ℕ} (hl : 0 < l) {w : ℕ → ℝ} {θ : NumericalWidth} (hθ : ∀ a, θ.value a = |w a|)
    {nz : ¬ (E.slots (C.outputSlot j hits.slots)).core.tree.array.IsZero}
    (unit : E.UnitAt (C.outputSlot j hits.slots)) (h : UnboundedRatio C hits j l w nz) :
    Tendsto (fun a => |Z.samples j (C.index a)| / (θ.value (C.index a) / 2) ^ (2*l)) atTop (𝓝 0) := by
  obtain ⟨B, hB, bound⟩ := unit_center_bound E (C.outputSlot j hits.slots) l hl unit nz
  have small := unboundedRatio_leading_small hl h
  have upper : Tendsto (fun a => (2 ^ (2*l) * B) *
      (E.leadingSize (C.outputSlot j hits.slots) nz a / |w (C.index a)| ^ (2*l))) atTop (𝓝 0) := by
    simpa using small.const_mul (2 ^ (2*l) * B)
  refine squeeze_zero' (Eventually.of_forall fun a => div_nonneg (abs_nonneg _)
    (pow_nonneg (div_nonneg (θ.positive _).le zero_le_two) _)) ?_ upper
  filter_upwards [bound, h 1 one_pos] with a hb hw
  have Lpos : 0 < E.leadingSize (C.outputSlot j hits.slots) nz a := Real.exp_pos _
  have wpos : 0 < |w (C.index a)| := by
    have r : 0 < E.leadingSize (C.outputSlot j hits.slots) nz a ^ (1 / (2 * (l : ℝ))) :=
      Real.rpow_pos_of_pos Lpos _
    linarith
  have wne : |w (C.index a)| ≠ 0 := wpos.ne'
  have hs : |Z.samples j (C.index a)| ≤ B * E.leadingSize (C.outputSlot j hits.slots) nz a := by
    rw [← Segment.samples_hit C hits j a, ← centerScale_pow E _ nz hl a]
    exact hb
  rw [hθ (C.index a)]
  have e : |Z.samples j (C.index a)| / (|w (C.index a)| / 2) ^ (2*l) =
      2 ^ (2*l) * |Z.samples j (C.index a)| / |w (C.index a)| ^ (2*l) := by
    rw [div_pow]
    field_simp
  rw [e]
  calc 2 ^ (2*l) * |Z.samples j (C.index a)| / |w (C.index a)| ^ (2*l)
      ≤ 2 ^ (2*l) * (B * E.leadingSize (C.outputSlot j hits.slots) nz a) / |w (C.index a)| ^ (2*l) := by
        gcongr
    _ = (2 ^ (2*l) * B) * (E.leadingSize (C.outputSlot j hits.slots) nz a / |w (C.index a)| ^ (2*l)) := by
        ring

#print axioms unboundedRatio_sample_small

end Hilbert16.CleanRoom.InductionCases
