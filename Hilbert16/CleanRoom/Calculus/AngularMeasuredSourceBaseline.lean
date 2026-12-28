import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMeasuredRectanglePayment
/-! # The measured payment of a source baseline

The product of a source's precision and its baseline multiplier
pays any estimate at that precision on its baseline. This applies to
the actual source on the proxy domain. Source: 03-separation.tex:584–700.
-/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The measured physical floor on the selected source pays its full baseline. -/
theorem le_measured_proxy_source_cost_of_baseline (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {q : Fin (G.packet i sign).sourceCount} {z : ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (active : ((G.packet i sign).source q).value z ≠ 0) {r x : ℝ}
    (floor : r ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).costLower)
    (base : x ≤ ((G.packet i sign).source q).mechanism.baseline sign (A.test i) z)
    (x0 : 0 ≤ x) (r0 : 0 ≤ r) :
    r * x ≤ ((G.packet i sign).source q).precision * ((G.packet i sign).source q).cost z := by
  let source := (G.packet i sign).source q
  have ready := B.far.packet_ready i z.re (B.ready i z ⟨sign, hz⟩)
  have cost := source.cost_comparison z ((G.packet i sign).source_in_band q active) ready active
  calc
    r * x ≤ r * source.mechanism.baseline sign (A.test i) z := mul_le_mul_of_nonneg_left base r0
    _ ≤ (source.precision * source.costLower) * source.mechanism.baseline sign (A.test i) z :=
      mul_le_mul_of_nonneg_right floor (x0.trans base)
    _ ≤ source.precision * source.cost z := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left cost source.precision_positive.le

#print axioms le_measured_proxy_source_cost_of_baseline

end Hilbert16.CleanRoom
