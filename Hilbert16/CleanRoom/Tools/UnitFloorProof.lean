import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Negligibility at a limiting regular unit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  (source : RootCertificate P A)

/-- The unit has a fixed positive lower bound in absolute value.
Consume one extra floor power to pay this constant.
Source: `05-elimination.tex:691–705`. -/
theorem unitFloor : UnitFloor source := by
  intro X i δ unit small nz
  obtain ⟨hz,ok,_,limit⟩ := unit
  let R := (X.history.packet (X.division i hz)).get ok
  let c := Germ.value ((R.core.tree.array true).coeff 0 : Germ (𝓝 X.b) ℂ)
  obtain ⟨ne,tends⟩ := limit true
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr ne
  have hn' : 0 < ‖c‖ / 2 := by linarith
  have normTends : Tendsto (fun a => ‖R.value (X.anchors.point a)‖) atTop (𝓝 ‖c‖) := by
    simpa only [Complex.norm_real] using tends.norm
  have lower := normTends.eventually (lt_mem_nhds (show ‖c‖ / 2 < ‖c‖ by linarith))
  have strict := δ.tends_zero.eventually (gt_mem_nhds hn')
  have res := X.history.packet_result _ (Option.some_get ok).symm
  have actual := (X.normalized i hz (Option.some_get ok).symm).2.2
  intro N
  filter_upwards [lower, strict, small (N+1), PacketFormula.result_tail X.slots X.anchors res] with a hl hf hsmall ha
  have fact : X.samples i a = X.leadingSize i nz a * R.value (X.anchors.point a) := actual _ ha
  rw [fact, norm_mul, pow_succ] at hsmall
  have bound : δ.value a ≤ ‖R.value (X.anchors.point a)‖ := (hf.trans hl).le
  exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans hsmall) (δ.positive a)

#print axioms unitFloor

end Hilbert16.CleanRoom.InductionCases
