import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Tools.RegimeIndependentAdmissibility
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.Tools.StageCommonRealRoom
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common ordinary limiting equations of corresponding stages -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Tag Tag' : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {Z : Fin (d+1) → RealPacketField Tag' G N c}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Positive slots which agree on a common ordinary room along a
shared actual regime have identical ordinary limiting germs in both
signs. In particular the zero coefficients agree even when the
calculated packet objects differ. -/
theorem common_zero_coeff_of_ball (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (W : PacketRegimeWitness (Y 0).core) {s : ℕ → ℕ} (hs : StrictMono s)
    (points : B'.point = W.point ∘ s)
    (common : ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in atTop, ∀ t ∈ Metric.ball c r,
      ∀ᶠ y in 𝓝 (Fin.append t (packetFreeInput (B'.point q))),
        (∀ i, (Y i).value y = (Z i).value y) ∧ (Y 0).scale y = (Z 0).scale y)
    (i : Fin (d+1)) (sign : Bool) :
    ((Y i).core.tree.array sign).coeff 0 = ((Z i).core.tree.array sign).coeff 0 := by
  obtain ⟨r,hr,room⟩ := common
  obtain ⟨L⟩ := H.ordinary_limit i
  obtain ⟨L'⟩ := H'.ordinary_limit i
  have old := (H.packet_result (.base i) (show H.packet (.base i) = some (Y i) from rfl)).reanchor W
  have new := H'.packet_result (.base i) (show H'.packet (.base i) = some (Z i) from rfl)
  obtain ⟨r₁,hr₁,left⟩ := old.uniform_on_anchors L
  obtain ⟨r₂,hr₂,right⟩ := new.uniform_on_anchors L'
  have lim : L.value =ᶠ[𝓝 c] L'.value := by
    filter_upwards [Metric.ball_mem_nhds c (lt_min hr (lt_min hr₁ hr₂))] with u hu
    have near := lt_min_iff.mp (Metric.mem_ball.mp hu)
    have both := lt_min_iff.mp near.2
    have leftLim : Tendsto (fun q => (Y i).value (Fin.append u (packetFreeInput (W.point q)))) atTop (𝓝 (L.value u)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [left ε hε] with q hq
      exact (by simpa only [Real.dist_eq,StageHistory.value,PacketFormula.value,PacketFormula.eval] using hq u (Metric.mem_ball.mpr both.1))
    have rightLim : Tendsto (fun q => (Z i).value (Fin.append u (packetFreeInput (B'.point q)))) atTop (𝓝 (L'.value u)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [right ε hε] with q hq
      exact (by simpa only [Real.dist_eq,StageHistory.value,PacketFormula.value,PacketFormula.eval] using hq u (Metric.mem_ball.mpr both.2))
    have same : ∀ᶠ q in atTop, (Y i).value (Fin.append u (packetFreeInput (W.point (s q)))) =
        (Z i).value (Fin.append u (packetFreeInput (B'.point q))) := by
      filter_upwards [room] with q compare
      have eq := (compare u (Metric.mem_ball.mpr near.1)).self_of_nhds.1 i
      have read : B'.point q = W.point (s q) := congrFun points q
      rw [← read]
      exact eq
    exact tendsto_nhds_unique ((leftLim.comp hs.tendsto_atTop).congr' same) rightLim
  have germ : realCoefficientGerm L.value L.analytic_at = realCoefficientGerm L'.value L'.analytic_at := by
    apply (ComplexOrdinaryGerm.ofFun_eq_iff _ _).mpr
    exact lim.mono fun _ eq => congrArg Complex.ofReal eq
  exact (L.zero_coefficient sign).trans (germ.trans (L'.zero_coefficient sign).symm)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Positive slots which agree on a common ordinary room along a
shared actual regime have identical ordinary limiting germs in both
signs. In particular the zero coefficients agree even when the
calculated packet objects differ. -/
theorem common_real_zero_coeff (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (common : Stage.CommonRealRoom Y Z)
    (W : PacketRegimeWitness (Y 0).core) {s : ℕ → ℕ} (hs : StrictMono s)
    (points : B'.point = W.point ∘ s) (i : Fin (d+1)) (sign : Bool) :
    ((Y i).core.tree.array sign).coeff 0 = ((Z i).core.tree.array sign).coeff 0 := by
  obtain ⟨r,hr,room⟩ := common.anchor_ball W B' points
  exact H.common_zero_coeff_of_ball H' W hs points
    ⟨r,hr,Eventually.of_forall fun q t ht => (room q t ht).2.2⟩ i sign

/-- The same ordinary limiting coefficients are recovered under the
weaker comparison along every admitted regime. -/
theorem common_along_zero_coeff (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (common : Stage.CommonAlong Y Z)
    (W : PacketRegimeWitness (Y 0).core) {s : ℕ → ℕ} (hs : StrictMono s)
    (points : B'.point = W.point ∘ s) (i : Fin (d+1)) (sign : Bool) :
    ((Y i).core.tree.array sign).coeff 0 = ((Z i).core.tree.array sign).coeff 0 :=
  H.common_zero_coeff_of_ball H' W hs points (common.anchor_ball W B' points) i sign


#print axioms common_zero_coeff_of_ball
#print axioms common_real_zero_coeff
#print axioms common_along_zero_coeff

end StageHistory
end Hilbert16.CleanRoom
