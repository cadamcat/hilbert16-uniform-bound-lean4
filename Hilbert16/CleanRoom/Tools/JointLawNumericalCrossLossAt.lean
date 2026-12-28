import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestTerminalGerms
/-! # Numerical cross loss at a fixed comparison cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint

/-- A larger loss level and additive constant keep cutoff factor bounds when the
cost is nonnegative. -/
private theorem numericalLossFactorsAt_mono
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {U : UniformPacketBounds A E} {D : FixedSourceLossData A E U}
    {epsilon epsilon' c c' cost : ℝ}
    (hε : epsilon ≤ epsilon') (hc : c ≤ c') (hcost : 0 ≤ cost)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (h : NumericalLossFactorsAt U D epsilon c i sign j z cost) :
    NumericalLossFactorsAt U D epsilon' c' i sign j z cost := by
  have hbudget : epsilon * cost + c ≤ epsilon' * cost + c' :=
    add_le_add (mul_le_mul_of_nonneg_right hε hcost) hc
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun sign' α hα word hw hdom => (h1 sign' α hα word hw hdom).trans hbudget,
    fun sign' j' α l hl word hw hdem hdom => (h2 sign' j' α l hl word hw hdem hdom).trans hbudget,
    fun l word hw => (h3 l word hw).trans hbudget,
    fun r hr hb word hw => (h4 r hr hb word hw).trans hbudget⟩

/-- A larger loss level and additive constant keep join factor bounds when the
join cost is nonnegative. The join weight is unchanged. -/
private theorem numericalJoinLossFactorsAt_mono
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {U : UniformPacketBounds A E} {D : FixedSourceLossData A E U}
    {epsilon epsilon' c c' w : ℝ}
    (hε : epsilon ≤ epsilon') (hc : c ≤ c')
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (hjoin : 0 ≤ (A.test i).path.joinCost j z.re)
    (h : NumericalJoinLossFactorsAt U D epsilon c w i sign j z) :
    NumericalJoinLossFactorsAt U D epsilon' c' w i sign j z := by
  have hbudget : epsilon * (A.test i).path.joinCost j z.re + c ≤
      epsilon' * (A.test i).path.joinCost j z.re + c' :=
    add_le_add (mul_le_mul_of_nonneg_right hε hjoin) hc
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr hb word hw hcol => by
      linarith [h1 r hr hb word hw hcol, hbudget],
    fun r hr hj word hw hdom => (h2 r hr hj word hw hdom).trans hbudget,
    JoinFactorsBoundedAt.mono h3 hbudget⟩

/-- On a room, every band's join cost is nonnegative: the rooms share a start,
and past that start every rate is positive. -/
private theorem path_joinCost_nonneg
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (band j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign band).domain) :
    0 ≤ T.path.joinCost j z.re := by
  have hstartBand : (T.geometry.room sign band).start < z.re := hz.1
  have hstart : (T.geometry.room sign j).start < z.re := by
    rw [T.geometry.common_start sign j]
    rw [← T.geometry.common_start sign band]
    exact hstartBand
  have hrate : 0 < T.path.rate j z.re := T.geometry.rates_positive sign j z.re hstart
  exact div_nonneg (Real.exp_pos _).le hrate.le

/-- Increasing the additive constant and strengthening readiness preserves
the numerical cross loss at a fixed source and join weight. -/
theorem numericalCrossLossAt_mono
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cf Cs : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι}
    {Ef : ∀ i, PacketEvaluation Cf (A.test i)} {Es : ∀ i, PacketEvaluation Cs (A.test i)}
    {Uf : UniformPacketBounds A Ef} {Df : FixedSourceLossData A Ef Uf}
    {Us : UniformPacketBounds A Es} {src : PacketSourceIndex Us}
    {H H' : RateThreshold m} {eta c c' w : ℝ}
    (loss : NumericalCrossLossAt Uf Df src H eta c w) (hc : c ≤ c')
    (ready : ∀ u, H'.Ready (A.test src.member).path u → H.Ready (A.test src.member).path u) :
    NumericalCrossLossAt Uf Df src H' eta c' w := by
  refine ⟨?_, ?_⟩
  · intro hn z hz cut
    have room := PacketSourceIndex.mem_room_of_mem_active hz
    have cost := (src.term.cost_positive z room (PacketSourceIndex.ready_of_mem_active hz) hz.2).le
    exact numericalLossFactorsAt_mono le_rfl hc cost (loss.1 hn z hz (ready z.re cut))
  · intro j hj z hz cut
    exact numericalJoinLossFactorsAt_mono le_rfl hc
      (path_joinCost_nonneg (A.test src.member) src.sign src.band j
        (PacketSourceIndex.mem_room_of_mem_active hz)) (loss.2 j hj z hz (ready z.re cut))

#print axioms numericalCrossLossAt_mono
end Hilbert16.FrameMaps
