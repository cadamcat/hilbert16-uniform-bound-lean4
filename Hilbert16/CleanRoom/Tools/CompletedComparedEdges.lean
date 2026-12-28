import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Tools.CompletedResidualEdges
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # The uniform background edge test on a common real room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T U : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d+1) → RealPacketField T F n b} {Z : Fin (d+1) → RealPacketField U F n b}
  {B : PacketRegimeWitness (Y 0).core} {D : PacketRegimeWitness (Z 0).core}
  {ξ : Fin (n+k)} {i : Fin m}

set_option maxHeartbeats 6000000 in
/-- Uniform local admission of the new real room in the old one
pays the absence of a retained background edge on the new
reference sequence. The background identity follows from the
actual real scales and their triangular dependency, and equality
on the smaller open ball pays the partial derivative. -/
theorem CommonAlong.noBackgroundEdge_on_tracking (common : CommonAlong Y Z)
    {s : ℕ → ℕ} (hs : StrictMono s) (track : Tracks B.point b D.point s)
    (dep : i ∉ range F.freeNode)
    (admission : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ a in atTop, ∀ x ∈ (Z 0).core.realDomain,
      dist x (D.point a) < ρ → x ∈ (Y 0).core.realDomain)
    (edge : noBackgroundEdge B.point (Y 0).core.realDomain ξ
      (fun x => (Y 0).core.realBackgroundFunction x i)) :
    noBackgroundEdge D.point (Z 0).core.realDomain ξ (fun x => (Z 0).core.realBackgroundFunction x i) := by
  let test (x : Space (n+k)) := x ∈ (Y 0).core.realDomain →
    (∀ i, (Y i).value x = (Z i).value x) ∧ (Y 0).scale x = (Z 0).scale x
  obtain ⟨r,hr,room⟩ := ordinary_free_box D test common 1
  obtain ⟨ρ,hρ,inside⟩ := admission
  obtain ⟨r₀,hr₀,zero⟩ := edge.on_tracking hs (track.tendsto_sub B.ordinary_converges)
  let ε := min (r/2) (min ρ (min r₀ 1))
  have hε : 0 < ε := lt_min (half_pos hr) (lt_min hρ (lt_min hr₀ one_pos))
  refine ⟨ε,hε,?_⟩
  filter_upwards [room,inside,zero,D.ordinary_converges.eventually (ball_mem_nhds b (half_pos hr))] with a compare oldRoom vanish close
  have eq (y : Space (n+k)) (hy : y ∈ (Z 0).core.realDomain) (near : dist y (D.point a) < ε) :
      (Y 0).core.realBackgroundFunction y i = (Z 0).core.realBackgroundFunction y i := by
    have old : y ∈ (Y 0).core.realDomain := oldRoom y hy (near.trans_le (by dsimp [ε]; exact (min_le_right _ _).trans (min_le_left _ _)))
    have ordinary (j : Fin n) : dist (y (Fin.castAdd k j)) (b j) < r := by
      have h₁ := (dist_le_pi_dist y (D.point a) (Fin.castAdd k j)).trans_lt (near.trans_le (min_le_left _ _))
      have h₂ := (dist_le_pi_dist (packetOrdinaryInput (D.point a)) b j).trans_lt (mem_ball.mp close)
      have bound := (dist_triangle (y (Fin.castAdd k j)) (D.point a (Fin.castAdd k j)) (b j))
        |>.trans_lt (add_lt_add h₁ h₂)
      simpa only [add_halves] using bound
    have free (j : Fin k) : |y (Fin.natAdd n j) - D.point a (Fin.natAdd n j)| ≤ 1 := by
      have bound := (dist_le_pi_dist y (D.point a) (Fin.natAdd n j)).trans_lt near
      exact (by simpa only [Real.dist_eq] using bound.le : |y (Fin.natAdd n j)-D.point a (Fin.natAdd n j)| ≤ ε).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have scales := (compare y hy ordinary free old).2
    rw [RealPacketField.scale_eq_real _ _ old,RealPacketField.scale_eq_real _ _ hy] at scales
    have first := Target.dependent (Y 0).core y old i dep
    have second := Target.dependent (Z 0).core y hy i dep
    rw [scales] at first
    linarith
  intro x hx near
  have old := oldRoom x hx (near.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have localEq : (fun y => (Y 0).core.realBackgroundFunction y i) =ᶠ[𝓝 x]
      fun y => (Z 0).core.realBackgroundFunction y i := by
    filter_upwards [(Z 0).core.realDomain_open.mem_nhds hx,isOpen_ball.mem_nhds (mem_ball.mpr near)] with y hy hn
    exact eq y hy (mem_ball.mp hn)
  rw [← localEq.fderiv_eq]
  exact vanish x old (near.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))

#print axioms CommonAlong.noBackgroundEdge_on_tracking

end Hilbert16.CleanRoom.Stage
