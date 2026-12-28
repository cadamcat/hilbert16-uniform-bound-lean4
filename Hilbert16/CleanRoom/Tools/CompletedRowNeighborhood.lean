import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Tools.AddedRows
/-! # Local ordinary row agreement on a cofinal reference sequence -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A property known eventually on every admitted regime holds in
an open neighborhood of every sufficiently late reference point.
The ordinary radius is chosen first, and the free room is intersected
with the actual admitted room. -/
theorem PacketRegimeWitness.eventually_interior_of_regimes (W : PacketRegimeWitness C)
    (p : Space (n+k) → Prop) (test : ∀ V : PacketRegimeWitness C, ∀ᶠ a in atTop, p (V.point a)) :
    ∀ᶠ a in atTop, W.point a ∈ interior {x | x ∈ C.realDomain ∧ p x} := by
  obtain ⟨r,hr,room⟩ := ordinary_free_box W p test 1
  have contO : Continuous (packetOrdinaryInput (n := n) (k := k)) :=
    continuous_pi fun i => continuous_apply (Fin.castAdd k i)
  have contF : Continuous (packetFreeInput (n := n) (k := k)) :=
    continuous_pi fun i => continuous_apply (Fin.natAdd n i)
  filter_upwards [room,W.ordinary_converges.eventually (ball_mem_nhds b hr)] with a h near
  rw [mem_interior_iff_mem_nhds]
  have ordinary : ∀ᶠ y in 𝓝 (W.point a), packetOrdinaryInput y ∈ ball b r :=
    (contO.tendsto (W.point a)).eventually (isOpen_ball.mem_nhds near)
  have free : ∀ᶠ y in 𝓝 (W.point a), packetFreeInput y ∈ ball (packetFreeInput (W.point a)) 1 :=
    (contF.tendsto (W.point a)).eventually (ball_mem_nhds _ one_pos)
  filter_upwards [C.realDomain_open.mem_nhds (W.admissible a),ordinary,free] with y hy ho hf
  refine ⟨hy,h y hy (fun j => ?_) (fun i => ?_)⟩
  · exact lt_of_le_of_lt (dist_le_pi_dist (packetOrdinaryInput y) b j) (mem_ball.mp ho)
  · have bound := (dist_le_pi_dist (packetFreeInput y) (packetFreeInput (W.point a)) i).trans_lt (mem_ball.mp hf)
    exact le_of_lt (by simpa only [Real.dist_eq,packetFreeInput] using bound)

/-- A row that is unchanged along every regime also agrees with its
ordinary representative at all independent inputs in a neighborhood
of the selected references. -/
theorem RowAlong.neighborhood {e : ℕ} {f : Space e → ℝ} {i : Fin m}
    (row : RowAlong C e f i) (W : PacketRegimeWitness C) :
    ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (W.point a), x ∈ C.realDomain ∧
      C.realBackgroundFunction x i = f (fun j => x (Fin.castAdd k (Fin.castLE row.choose j))) := by
  filter_upwards [PacketRegimeWitness.eventually_interior_of_regimes W
    (fun x => C.realBackgroundFunction x i = f (fun j => x (Fin.castAdd k (Fin.castLE row.choose j)))) row.choose_spec] with a ha
  exact mem_interior_iff_mem_nhds.mp ha

#print axioms PacketRegimeWitness.eventually_interior_of_regimes
#print axioms RowAlong.neighborhood

end Hilbert16.CleanRoom
