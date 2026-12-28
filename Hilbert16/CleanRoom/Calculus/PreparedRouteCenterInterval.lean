import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The real interval between the prepared center and physical hit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.PreparedRegularStep

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {later : LaterWordsFamily}
  {idx : Fin 1 → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
  (step : PreparedRegularStep (@later m n k b) (Stage.system Y idx ready reg) Y B)

def centerDisplacement (a : ℕ) : ℝ :=
  (B.point (step.clock a) - step.centerInput a) (Fin.castAdd k (Fin.last n))

/-- The selected physical hit differs from the graph input only at the
last ordinary coordinate. Source: `05-elimination.tex:737–766`. -/
theorem center_line_hit (a : ℕ) :
    coordinateLine (Fin.castAdd k (Fin.last n)) (step.centerInput a) 1
      (step.centerDisplacement a) = B.point (step.clock a) := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i =>
      have ne : Fin.castAdd k (Fin.castAdd 1 i) ≠ Fin.castAdd k (Fin.last n) := by
        intro eq
        have h : i.val = n := congrArg Fin.val eq
        exact (Nat.ne_of_lt i.isLt) h
      simp only [coordinateLine, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne ne,
        smul_eq_mul, one_mul, mul_zero, add_zero, step.centerInput_retained]
    | right i =>
      have last : Fin.natAdd n i = Fin.last n := by
        have : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      rw [last]
      simp only [coordinateLine, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, one_mul, mul_one, centerDisplacement, Pi.sub_apply]
      ring
  | right j =>
    have ne : Fin.natAdd (n + 1) j ≠ Fin.castAdd k (Fin.last n) := by
      intro eq
      have h : n + 1 + j.val = n := congrArg Fin.val eq
      omega
    simp only [coordinateLine, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne ne,
      smul_eq_mul, one_mul, mul_zero, add_zero, step.centerInput_free]

/-- Every point of the physical interval uses the very same old free
inputs. Source: `05-elimination.tex:737–766`. -/
theorem center_line_free (a : ℕ) (t : ℝ) :
    packetFreeInput (coordinateLine (Fin.castAdd k (Fin.last n)) (step.centerInput a) 1 t) =
      packetFreeInput (B.point (step.clock a)) := by
  funext j
  have ne : Fin.natAdd (n + 1) j ≠ Fin.castAdd k (Fin.last n) := by
    intro eq
    have h : n + 1 + j.val = n := congrArg Fin.val eq
    omega
  simp only [packetFreeInput, coordinateLine, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne ne,
    smul_eq_mul, one_mul, mul_zero, add_zero, step.centerInput_free]

private theorem coordinate_line_mem_segment {D : ℕ} (j : Fin D) (x : Space D)
    {t h : ℝ} (ht : t ∈ uIcc (0 : ℝ) h) :
    coordinateLine j x 1 t ∈ segment ℝ x (coordinateLine j x 1 h) := by
  rw [← segment_eq_uIcc] at ht
  obtain ⟨α, β, ha, hb, sum, eq⟩ := ht
  simp only [smul_zero, zero_add, smul_eq_mul] at eq
  refine ⟨α, β, ha, hb, sum, ?_⟩
  funext l
  simp only [coordinateLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [← eq]
  linear_combination x l * sum

set_option maxHeartbeats 900000 in
/-- The actual graph displacement gives an interval lying in any
fixed ordinary neighborhood eventually.
Source: `04-calculus.tex:561–586,675–687`; `05-elimination.tex:737–784`. -/
theorem center_line_near
    (zeroLimit : ∀ i, Tendsto (fun a => (Y (idx i)).value (B.point a)) atTop (𝓝 0)) :
    Tendsto step.centerDisplacement atTop (𝓝 0) ∧
      Tendsto (fun a => packetOrdinaryInput (step.centerInput a)) atTop (𝓝 (Fin.append b u)) ∧
      ∀ r : ℝ, 0 < r → ∀ᶠ a in atTop, ∀ t ∈ uIcc (0 : ℝ) (step.centerDisplacement a),
        packetOrdinaryInput (coordinateLine (Fin.castAdd k (Fin.last n)) (step.centerInput a) 1 t) ∈
          ball (Fin.append b u) r := by
  let L : Space ((n + 1) + k) →L[ℝ] Space (n + 1) := coordinateSelector (Fin.castAdd k)
  have old : Tendsto (fun a => packetOrdinaryInput (B.point (step.clock a))) atTop
      (𝓝 (Fin.append b u)) := B.ordinary_converges.comp step.strict.tendsto_atTop
  have close := step.centerInput_sub_tends zeroLimit
  have sub := (L.continuous.tendsto 0).comp close
  rw [map_zero] at sub
  have center : Tendsto (fun a => packetOrdinaryInput (step.centerInput a)) atTop
      (𝓝 (Fin.append b u)) := by
    have diff := old.sub sub
    rw [sub_zero] at diff
    refine diff.congr fun a => ?_
    change L (B.point (step.clock a)) - L (B.point (step.clock a) - step.centerInput a) =
      L (step.centerInput a)
    rw [map_sub]
    abel
  refine ⟨tendsto_pi_nhds.mp close _, center, fun r hr => ?_⟩
  filter_upwards [old.eventually (ball_mem_nhds _ hr), center.eventually (ball_mem_nhds _ hr)] with a oldMem centerMem
  intro t ht
  let U := L ⁻¹' ball (Fin.append b u) r
  have convex : Convex ℝ U := (convex_ball (Fin.append b u) r).linear_preimage L.toLinearMap
  have left : step.centerInput a ∈ U := centerMem
  have right : B.point (step.clock a) ∈ U := oldMem
  have mem := coordinate_line_mem_segment (Fin.castAdd k (Fin.last n)) (step.centerInput a) ht
  rw [step.center_line_hit a] at mem
  exact convex.segment_subset left right mem

#print axioms center_line_hit
#print axioms center_line_free
#print axioms center_line_near

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.PreparedRegularStep
