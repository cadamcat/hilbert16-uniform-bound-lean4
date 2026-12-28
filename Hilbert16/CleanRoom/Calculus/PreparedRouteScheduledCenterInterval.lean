import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationBounds.TaylorAtoms
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The physical interval from the scheduled center to the selected hit -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}
variable {H : ScheduledPreparedChain source free Y B} {i : Fin (d+1)} {p l : ℕ}
  (C : ScheduledEvenCenter H i p l)

def centerInput (a : ℕ) := C.center.input (C.center.step.regime.point a)

theorem centerInput_free (a : ℕ) (j : Fin k) :
    C.centerInput a (Fin.natAdd (n + 1) j) = B.point (C.clock a) (Fin.natAdd (n + 1) j) := by
  have fixed : packetFreeInput (C.centerInput a) = packetFreeInput (B.point (C.clock a)) :=
    (C.center.input_limits.1 a).trans
      (congrArg (packetFreeInput (n := n+1) (k := k)) (C.sum.storedMap.exact_hit _))
  exact congrFun fixed j

theorem centerInput_retained (a : ℕ) (j : Fin n) :
    C.centerInput a (Fin.castAdd k (Fin.castAdd 1 j)) = B.point (C.clock a) (Fin.castAdd k (Fin.castAdd 1 j)) := by
  change realOrdinaryGraphInput (C.center.step.regime.point a)
      (C.center.step.branch.value (C.center.step.regime.point a)) (Fin.castAdd k (Fin.castAdd 1 j)) = _
  rw [C.projected]
  simp only [realOrdinaryGraphInput, eraseGraphState, packetOrdinaryInput, Fin.append_left]

/-- Pull the equation back to the original operand before reading its
vanishing derivative at the corrected input.
Source: `05-elimination.tex:737–748,765–781`. -/
theorem centerInput_gap (a : ℕ) :
    ambientJet (List.replicate (p-1) (Fin.castAdd k (Fin.last n))) (Y i).value (C.centerInput a) = 0 := by
  have hx := C.center.step.regime.admissible a
  have same := Hilbert16.EliminationBounds.ambientJet_congr_on
    (C.sum.stored 0).core.realDomain_open (List.replicate (p-1) (Fin.castAdd k (Fin.last n)))
    (C.sum.stored_old_value i) (C.center.input_admissible _ hx)
  exact same.symm.trans (C.center.derivative_zero _ hx)

def centerDisplacement (a : ℕ) : ℝ :=
  (B.point (C.clock a) - C.centerInput a) (Fin.castAdd k (Fin.last n))

/-- The selected physical hit differs from the graph input only at the
last ordinary coordinate. Source: `05-elimination.tex:737–766`. -/
theorem center_line_hit (a : ℕ) :
    coordinateLine (Fin.castAdd k (Fin.last n)) (C.centerInput a) 1
      (C.centerDisplacement a) = B.point (C.clock a) := by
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
        smul_eq_mul, mul_zero, add_zero, C.centerInput_retained]
    | right i =>
      have last : Fin.natAdd n i = Fin.last n := by
        have : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      rw [last]
      simp only [coordinateLine, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one, centerDisplacement, Pi.sub_apply]
      ring
  | right j =>
    have ne : Fin.natAdd (n + 1) j ≠ Fin.castAdd k (Fin.last n) := by
      intro eq
      have h : n + 1 + j.val = n := congrArg Fin.val eq
      omega
    simp only [coordinateLine, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne ne,
      smul_eq_mul, mul_zero, add_zero, C.centerInput_free]

/-- Every point of the physical interval uses the very same old free
inputs. Source: `05-elimination.tex:737–766`. -/
theorem center_line_free (a : ℕ) (t : ℝ) :
    packetFreeInput (coordinateLine (Fin.castAdd k (Fin.last n)) (C.centerInput a) 1 t) =
      packetFreeInput (B.point (C.clock a)) := by
  funext j
  have ne : Fin.natAdd (n + 1) j ≠ Fin.castAdd k (Fin.last n) := by
    intro eq
    have h : n + 1 + j.val = n := congrArg Fin.val eq
    omega
  simp only [packetFreeInput, coordinateLine, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne ne,
    smul_eq_mul, mul_zero, add_zero, C.centerInput_free]

private theorem coordinate_line_mem_segment {D : ℕ} (j : Fin D) (x : Space D)
    {t h : ℝ} (ht : t ∈ uIcc (0 : ℝ) h) :
    coordinateLine j x 1 t ∈ segment ℝ x (coordinateLine j x 1 h) := by
  rw [← segment_eq_uIcc] at ht
  obtain ⟨α, β, ha, hb, sum, eq⟩ := ht
  simp only [smul_eq_mul] at eq
  refine ⟨α, β, ha, hb, sum, ?_⟩
  funext l
  simp only [coordinateLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [← eq]
  linear_combination x l * sum

/-- Both ends of the interval converge to the old ordinary base,
so every intermediate point lies in the same fixed ball eventually.
Source: `05-elimination.tex:737–784`. -/
theorem center_line_near :
    Tendsto C.centerDisplacement atTop (𝓝 0) ∧
      ∀ r : ℝ, 0 < r → ∀ᶠ a in atTop, ∀ t ∈ uIcc (0 : ℝ) (C.centerDisplacement a),
        packetOrdinaryInput (coordinateLine (Fin.castAdd k (Fin.last n)) (C.centerInput a) 1 t) ∈
          ball (Fin.append b u) r := by
  let L : Space ((n + 1) + k) →L[ℝ] Space (n + 1) := coordinateSelector (Fin.castAdd k)
  have old : Tendsto (fun a => packetOrdinaryInput (B.point (C.clock a))) atTop
      (𝓝 (Fin.append b u)) := B.ordinary_converges.comp C.strict.tendsto_atTop
  have center : Tendsto (fun a => packetOrdinaryInput (C.centerInput a)) atTop
      (𝓝 (Fin.append b u)) := C.center.input_limits.2
  have diff := old.sub center
  rw [sub_self] at diff
  refine ⟨tendsto_pi_nhds.mp diff (Fin.last n), fun r hr => ?_⟩
  filter_upwards [old.eventually (ball_mem_nhds _ hr), center.eventually (ball_mem_nhds _ hr)] with a oldMem centerMem
  intro t ht
  let U := L ⁻¹' ball (Fin.append b u) r
  have convex : Convex ℝ U := (convex_ball (Fin.append b u) r).linear_preimage L.toLinearMap
  have left : C.centerInput a ∈ U := centerMem
  have right : B.point (C.clock a) ∈ U := oldMem
  have mem := coordinate_line_mem_segment
    (Fin.castAdd k (Fin.last n)) (C.centerInput a) ht
  rw [C.center_line_hit a] at mem
  exact convex.segment_subset left right mem

#print axioms centerInput_gap
#print axioms center_line_hit
#print axioms center_line_free
#print axioms center_line_near

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter
