import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.BoundedSums
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalJetLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The even sum on the scheduled derivative section -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

private theorem bounded_center_power {v : Space ((n+1)+k) → ℝ}
    (bounded : BoundedNear B.point (Fin.append b u) v) (q : ℕ) : BoundedNear B.point (Fin.append b u)
      (fun x => v x ^ q) := by
  induction q with
  | zero =>
    simp only [pow_zero]
    exact bounded_ordinary (v := fun _ => 1) continuousAt_const _
  | succ q ih => simpa only [pow_succ] using ih.mul bounded

/-- The selected positive slot pays the bound of its finite center sum
through the actual independent derivative packets. Source: `04-calculus.tex:197–205,356–402,561–586`,
`05-elimination.tex:737–748`. -/
theorem scheduled_center_sum_bound (H : ScheduledPreparedChain source free Y B)
    (i : Fin (d+1)) (z : Fin (n+1)) (p l q : ℕ) :
    BoundedNear B.point (Fin.append b u) (value Y ((PacketFormula.base i).centerSum z p l q)) := by
  have eq : value Y ((PacketFormula.base i).centerSum z p l q) =
      fun x => ∑ j ∈ Finset.range q, value Y ((PacketFormula.deriv z)^[j] (.base i)) x ^
        (2 * (l / (p-j))) := by
    funext x
    exact eval_centerSum (.base i) z p l (fun e => (Y e).value) (Y 0).scale x q
  rw [eq]
  refine BoundedNear.sum (Finset.range q) _ (fun j _ => ?_)
  obtain ⟨R, law, cut, read, pos, _⟩ := exists_selected_independent_jet
    (H.rawReady.1.complex i) (H.rawReady.2.2.1 i) (fun _ _ => rfl) (H.solverReady.2.1 i)
    (List.replicate j (Fin.castAdd k z))
  have eval := eval_iterate_deriv (.base i) z (fun e => (Y e).value) (Y 0).scale j
  change value Y ((PacketFormula.deriv z)^[j] (.base i)) =
    ambientJet (List.replicate j (Fin.castAdd k z)) (Y i).value at eval
  rw [← eval] at read
  exact bounded_center_power (boundedNear_of_restriction (A := B) cut read law pos) _

/-- Store the even sum before restricting the highest vanishing derivative.
It remains an actual scalar slot of the smaller chart.
Source: `05-elimination.tex:737–748`. -/
structure ScheduledEvenCenter (H : ScheduledPreparedChain source free Y B)
    (i : Fin (d + 1)) (p l : ℕ) where
  sum : ScheduledPreparedState.Reading Y B
    (value Y ((PacketFormula.base i).centerSum (Fin.last n) p l (p - 1)))
  positive : (sum.next.fields sum.slot).Positive
  center : ScheduledDerivativeSection
    (H.absorb _ (center_sum_wellFormed i (Fin.last n) p l (p - 1)) sum positive) i.castSucc (p - 1)

/-- The regular transverse derivative and all the lower powers are
evaluated on the same scheduled product.
Source: `04-calculus.tex:197–241,561–586`, `05-elimination.tex:710–748`. -/
theorem ScheduledPreparedRouteLaws.even_center (laws : ScheduledPreparedRouteLaws source)
    (H : ScheduledPreparedChain source free Y B) (i : Fin (d + 1)) (p l : ℕ) (high : 1 < p)
    {g : Space (n + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (lower : iteratedFDeriv ℝ (p-1) g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) = 0)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0) :
    Nonempty (ScheduledEvenCenter H i p l) := by
  let z := Fin.last n
  let f : PacketFormula (d + 1) (n + 1) m k := (PacketFormula.base i).centerSum z p l (p - 1)
  have wf : Stage.wellFormed Y B f := center_sum_wellFormed i z p l (p - 1)
  obtain ⟨sum⟩ := laws.formation (ScheduledPreparedRawStack.start H) f wf
  have pos := sum.positive_of_bound (scheduled_center_sum_bound H i z p l (p - 1))
  let J := H.absorb f wf sum pos
  have kept (side : Bool) : ((sum.stored i.castSucc).core.tree.array side).coeff 0 = realCoefficientGerm g an := by
    rw [sum.stored_old_tree, coeff]
  have next : iteratedFDeriv ℝ (p-1+1) g (Fin.append b u) (fun _ => Pi.single z 1) ≠ 0 := by
    rw [show p-1+1 = p by omega]
    exact top
  obtain ⟨C⟩ := laws.derivative_section J i.castSucc (p - 1) an kept lower next
  exact ⟨⟨sum, pos, C⟩⟩

namespace ScheduledEvenCenter

variable {H : ScheduledPreparedChain source free Y B} {i : Fin (d+1)} {p l : ℕ}
  (C : ScheduledEvenCenter H i p l)

def clock := C.sum.storedMap.subsequence ∘ C.center.clock

theorem strict : StrictMono C.clock := C.sum.storedMap.strictMono.comp C.center.strict

theorem graphRecipe (graph : H.endpoint.GraphRecipe) : C.center.history.endpoint.GraphRecipe :=
  C.center.graphRecipe (H.graphRecipe_absorb _ (center_sum_wellFormed i (Fin.last n) p l (p-1))
    C.sum C.positive graph)

theorem initial : C.center.history.initial = H.initial := rfl

theorem index : C.center.history.index = H.index ∘ C.clock := rfl

theorem projected (a : ℕ) :
    C.center.step.regime.point a = eraseGraphState (B.point (C.clock a)) :=
  (C.center.projected a).trans (congrArg (eraseGraphState (n := n) (k := k) (q := 1)) (C.sum.storedMap.exact_hit _))

/-- The selected even sum is the actual sum of powers of the original
independent derivatives at the branch input throughout its domain. -/
theorem read_sum (x : Space (n + k)) (hx : x ∈ (C.center.step.slots 0).core.realDomain) :
    (C.center.step.slots (Fin.last (d+1)).castSucc).value x =
      ∑ j ∈ Finset.range (p-1),
        ambientJet (List.replicate j (Fin.castAdd k (Fin.last n))) (Y i).value (C.center.input x) ^
          (2 * (l / (p-j))) := by
  rw [C.center.read_slot (Fin.last (d+1)) x hx, C.sum.stored_result_value (C.center.input_admissible x hx)]
  simp only [value, eval_centerSum, eval_iterate_deriv, PacketFormula.eval]

def samples (a : ℕ) :=
  (C.center.step.slots (Fin.last (d+1)).castSucc).value (C.center.step.regime.point a)

/-- The lower call sees a nonnegative scalar tending to zero. The
positive integer quotients in the exponents follow from divisibility.
Source: `05-elimination.tex:737–755`. -/
theorem nonnegative_tends_zero (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l) (positive : 0 < l)
    {g : Space (n + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (lower : ∀ j < p, iteratedFDeriv ℝ j g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) = 0) :
    (∀ a, 0 ≤ C.samples a) ∧ Tendsto C.samples atTop (𝓝 0) := by
  let x := C.center.input ∘ C.center.step.regime.point
  have fixed (a : ℕ) : packetFreeInput (x a) = packetFreeInput (B.point (C.clock a)) :=
    (C.center.input_limits.1 a).trans (congrArg (packetFreeInput (n := n+1) (k := k)) (C.sum.storedMap.exact_hit _))
  let jet (j a : ℕ) := ambientJet (List.replicate j (Fin.castAdd k (Fin.last n))) (Y i).value (x a)
  have limit (j : ℕ) (hj : j < p) : Tendsto (jet j) atTop (𝓝 0) := by
    have read := selected_directional_jet_tendsto_frozen (B := B) (H.rawReady.1.complex i)
      (H.rawReady.2.2.1 i) (fun _ _ => rfl) (H.solverReady.2.1 i) an coeff (Fin.last n) j x
      C.clock C.strict C.center.input_limits.2 fixed
    rw [lower j hj] at read
    exact read
  have equality (a : ℕ) : C.samples a = ∑ j ∈ Finset.range (p-1), jet j a ^ (2 * (l / (p-j))) :=
    C.read_sum _ (C.center.step.regime.admissible a)
  refine ⟨fun a => ?_, ?_⟩
  · rw [equality]
    exact Finset.sum_nonneg fun j _ =>
      (show Even (2 * (l / (p-j))) from ⟨l / (p-j), by omega⟩).pow_nonneg _
  · have term (j : ℕ) (hj : j ∈ Finset.range (p-1)) :
        Tendsto (fun a => jet j a ^ (2 * (l / (p-j)))) atTop (𝓝 0) := by
      have less := Finset.mem_range.mp hj
      have diff : 0 < p - j := by omega
      have divides := multiple (p - j) diff (Nat.sub_le _ _)
      have divPos : 0 < l / (p - j) := Nat.div_pos (Nat.le_of_dvd positive divides) diff
      have power : 2 * (l / (p - j)) ≠ 0 := by omega
      simpa only [zero_pow power] using (limit j (by omega)).pow (2 * (l / (p - j)))
    have total := tendsto_finsetSum (Finset.range (p - 1)) term
    rw [Finset.sum_const_zero] at total
    exact total.congr fun a => (equality a).symm

#print axioms scheduled_center_sum_bound
#print axioms ScheduledPreparedRouteLaws.even_center
#print axioms graphRecipe
#print axioms projected
#print axioms read_sum
#print axioms nonnegative_tends_zero

end ScheduledEvenCenter
end Hilbert16.CleanRoom.Route
