import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactEquations
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLeadingDivision
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegularSlot
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.ZeroDimensional
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact restriction at vanishing transverse samples -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedChain

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.Route Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}

section Exact

variable {Z : Fin (d + 1) → RealPacketField Tag F n b} {C : PacketRegimeWitness (Z 0).core}
  (J : ScheduledPreparedChain source free Z C)

theorem zero_on_anchors (through : J.Through) (zero : ∀ a, P.value (A.point a) = 0) :
    ∀ a, (Z 0).value (C.point a) = 0 := by
  intro a
  rw [J.rootMap.actual_pullback (C.point a) (C.admissible a), through a, zero]

/-- At ordinary dimension zero the anchor zeros determine the formal data.
Source: `05-elimination.tex:623–626,687–708`. -/
theorem exact_at_zero_dimension (through : J.Through) (zero : ∀ a, P.value (A.point a) = 0)
    (dim : n = 0) : Nonempty (ExactZeroChart P A) := by
  have vanished := zero_data_no_ordinary (Z 0) (J.solverReady.1 0) C dim (J.zero_on_anchors through zero)
  exact ⟨J.exactChart through (by rw [dim]; exact Nat.zero_le _) vanished⟩

end Exact

variable {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : ScheduledPreparedChain source free Y B)

/-- Select the actual zeros before forming the derivative and solving.
The lower chain retains the same initial chart, the projected points
and the exact root hits on one common clock.
Source: `05-elimination.tex:618–626,710–726`. -/
theorem derivative_section_of_frequent_zero (laws : ScheduledPreparedRouteLaws source)
    (graph : H.endpoint.GraphRecipe) (through : H.Through) (zero : ∀ a, P.value (A.point a) = 0)
    (i : Fin (d+1)) (p : ℕ) {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (lower : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) = 0)
    (top : iteratedFDeriv ℝ (p+1) g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (frequent : ∃ᶠ a in atTop, ambientJet (List.replicate p (Fin.castAdd k (Fin.last n))) (Y i).value
      (B.point a) = 0) :
    ∃ (s : ℕ → ℕ) (grows : StrictMono s) (C : ScheduledDerivativeSection (H.subsequence s grows) i p)
      (t : ℕ → ℕ) (strict : StrictMono t),
      let J := C.history.subsequence t strict
      J.Through ∧ J.endpoint.GraphRecipe ∧ J.initial = H.initial ∧ J.index = H.index ∘ s ∘ C.clock ∘ t ∧
      (∀ a, C.input (C.step.regime.point (t a)) = B.point (s (C.clock (t a)))) ∧
      ∀ a, (C.step.slots 0).value (C.step.regime.point (t a)) = 0 := by
  obtain ⟨s, grows, vanish⟩ := extraction_of_frequently_atTop frequent
  let K := H.subsequence s grows
  have hit : K.Through := fun a => through (s a)
  obtain ⟨C⟩ := laws.derivative_section K i p an coeff lower top
  obtain ⟨t, strict, exactHit, recipe, init, clock, hits⟩ :=
    C.exact_tail (H.graphRecipe_subsequence s grows graph) hit (Eventually.of_forall vanish)
  let J := C.history.subsequence t strict
  exact ⟨s, grows, C, t, strict, exactHit, recipe, init, clock, hits, J.zero_on_anchors exactHit zero⟩

/-- If the normalized scalar is itself regular, its graph kills the
distinguished scalar on the full room. Its vanishing formal data
give an exact chart directly.
Source: `04-calculus.tex:197–241,675–687`, `05-elimination.tex:687–729`. -/
theorem exact_of_simple_last (laws : ScheduledPreparedRouteLaws source) (through : H.Through)
    (zero : ∀ a, P.value (A.point a) = 0) (dimension : n ≤ n₀)
    {ν : Retest.FlagExponent m} (first : FirstPairedExponent (Y 0).core ν)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y 0).core.tree.array side).coeff ν = realCoefficientGerm g an)
    (center : g (Fin.append b u) = 0)
    (slope : fderiv ℝ g (Fin.append b u) (Pi.single (Fin.last n) 1) ≠ 0) :
    Nonempty (ExactZeroChart P A) := by
  let f : PacketFormula (d+1) (n+1) m k := .mul (.base 0) (.monomial (-exponentCoordinates m ν))
  have valid : Stage.wellFormed Y B f := ⟨trivial, trivial⟩
  have normalized : ∃ read : ScheduledPreparedState.Reading Y B (value Y f),
      (read.next.fields read.slot).Positive ∧
      ∀ side, ((read.next.fields read.slot).core.tree.array side).coeff 0 = ((Y 0).core.tree.array side).coeff ν :=
    ScheduledPreparedFormationOn.leading_read laws.formation H.endpoint 0 ν first
  obtain ⟨read, positive, rule⟩ := normalized
  let K := H.absorb f valid read positive
  have hit : K.Through := H.through_absorb f valid read positive through
  let i := Fin.last (d+1)
  have both (side : Bool) : ((read.stored i).core.tree.array side).coeff 0 = realCoefficientGerm g an := by
    unfold i
    rw [read.stored_last]
    exact (rule side).trans (coeff side)
  have regular := Stage.regular_slot read.stored i an both center slope
  obtain ⟨step⟩ := laws.solves K (fun _ : Fin 1 => i) regular
  have factors (x : Space ((n+1)+k)) (hx : x ∈ (read.stored 0).core.realDomain) :
      (read.stored i).value x = (read.stored 0).value x *
        Real.exp (-(∑ j, (-exponentCoordinates m ν) j * (Y 0).scale x j)) := by
    rw [read.storedMap.actual_pullback x hx]
    exact read.stored_result_value hx
  have vanish (a : ℕ) : (read.stored i).value (read.storedMap.anchors.point a) = 0 := by
    rw [factors _ (read.storedMap.anchors.admissible a), K.zero_on_anchors hit zero a, zero_mul]
  obtain ⟨s, strict, branchHit, _⟩ :=
    K.through_implicit_tail step hit (Eventually.of_forall fun a _ => vanish a)
  let J := (K.implicit (fun _ : Fin 1 => i) K.solverReady regular step).subsequence s strict
  refine ⟨J.exactChart branchHit dimension ?_⟩
  apply zero_data_of_vanishes_on_room (step.slots 0) (step.ready.1 0) step.regime
  intro x hx
  have solved := step.equation_zero 0 x hx
  change (read.stored i).value ((step.scalarMap 0).map x) = 0 at solved
  rw [factors _ ((step.scalarMap 0).admissible x hx), mul_eq_zero] at solved
  exact (step.slot_value 0 x hx).trans (solved.resolve_right (Real.exp_pos _).ne')

#print axioms zero_on_anchors
#print axioms exact_at_zero_dimension
#print axioms derivative_section_of_frequent_zero
#print axioms exact_of_simple_last

end Hilbert16.CleanRoom.ScheduledPreparedChain
