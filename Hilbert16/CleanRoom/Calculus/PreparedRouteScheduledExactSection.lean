import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactEquations
/-! # Exact restriction at vanishing transverse samples -/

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

end Hilbert16.CleanRoom.ScheduledPreparedChain
