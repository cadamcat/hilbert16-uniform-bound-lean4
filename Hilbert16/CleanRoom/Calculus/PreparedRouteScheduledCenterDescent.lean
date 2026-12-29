import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterExactLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseFamilies
/-! # The new exact input after a completed lift -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


namespace Independent.Realized

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
  {q N t order : ℕ} {W : Lower E R.position q} (J : U.Realized W N order t)

theorem retest_family (all : ScheduledRebaseFamilies source) :
    ScheduledRetestFamily J.correction.result := by
  obtain ⟨S, prior⟩ := J.initial
  exact all prior

/-- An exact continuation starts at the corrected physical hit.
The ordinary count cannot increase. At equal count the directional
order is strictly smaller.
Source: `05-elimination.tex:623–626,676–685,790–816`. -/
theorem descent (reduced : J.Reduced) (formation : ScheduledPreparedFormationOn source)
    (all : ScheduledRebaseFamilies source) (through : H.Through)
    (zero : ∀ a, P.value (A.point a) = 0)
    (α : Space m) (factor : ∀ x ∈ (Y 0).core.realDomain,
      (Y i).value x = (Y 0).value x * Real.exp (∑ j, α j * (Y 0).scale x j))
    (one : U.input.n + U.input.k = R.position.before.n + R.position.before.k + 1)
    (count : E.n ≤ n) :
    let D := J.correction.result
    D.chain.Through ∧ D.GraphRecipe ∧ D.NoCut ∧ ScheduledRetestFamily D ∧ D.n ≤ n+1 ∧
      ((D.slots 0).core.tree.array.IsZero ∨ ∃ r < p, ScheduledLeadingOrder D r) :=
  ⟨J.through through, J.graph, J.uncut, J.retest_family all,
    (J.degree one).2.trans (Nat.add_le_add_right count 1),
    reduced.exact_lower formation through zero α factor⟩

end Independent.Realized

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
