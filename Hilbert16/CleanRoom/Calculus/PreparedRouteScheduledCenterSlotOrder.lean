import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRestored
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
/-! # The restored order for an arbitrary scalar slot -/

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

private theorem collect_order {D : ScheduledPreparedEndpoint source} {h : Fin (D.d+1)}
    {g : Space D.n → ℝ} (an : AnalyticAt ℝ g D.b) {η : FlagExponent D.m} {p : ℕ}
    (coeff : ∀ active : ¬ (D.slots h).core.tree.array.IsZero,
      (first_paired_exponent _ active).choose = η ∧
        ∀ side, ((D.slots h).core.tree.array side).coeff η = realCoefficientGerm g an)
    (low : g D.b ≠ 0 ∨ ∃ r < p, 0 < r ∧
      (∀ j < r, ∀ v, iteratedFDeriv ℝ j g D.b (fun _ => v) = 0) ∧
        ∃ v, iteratedFDeriv ℝ r g D.b (fun _ => v) ≠ 0) :
    (D.slots h).core.tree.array.IsZero ∨
      ∃ G : ScheduledLeading D h, G.exponent = η ∧ (G.germ D.b ≠ 0 ∨ ∃ r < p, G.Order r) := by
  by_cases active : (D.slots h).core.tree.array.IsZero
  · exact Or.inl active
  obtain ⟨index, matchCoeff⟩ := coeff active
  have first : FirstPairedExponent (D.slots h).core η := by
    rw [← index]
    exact (first_paired_exponent _ active).choose_spec
  exact Or.inr ⟨⟨η, first, g, an, matchCoeff⟩, rfl, low⟩

namespace Independent.Realized

variable {R} {ρ : ℕ → ℝ} {U : R.Independent ρ}
  {q N t order : ℕ} {W : Lower E R.position q} (J : U.Realized W N order t)

namespace Reduced

variable {J} (Z : J.Reduced)

end Reduced

end Independent.Realized

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
