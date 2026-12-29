import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
/-! # Passive inputs at the initial chart of a graph calculation -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

def Instruction.FixesFirst (l : ℕ) : Instruction → Prop
  | .affine b c L => ∀ x i, i.val < l → affineOrdinaryMap b c L x i = x i
  | _ => True

namespace ScheduledPreparedRetention

variable {E D : ScheduledPreparedEndpoint source} {p : ScheduledPreparedRetention E D}

private theorem fixesFirst_of_step {l : ℕ} {i j : Instruction}
    (pass : p.Passive) (size : D.n - E.n = l) (h : p.step i j) :
    Instruction.FixesFirst l j := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl, lift⟩ | ⟨_, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, _⟩ |
    ⟨_, _, _, _, _, rfl, _, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  all_goals try exact True.intro
  intro x i small
  exact lift.fixed x i (pass.fresh (by rwa [size]))

private theorem fixesFirst_of_matches {sub : ℕ → ℕ} {compare : SlotComparison source}
    {ps : List (ScheduledPreparedPosition source (E.n + E.k))}
    {qs : List (ScheduledPreparedPosition source (D.n + D.k))}
    (pairs : List.Forall₂ (fun x y => p.PositionMatch sub x y compare) ps qs) :
    ScheduledPreparedPosition.AllSteps qs (Instruction.FixesFirst (D.n - E.n)) := by
  induction pairs with
  | nil => intro i hi; exact (List.not_mem_nil hi).elim
  | @cons a b xs ys pair _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | later
    · obtain ⟨g, seq, _, same, action, _, _⟩ := pair
      exact fixesFirst_of_step same.2.2.1 same.2.2.2 action
    · exact ih i later

/-- All affine changes in a retest act as the identity on the
leading block of newly inserted parameters.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–239`. -/
theorem Chronological.fixesFirst {sub : ℕ → ℕ} {compare : SlotComparison source}
    (paired : p.Chronological sub compare) :
    ScheduledPreparedPosition.AllSteps D.path (Instruction.FixesFirst (D.n - E.n)) := by
  obtain ⟨_, _, skip, bound, selected, matched⟩ := paired
  have rest := fixesFirst_of_matches matched
  have cases : skip = 0 ∨ skip = 1 := by omega
  rcases cases with rfl | rfl
  · exact rest
  · have first := selected rfl
    unfold ScheduledPreparedEndpoint.instructions at first
    cases path : D.path with
    | nil => intro i hi; exact (List.not_mem_nil hi).elim
    | cons a xs =>
      rw [path] at rest first
      have head : a.instruction = .select := by simpa using first
      intro i hi
      rcases List.mem_cons.mp hi with rfl | later
      · rw [head]
        exact True.intro
      · exact rest i later

end ScheduledPreparedRetention

namespace ScheduledPreparedChain

variable {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

end ScheduledPreparedChain
end Hilbert16.CleanRoom
