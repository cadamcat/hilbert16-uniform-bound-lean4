import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.CutThicknessList
import Hilbert16.CleanRoom.Tools.CutThicknessReaders
import Hilbert16.CleanRoom.Tools.CutTrace
import Hilbert16.CleanRoom.Tools.PaddedThicknessReaders
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.StageAddedInputs
/-! # The added inputs along a replay with quiet selections and cuts

Along a replay of operations with quiet selections and product cuts between,
the replaying chart keeps at least as many ordinary inputs as the retest adds,
and its affine moves fix them. So the added inputs pass from the start of the
replaying chart to its end once its corrections after the start keep them.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,302–318`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Along a replay with quiet selections and cuts, every later stage of the
replaying chart holds the added ordinary inputs, and its affine moves fix them. -/
theorem Retention.CutTrace.added_at {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {is js : List Instruction} (h : p.CutTrace r is js) :
    ∀ c, D.path.length ≤ c → c ≤ D'.path.length →
      D.n - E.n ≤ (D'.atStep c).n ∧ ∀ i, D'.instructions[c]? = some i →
        ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), i = .affine b' c' L' →
          ∀ j' : Fin N, j'.val < D.n - E.n → b' j' = c' j' ∧ ∀ x, L' x j' = x j' := by
  induction h with
  | @nil E D p =>
    intro c h₁ h₂
    obtain rfl : c = D.path.length := by omega
    refine ⟨by rw [Endpoint.atStep_length]; omega, fun i hi => ?_⟩
    rw [List.getElem?_eq_none (by simp [Endpoint.instructions])] at hi
    cases hi
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    intro c h₁ h₂
    have actD := record.2.1
    have lenD₁ : D₁.path.length = D.path.length + 1 := by
      have := congrArg List.length actD.instructions
      simpa [Endpoint.instructions] using this
    have size : D₁.n - E₁.n = D.n - E.n := by
      have := record.2.2.1.2.2.2
      omega
    rcases Nat.lt_or_ge c (D.path.length + 1) with lt | ge
    · obtain rfl : c = D.path.length := by omega
      have early : D.Earlier D' := actD.earlier.trans rest.earlier.2
      have instrs : D'.instructions = D.instructions ++ j :: js := by
        rw [rest.instructions.1, actD.instructions]
        simp
      refine ⟨by rw [early.atStep_length]; omega, fun i' hi' => ?_⟩
      rw [instrs, List.getElem?_append_right (by simp [Endpoint.instructions])] at hi'
      simp [Endpoint.instructions] at hi'
      subst hi'
      exact Retention.step_fixes record.1 passive
    · obtain ⟨s₁, s₂⟩ := ih c (by omega) h₂
      rw [size] at s₁ s₂
      exact ⟨s₁, s₂⟩
  | @quiet E D D₁ E' D' p q r i is js actual front passive same passive' slots maps opens rest ih =>
    intro c h₁ h₂
    have lenD₁ : D₁.path.length = D.path.length + 1 := by
      have := congrArg List.length actual.instructions
      simpa [Endpoint.instructions] using this
    have size : D₁.n - E.n = D.n - E.n := by
      have := same.2.2.2
      omega
    rcases Nat.lt_or_ge c (D.path.length + 1) with lt | ge
    · obtain rfl : c = D.path.length := by omega
      have early : D.Earlier D' := actual.earlier.trans rest.earlier.2
      have instrs : D'.instructions = D.instructions ++ i :: js := by
        rw [rest.instructions.1, actual.instructions]
        simp
      refine ⟨by rw [early.atStep_length]; omega, fun i' hi' => ?_⟩
      rw [instrs, List.getElem?_append_right (by simp [Endpoint.instructions])] at hi'
      simp [Endpoint.instructions] at hi'
      subst hi'
      intro N b' c' L' bad
      subst bad
      exact front.elim
    · obtain ⟨s₁, s₂⟩ := ih c (by omega) h₂
      rw [size] at s₁ s₂
      exact ⟨s₁, s₂⟩

/-- Along a replay with quiet selections and cuts whose corrections after the
start keep the added inputs, the added inputs pass from the start of the
replaying chart to its end. -/
theorem Retention.CutTrace.passesAdded {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {is js : List Instruction} (h : p.CutTrace r is js) {fresh : Set ℕ}
    (corrected : ∀ c, D.path.length ≤ c → D'.instructions[c]? = some .adjust → ∀ a,
      (D'.atStep c).KeepsInputsAt (D'.atStep (c+1)) (D.n - E.n) fresh a) :
    D.PassesAdded D' h.earlier.2 (D.n - E.n) fresh := by
  have hD : D.Earlier D' := h.earlier.2
  have len : D'.path.length = D.path.length + js.length := by
    have := congrArg List.length h.instructions.1
    simpa [Endpoint.instructions] using this
  have full := D'.passesAdded_steps (p := D.path.length) (e := D.n - E.n) (fresh := fresh)
    (D'.path.length - D.path.length) (by omega)
    (fun c h₁ h₂ => (h.added_at c h₁ (by omega)).1)
    (fun c i h₁ h₂ read => (h.added_at c h₁ (by omega)).2 i read)
    (fun c h₁ _ read a => corrected c h₁ read a)
  exact full.congr hD.atStep_length (by rw [Nat.add_sub_cancel' (by omega), D'.atStep_length]) _

/-- A replay with quiet selections and cuts of a list which starts with a store
starts with the replaying store, an operation outside every front run: no quiet
operation stands before an operation which does not open. -/
theorem Retention.CutTrace.head_late {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {i : Instruction} {is js : List Instruction} (h : p.CutTrace r (i :: is) js)
    {d N M K : ℕ} {f : PacketFormula d N M K} (hi : i = .absorb f) :
    ∃ j js', js = j :: js' ∧ j.Late := by
  subst hi
  cases h with
  | cons actual passive record rest =>
    obtain ⟨step, -⟩ := record
    rcases step with ⟨_, _, rfl⟩ | ⟨_, _, _, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨_, _, rfl, by simp [Instruction.Late, Instruction.Front]⟩
    all_goals cases e
  | quiet actual front passive same passive' slots maps opens rest =>
    simp [Instruction.OpensBefore, Instruction.Opens] at opens

#print axioms Retention.CutTrace.added_at
#print axioms Retention.CutTrace.passesAdded
#print axioms Retention.CutTrace.head_late

end Hilbert16.CleanRoom
