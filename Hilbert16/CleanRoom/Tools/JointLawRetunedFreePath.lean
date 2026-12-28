import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawReplaceFlagColumn
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreeRules
/-! # A common tuning column for the same free path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The retuned free-node formulas share one positive column. Determine
each logarithmic entry from the strictly later entries, and replace only
that column of the original sequence. The height blocks therefore keep
their cap owners.
Source: 02-flags.tex:17–51,288–336,429–487; 03-separation.tex:959–980. -/
theorem exists_retunedRules_shift {A : FlagSequence F} {q : ℕ} {B : ℝ} {tuning : Fin k → ℝ}
    (rule : ∀ l : Fin k, GlobalFreeNodeRule A q P B tuning l) (a : ℝ) (after : P.start < a) :
    ∃ A' : FlagSequence F, ∀ l : Fin k, GlobalFreeNodeRule A' q (P.retune a after) (B + a - P.anchor) tuning l := by
  classical
  choose value selected using fun i => (rule i).retuneAt a after
  let less : Fin k → Fin k → Prop := fun j i => k - j.val < k - i.val
  have wellFounded : WellFounded less := (measure fun i : Fin k => k - i.val).wf
  have decrease (i : Fin k) (j : {j : Fin k // i < j}) : less j.1 i := by
    have later := j.2
    have bound := j.1.isLt
    change i.val < j.1.val at later
    dsimp [less]
    omega
  let step (i : Fin k) (earlier : ∀ j, less j i → ℝ) : ℝ :=
    value i (fun j => earlier j.1 (decrease i j))
  let logs : Fin k → ℝ := wellFounded.fix step
  have formula (i : Fin k) : logs i = value i (fun j => logs j.1) :=
    WellFounded.fix_eq wellFounded step i
  let column (j : Fin m) :=
    if h : j ∈ Set.range F.freeNode then Real.exp (logs (Classical.choose h)) else A.scale q j
  have positive (j : Fin m) : 0 < column j := by
    by_cases h : j ∈ Set.range F.freeNode
    · simp only [column, dite_eq_left h]
      exact Real.exp_pos _
    · simpa only [column, dite_eq_right h] using A.positive q j
  have free (i : Fin k) : column (F.freeNode i) = Real.exp (logs i) := by
    have held : F.freeNode i ∈ Set.range F.freeNode := ⟨i, rfl⟩
    have index : Classical.choose held = i := F.freeNode.injective (Classical.choose_spec held)
    simp only [column, dite_eq_left held, index]
  let A' := A.replaceColumn q column positive
  have read (i : Fin k) : Real.log (A'.scale q (F.freeNode i)) = logs i := by
    change Real.log ((A.replaceColumn q column positive).scale q (F.freeNode i)) = _
    rw [A.replaceColumn_scale, free, Real.log_exp]
  refine ⟨A', fun i => selected i A' q ?_ ?_⟩
  · intro d child
    exact A.replaceColumn_capOwner q column positive (F.freeNode i) d child
  · simp only [read]
    exact formula i

/-- The free rules of a path hold for the path with another tuning anchor, at a column shift moved with the anchor. -/
theorem exists_retunedRules {A : FlagSequence F} {q : ℕ} {B : ℝ} {tuning : Fin k → ℝ}
    (rule : ∀ l : Fin k, GlobalFreeNodeRule A q P B tuning l) (a : ℝ) (after : P.start < a) :
    ∃ (A' : FlagSequence F) (B' : ℝ), ∀ l : Fin k, GlobalFreeNodeRule A' q (P.retune a after) B' tuning l := by
  obtain ⟨A', selected⟩ := exists_retunedRules_shift rule a after
  exact ⟨A', _, selected⟩

/-- An earlier or later tuning anchor keeps the free rules. -/
theorem FollowsFreeRules.retune (rules : FollowsFreeRules P) (a : ℝ) (after : P.start < a) :
    FollowsFreeRules (P.retune a after) := by
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  obtain ⟨A', B', selected⟩ := exists_retunedRules rule a after
  exact ⟨A', q, B', tuning, selected⟩

/-- An earlier or later tuning anchor keeps the tunings. Source: `02-flags.tex:305–336,793–835`. -/
theorem TunedFreeRules.retune (rules : TunedFreeRules P) (a : ℝ) (after : P.start < a) :
    TunedFreeRules (P.retune a after) := by
  obtain ⟨A, q, B, tuning, rule, small⟩ := rules
  obtain ⟨A', B', selected⟩ := exists_retunedRules rule a after
  exact ⟨A', q, B', tuning, selected, small⟩

/-- An earlier or later tuning anchor keeps the explicit rules down to the same cut: the column of the tunings moves with
the anchor and stays where it was, and the marks stay on the free nodes. Source: `02-flags.tex:286–336,793–835`. -/
theorem ExplicitRulesTo.retune {cut : ℝ} (rules : ExplicitRulesTo P cut) (a : ℝ) (after : P.start < a) :
    ExplicitRulesTo (P.retune a after) cut := by
  obtain ⟨A, q, B, tuning, rule, small, marks, low, column⟩ := rules
  obtain ⟨A', selected⟩ := exists_retunedRules_shift rule a after
  refine ⟨A', q, B + a - P.anchor, tuning, selected, small, fun i notFree => ?_, fun l u later forward => ?_, ?_⟩
  · change (P.uncappedAnchor i).map _ = none
    rw [marks i notFree]
    rfl
  · change P.start < u at later
    change a - (B + a - P.anchor) ≤ u at forward
    change P.referenceLog (F.freeNode l) (a - (B + a - P.anchor)) ≤ P.referenceLog (F.freeNode l) u
    rw [show a - (B + a - P.anchor) = P.anchor - B by ring] at forward ⊢
    exact low l u later forward
  · change a - (B + a - P.anchor) ≤ cut
    linarith

#print axioms exists_retunedRules_shift
#print axioms FollowsFreeRules.retune
#print axioms TunedFreeRules.retune
#print axioms ExplicitRulesTo.retune

end Hilbert16.Blueprint
