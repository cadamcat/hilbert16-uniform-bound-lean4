import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OneScaleReanchoring
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawReplaceFlagColumn
/-! # Tuning the same free functions at a different anchor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Change the tuning anchor and express the uncapped amplitudes at
that anchor. The independent functions and the real reference data
remain literal. Source: 02-flags.tex:288–336,429–487. -/
def FreePath.retune (P : FreePath F) (a : ℝ) (after : P.start < a) : FreePath F :=
  { P.reanchor a after with
    uncappedAnchor := fun j => (P.uncappedAnchor j).map (fun c => c * Real.exp (a - P.anchor))
    uncapped_positive := by
      intro j x value
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp value
      exact mul_pos (P.uncapped_positive j c hc) (Real.exp_pos _) }

private theorem FreePath.exp_retuned (P : FreePath F) (a : ℝ) (z : ℂ) :
    (Real.exp (a - P.anchor) : ℂ) * Complex.exp (z - (a : ℂ)) =
      Complex.exp (z - (P.anchor : ℂ)) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem retunedCap_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let g := y * (1 - Real.exp (-(x / y)))
    0 < g ∧ g < y ∧ y * Real.log (y / (y - g)) = x := by
  let r := Real.exp (-(x / y))
  have p : 0 < r := Real.exp_pos _
  have small : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hx hy))
  let g := y * (1 - r)
  have rem : y - g = y * r := by dsimp [g]; ring
  have inv : y / (y - g) = Real.exp (x / y) := by
    rw [rem, div_mul_eq_div_div, div_self hy.ne', one_div, show r = Real.exp (-(x / y)) from rfl, Real.exp_neg, inv_inv]
  change 0 < g ∧ g < y ∧ _
  refine ⟨mul_pos hy (sub_pos.mpr small), ?_, ?_⟩
  · have := mul_pos hy p
    linarith
  · rw [inv, Real.log_exp]
    field_simp

/-- Each new column entry is determined from the later free entries.
For a cap, its positive amplitude is rescaled at the new tuning anchor
and the gap is recovered from the defining cap formula.
Source: 02-flags.tex:288–336,429–487; 03-separation.tex:959–980. -/
theorem GlobalFreeNodeRule.retuneAt
    {A : FlagSequence F} {q : ℕ} {B : ℝ} {tuning : Fin k → ℝ} {l : Fin k}
    (rule : GlobalFreeNodeRule A q P B tuning l) (a : ℝ) (after : P.start < a) :
    ∃ logValue : ({j : Fin k // l < j} → ℝ) → ℝ,
      ∀ (A' : FlagSequence F) (q' : ℕ),
        (∀ d child, CapOwner A' (F.freeNode l) d child ↔ CapOwner A (F.freeNode l) d child) →
        Real.log (A'.scale q' (F.freeNode l)) =
          logValue (fun i => Real.log (A'.scale q' (F.freeNode i.1))) →
        GlobalFreeNodeRule A' q' (P.retune a after) (B + a - P.anchor) tuning l := by
  let factor := Real.exp (a - P.anchor)
  have factor_pos : 0 < factor := Real.exp_pos _
  let target := P.retune a after
  have retime (z : ℂ) (c : ℝ) :
      ((c * factor : ℝ) : ℂ) * Complex.exp (z - (a : ℂ)) =
        (c : ℂ) * Complex.exp (z - (P.anchor : ℂ)) := by
    push_cast
    rw [mul_assoc, P.exp_retuned a z]
  rcases rule with ⟨last, formula⟩ | adjacent | tower
  · refine ⟨fun _ => 0, fun _ _ _ _ => Or.inl ⟨last, fun z => ?_⟩⟩
    exact ⟨(formula z).1, by simp only [FreePath.retune, FreePath.reanchor, (formula z).2, Option.map_none]⟩
  · obtain ⟨next, connected, rule⟩ := adjacent
    have later : l < next := F.freeNode.lt_iff_lt.mp (by
      change (F.freeNode l).val < (F.freeNode next).val
      omega)
    let nextSlot : {j : Fin k // l < j} := ⟨next, later⟩
    let gap := Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next))
    rcases rule with ⟨uncapped, pos, amount, formula⟩ | capped
    · refine ⟨fun logs => logs nextSlot + gap * factor, fun A' q' owners chosen => ?_⟩
      have gap_eq : Real.log (A'.scale q' (F.freeNode l)) - Real.log (A'.scale q' (F.freeNode next)) =
          gap * factor := by
        rw [chosen]
        change Real.log (A'.scale q' (F.freeNode next)) + gap * factor -
          Real.log (A'.scale q' (F.freeNode next)) = _
        ring
      refine Or.inr (Or.inl ⟨next, connected, Or.inl ?_⟩)
      simp only [gap_eq]
      refine ⟨fun ⟨d, child, cap⟩ => uncapped ⟨d, child, (owners d child).mp cap⟩,
        mul_pos pos factor_pos, ?_, ?_⟩
      · change P.uncappedAnchor (F.freeNode l) = some gap at amount
        simp only [FreePath.retune, FreePath.reanchor, amount, Option.map_some, factor]
      · intro z
        change P.freeLog z l = P.freeLog z next + ((gap * factor : ℝ) : ℂ) * Complex.exp (z - (a : ℂ))
        rw [retime]
        exact formula z
    · obtain ⟨d, child, owner, tuning_pos, _, lower, amount, gap_pos, x_pos, formula⟩ := capped
      have laterChild : l < child := F.freeNode.lt_iff_lt.mp owner.2.2.1
      let childSlot : {j : Fin k // l < j} := ⟨child, laterChild⟩
      let oldY := tuning l * A.scale q (F.freeNode child)
      let oldX := oldY * Real.log (oldY / (oldY - gap))
      let newX := oldX * factor
      let newGap (y : ℝ) := y * (1 - Real.exp (-(newX / y)))
      refine ⟨fun logs => logs nextSlot + newGap (tuning l * Real.exp (logs childSlot)),
        fun A' q' owners chosen => ?_⟩
      let newY := tuning l * A'.scale q' (F.freeNode child)
      have y_pos : 0 < newY := mul_pos tuning_pos (A'.positive _ _)
      obtain ⟨positive, narrow, amplitude⟩ := retunedCap_gap (mul_pos x_pos factor_pos) y_pos
      have gap_eq : Real.log (A'.scale q' (F.freeNode l)) - Real.log (A'.scale q' (F.freeNode next)) =
          newGap newY := by
        rw [chosen]
        change Real.log (A'.scale q' (F.freeNode next)) +
          newGap (tuning l * Real.exp (Real.log (A'.scale q' (F.freeNode child)))) -
            Real.log (A'.scale q' (F.freeNode next)) = _
        rw [Real.exp_log (A'.positive _ _)]
        ring
      have sameBackstep : a - (B + a - P.anchor) = P.anchor - B := by ring
      refine Or.inr (Or.inl ⟨next, connected, Or.inr ?_⟩)
      simp only [gap_eq]
      refine ⟨d, child, (owners d child).mpr owner, tuning_pos, narrow, ?_, ?_, positive, ?_, ?_⟩
      · change Real.rpow (P.scale (F.freeNode child) (a - (B + a - P.anchor))) (-(1 / 4 : ℝ)) ≤ _
        rwa [sameBackstep]
      · simp only [FreePath.retune, FreePath.reanchor, amount, Option.map_none]
      · change 0 < newY * Real.log (newY / (newY - newGap newY))
        rw [amplitude]
        exact mul_pos x_pos factor_pos
      · intro z
        change P.freeLog z l = P.freeLog z next +
          (tuning l : ℂ) * Complex.exp (P.freeLog z child) *
          (1 - Complex.exp (-(((newY * Real.log (newY / (newY - newGap newY)) : ℝ) : ℂ) *
            Complex.exp (z - (a : ℂ)) / ((tuning l : ℂ) * Complex.exp (P.freeLog z child)))))
        rw [amplitude, retime]
        exact formula z
  · obtain ⟨length, chain, terminal, nonzero, first, last, links, x_pos, amount, formula⟩ := tower
    have order : StrictMono chain := Fin.strictMono_iff_lt_succ.mpr fun i => (links i).2.1
    have terminalLater : l < terminal := F.freeNode.lt_iff_lt.mp (by
      have bound := order.monotone (show (0 : Fin (length + 1)) ≤ Fin.last length from Fin.zero_le _)
      rw [last] at bound
      change (chain 0).val ≤ (F.freeNode terminal).val at bound
      change (F.freeNode l).val < (F.freeNode terminal).val
      omega)
    let terminalSlot : {j : Fin k // l < j} := ⟨terminal, terminalLater⟩
    let oldTower := (Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)
    let oldX := Real.log (A.scale q (F.freeNode l)) - oldTower ^ 2
    let newX := oldX * factor
    refine ⟨fun logs => ((Real.exp^[length - 1]) (Real.exp (logs terminalSlot) ^ 2)) ^ 2 + newX,
      fun A' q' _ chosen => ?_⟩
    let newTower := (Real.exp^[length - 1]) (A'.scale q' (F.freeNode terminal) ^ 2)
    have amplitude : Real.log (A'.scale q' (F.freeNode l)) - newTower ^ 2 = newX := by
      rw [chosen]
      change ((Real.exp^[length - 1])
        (Real.exp (Real.log (A'.scale q' (F.freeNode terminal))) ^ 2)) ^ 2 + newX - newTower ^ 2 = _
      rw [Real.exp_log (A'.positive _ _)]
      dsimp [newTower]
      ring
    refine Or.inr (Or.inr ⟨length, chain, terminal, nonzero, first, last, links, ?_, ?_, ?_⟩)
    · change 0 < Real.log (A'.scale q' (F.freeNode l)) - newTower ^ 2
      rw [amplitude]
      exact mul_pos x_pos factor_pos
    · change P.uncappedAnchor (F.freeNode l) = some oldX at amount
      change target.uncappedAnchor (F.freeNode l) = some (Real.log (A'.scale q' (F.freeNode l)) - newTower ^ 2)
      rw [amplitude]
      simp only [target, FreePath.retune, FreePath.reanchor, amount, Option.map_some, newX, factor]
    · intro z
      change P.freeLog z l =
        ((Complex.exp^[length - 1]) (Complex.exp (P.freeLog z terminal) ^ 2)) ^ 2 +
          ((Real.log (A'.scale q' (F.freeNode l)) - newTower ^ 2 : ℝ) : ℂ) * Complex.exp (z - (a : ℂ))
      rw [amplitude, retime]
      exact formula z

#print axioms FreePath.retune
#print axioms GlobalFreeNodeRule.retuneAt

end Hilbert16.Blueprint
