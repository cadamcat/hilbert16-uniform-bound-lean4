import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.Calculus.PreparedAdjacentFreeGap
import Hilbert16.CleanRoom.Calculus.PreparedFreeTowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedFreeTowerRule
/-! # Lower real rates of the retained free logarithms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- Each positive tower in the free boundary rule grows at least at
its value, once the terminal scale and speed exceed one.
Source: `02-flags.tex:327–336,449–467,501–507`. -/
theorem freeBoundaryTower_height_le_deriv {z v : ℝ} (zOne : 1 ≤ z) (vOne : 1 ≤ v) (d : ℕ) :
    1 ≤ (Real.exp^[d]) (z ^ 2) ∧ (Real.exp^[d]) (z ^ 2) ≤ freeBoundaryTowerDerivative z v d := by
  induction d with
  | zero =>
    change 1 ≤ z ^ 2 ∧ z ^ 2 ≤ 2 * z ^ 2 * v
    refine ⟨one_le_pow₀ zOne, ?_⟩
    have grow := mul_le_mul_of_nonneg_left vOne (show 0 ≤ 2 * z ^ 2 by positivity)
    linarith only [grow, sq_nonneg z]
  | succ d ih =>
    rw [Function.iterate_succ_apply', freeBoundaryTowerDerivative]
    refine ⟨Real.one_le_exp (zero_le_one.trans ih.1), ?_⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (ih.1.trans ih.2) (Real.exp_pos _).le

/-- A retained free logarithm on the ordered prepared real ray has
speed at least its logarithm. The proof uses the precise terminal
exponential, adjacent increment and boundary tower of the chosen path.
Source: `02-flags.tex:289–336,426–467,501–507`. -/
theorem FreePath.freeRate_ge_referenceLog (P : FreePath F) (rules : FollowsFreeRules P)
    {t : ℝ} (started : P.start < t)
    (positive : ∀ l, 1 ≤ P.referenceLog (F.freeNode l) t ∧ 1 ≤ P.rate (F.freeNode l) t)
    (ordered : ∀ l j, F.freeNode l ≤ F.freeNode j → P.rate (F.freeNode j) t ≤ P.rate (F.freeNode l) t)
    (l : Fin k) : P.referenceLog (F.freeNode l) t ≤ P.rate (F.freeNode l) t := by
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  have original : FollowsFreeRules P := ⟨A, q, B, tuning, rule⟩
  suffices all : ∀ distance (l : Fin k), m - (F.freeNode l).val = distance →
      P.referenceLog (F.freeNode l) t ≤ P.rate (F.freeNode l) t from all _ l rfl
  intro distance
  induction distance using Nat.strong_induction_on with
  | h distance earlier =>
    intro l depth
    rcases rule l with ⟨last, _⟩ | ⟨next, adjacent, _⟩ |
      ⟨length, chain, _, lengthPositive, head, _, links, _⟩
    · have eq : F.freeNode l = P.smallestNode := Fin.ext (by have := P.smallest_last; omega)
      have germ : P.referenceLog P.smallestNode =ᶠ[𝓝 t] Real.exp :=
        (show ∀ᶠ u in 𝓝 t, P.start < u from Ioi_mem_nhds started).mono P.smallest_log
      rw [eq, P.smallest_log t started, FreePath.rate, germ.deriv_eq, Real.deriv_exp]
    · have nextDepth : m - (F.freeNode next).val < distance := by
        have := (F.freeNode next).isLt
        omega
      have later := earlier _ nextDepth next rfl
      have gap := FreePath.adjacentFreeGap_rateBounds P original adjacent started
        (fun j _ => (positive j).2) (ordered next)
      linarith only [later, gap.2.1]
    · let zero : Fin length := ⟨0, lengthPositive⟩
      have initial : zero.castSucc = 0 := Fin.ext rfl
      have dependent := (links zero).1
      rw [initial] at dependent
      obtain ⟨length, chain, terminal, x₀, _, _, _, _, offset, valueRate⟩ :=
        FreePath.boundaryTower_of_followsFreeRules P original head dependent
      let z := P.scale (F.freeNode terminal) t
      let v := P.rate (F.freeNode terminal) t
      let Y := (Real.exp^[length - 1]) (z ^ 2)
      let W := freeBoundaryTowerDerivative z v (length - 1)
      have zOne : 1 ≤ z := Real.one_le_exp (zero_le_one.trans (positive terminal).1)
      obtain ⟨yOne, size⟩ := freeBoundaryTower_height_le_deriv zOne (positive terminal).2 (length - 1)
      have yNonneg : 0 ≤ Y := zero_le_one.trans yOne
      have product := mul_le_mul_of_nonneg_left size yNonneg
      rw [(valueRate t started).1, (valueRate t started).2]
      change Y ^ 2 + x₀ * Real.exp (t - P.anchor) ≤ 2 * Y * W + x₀ * Real.exp (t - P.anchor)
      nlinarith only [product, sq_nonneg Y]

#print axioms freeBoundaryTower_height_le_deriv
#print axioms FreePath.freeRate_ge_referenceLog

end Hilbert16.CleanRoom
