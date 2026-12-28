import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedFreeTowerBounds
/-! # The real tower at a free node before a dependent block -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

private theorem complex_exp_iterate_ofReal (d : ℕ) (x : ℝ) :
    (Complex.exp^[d]) (x : ℂ) = ((Real.exp^[d]) x : ℂ) := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [Function.iterate_succ_apply', ih, Complex.ofReal_exp]

/-- Read the positive tower and its real speed from the actual free path
at a free-to-dependent boundary. The leading chain is the one fixing that
free rule, and the same terminal logarithm pays both formulas.
Source: `02-flags.tex:289–336,449–467`; `04-calculus.tex:46–57,795–812`. -/
theorem FreePath.boundaryTower_with_anchor_of_followsFreeRules (P : FreePath F) (rules : FollowsFreeRules P)
    {l : Fin k} {i : Fin m} (next : i.val = (F.freeNode l).val + 1) (dep : i ∉ range F.freeNode) :
    ∃ (length : ℕ) (chain : Fin (length + 1) → Fin m) (terminal : Fin k) (x : ℝ),
      0 < length ∧ chain 0 = i ∧ chain (Fin.last length) = F.freeNode terminal ∧
      (∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) ∧ 0 < x ∧
      P.uncappedAnchor (F.freeNode l) = some x ∧
      ∀ t, P.start < t →
        let z := P.scale (F.freeNode terminal) t
        let T := (Real.exp^[length - 1]) (z ^ 2)
        let T' := freeBoundaryTowerDerivative z (P.rate (F.freeNode terminal) t) (length - 1)
        let offset := x * Real.exp (t - P.anchor)
        P.referenceLog (F.freeNode l) t = T ^ 2 + offset ∧
          P.rate (F.freeNode l) t = 2 * T * T' + offset := by
  obtain ⟨A, q, _, _, hRules⟩ := rules
  rcases hRules l with ⟨last, _⟩ | ⟨j, adjacent, _⟩ | ⟨length, chain, terminal, len, zero, last, links,
    positive, mark, formula⟩
  · have := i.isLt
    omega
  · have same : F.freeNode j = i := Fin.ext (adjacent.trans next.symm)
    exact (dep ⟨j, same⟩).elim
  let x := Real.log (A.scale q (F.freeNode l)) -
    ((Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
  refine ⟨length, chain, terminal, x, len, Fin.ext (zero.trans next.symm), last, links, positive, mark, ?_⟩
  let f := P.referenceLog (F.freeNode terminal)
  let tower := fun u => (Real.exp^[length - 1]) (Real.exp (f u) ^ 2)
  let move := fun u => x * Real.exp (u - P.anchor)
  have realFormula (u : ℝ) (hu : P.start < u) : P.referenceLog (F.freeNode l) u = tower u ^ 2 + move u := by
    have cast (a : Fin k) : P.freeLog (u : ℂ) a = (P.referenceLog (F.freeNode a) u : ℂ) := by
      apply Complex.ext
      · simpa only [Complex.ofReal_re] using (P.free_agreement a u hu).symm
      · simpa only [Complex.ofReal_im] using P.freeLog_real u hu a
    apply Complex.ofReal_injective
    change (P.referenceLog (F.freeNode l) u : ℂ) =
      ((((Real.exp^[length - 1]) (Real.exp (P.referenceLog (F.freeNode terminal) u) ^ 2)) ^ 2 +
        x * Real.exp (u - P.anchor) : ℝ) : ℂ)
    rw [Complex.ofReal_add, Complex.ofReal_pow, ← complex_exp_iterate_ofReal, Complex.ofReal_pow,
      Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_exp]
    simpa only [cast l, cast terminal, x, Complex.ofReal_sub] using formula (u : ℂ)
  intro t started z T T' offset
  refine ⟨realFormula t started, ?_⟩
  have smooth : DifferentiableAt ℝ f t := ((P.referenceLog_smooth _).differentiable (by simp)) t
  have towerDeriv : HasDerivAt tower T' t := freeBoundaryTower_hasDerivAt smooth.hasDerivAt (length - 1)
  have offsetDeriv : HasDerivAt move offset t := by
    simpa only [id_eq, one_mul, mul_one, move, offset] using
      ((hasDerivAt_id t).sub_const P.anchor).exp.const_mul x
  have squareDeriv : HasDerivAt (fun u => tower u ^ 2) (2 * T * T') t := by
    have square := towerDeriv.pow 2
    change HasDerivAt (fun u => tower u ^ 2) ((2 : ℝ) * T ^ (2 - 1) * T') t at square
    simpa only [show (2 - 1 : ℕ) = 1 by decide, pow_one] using square
  have totalDeriv : HasDerivAt (fun u => tower u ^ 2 + move u) (2 * T * T' + offset) t :=
    squareDeriv.add offsetDeriv
  have germ : P.referenceLog (F.freeNode l) =ᶠ[𝓝 t] fun u => tower u ^ 2 + move u := by
    filter_upwards [Ioi_mem_nhds started] with u hu
    exact realFormula u hu
  exact germ.deriv_eq.trans totalDeriv.deriv

/-- The real value and speed formulas of the free boundary tower.
Source: `02-flags.tex:327–336,449–467`. -/
theorem FreePath.boundaryTower_of_followsFreeRules (P : FreePath F) (rules : FollowsFreeRules P)
    {l : Fin k} {i : Fin m} (next : i.val = (F.freeNode l).val + 1) (dep : i ∉ range F.freeNode) :
    ∃ (length : ℕ) (chain : Fin (length + 1) → Fin m) (terminal : Fin k) (x : ℝ),
      0 < length ∧ chain 0 = i ∧ chain (Fin.last length) = F.freeNode terminal ∧
      (∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) ∧ 0 < x ∧
      ∀ t, P.start < t →
        let z := P.scale (F.freeNode terminal) t
        let T := (Real.exp^[length - 1]) (z ^ 2)
        let T' := freeBoundaryTowerDerivative z (P.rate (F.freeNode terminal) t) (length - 1)
        let offset := x * Real.exp (t - P.anchor)
        P.referenceLog (F.freeNode l) t = T ^ 2 + offset ∧
          P.rate (F.freeNode l) t = 2 * T * T' + offset := by
  obtain ⟨length, chain, terminal, x, nonzero, head, last, links, positive, mark, formula⟩ :=
    FreePath.boundaryTower_with_anchor_of_followsFreeRules P rules next dep
  exact ⟨length, chain, terminal, x, nonzero, head, last, links, positive, formula⟩

#print axioms FreePath.boundaryTower_with_anchor_of_followsFreeRules
#print axioms FreePath.boundaryTower_of_followsFreeRules

end Hilbert16.CleanRoom
