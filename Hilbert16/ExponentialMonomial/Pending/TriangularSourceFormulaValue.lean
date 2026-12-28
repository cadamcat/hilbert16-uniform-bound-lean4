import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual values of finite triangular scale source formulas -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

open scoped BigOperators

private theorem eval_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.eval v x + (PacketFormula.sum fs).eval v x =
      f.eval v x + (fs.map fun g => g.eval v x).sum
    rw [ih]

private theorem finRange_map_sum {n : ℕ} (f : Fin n → ℂ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp [List.finRange_zero]
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (fun t => f 0 + t) (ih (fun i => f i.succ))

private theorem filterMap_eval_sum_eq_map {α : Type} (p : α → Prop) [DecidablePred p] :
    ∀ (xs : List α) (kept full : α → ℂ),
      (∀ a ∈ xs, p a → kept a = full a) →
      (∀ a ∈ xs, ¬ p a → full a = 0) →
      ((xs.filterMap fun a => if p a then some (kept a) else none).sum) =
        (xs.map full).sum := by
  intro xs
  induction xs with
  | nil =>
    intro kept full _ _
    simp
  | cons a xs ih =>
    intro kept full hkept hdrop
    have ih' := ih kept full
      (fun b hb hp => hkept b (List.mem_cons_of_mem a hb) hp)
      (fun b hb hp => hdrop b (List.mem_cons_of_mem a hb) hp)
    by_cases hp : p a
    · have hs : (if p a then some (kept a) else none) = some (kept a) := ite_eq_left hp
      rw [List.filterMap_cons, hs, List.map_cons, List.sum_cons, List.sum_cons,
        hkept a List.mem_cons_self hp, ih']
    · have hn : (if p a then some (kept a) else none) = none := ite_eq_right hp
      rw [List.filterMap_cons, hn, List.map_cons, List.sum_cons,
        hdrop a List.mem_cons_self hp, zero_add, ih']

private theorem map_eval_filterMap_formula {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (p : Fin m → Prop) [DecidablePred p] (body : Fin m → PacketFormula C) :
    ∀ xs : List (Fin m),
      ((xs.filterMap fun q => if p q then some (body q) else none).map
          fun f => f.eval v x) =
        xs.filterMap fun q => if p q then some ((body q).eval v x) else none := by
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases hp : p a
    · have hs : (if p a then some (body a) else none) = some (body a) := ite_eq_left hp
      have hse : (if p a then some ((body a).eval v x) else none) =
          some ((body a).eval v x) := ite_eq_left hp
      rw [List.filterMap_cons, hs, List.map_cons, ih, List.filterMap_cons, hse]
    · have hn : (if p a then some (body a) else none) = none := ite_eq_right hp
      have hne : (if p a then some ((body a).eval v x) else none) = none :=
        ite_eq_right hp
      rw [List.filterMap_cons, hn, ih, List.filterMap_cons, hne]

private theorem later_scale_sum_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (scale : Fin m → ℂ) (depth : ℕ) (l : Fin m)
    (ih : ∀ q : Fin m, l < q →
      (triangularSourceScaleFormula C sign band depth q).eval v x = scale q) :
    (PacketFormula.sum ((List.finRange m).filterMap fun q =>
        if l < q then
          some (.mul (.constant (F.coefficient l q : ℂ))
            (triangularSourceScaleFormula C sign band depth q))
        else none)).eval v x =
      ((List.finRange m).map fun q => (F.coefficient l q : ℂ) * scale q).sum := by
  rw [eval_sum, map_eval_filterMap_formula v x (fun q => l < q)
    (fun q => PacketFormula.mul (PacketFormula.constant (F.coefficient l q : ℂ))
      (triangularSourceScaleFormula C sign band depth q))]
  refine filterMap_eval_sum_eq_map (fun q => l < q) (List.finRange m)
    (fun q => (PacketFormula.mul (PacketFormula.constant (F.coefficient l q : ℂ))
      (triangularSourceScaleFormula C sign band depth q)).eval v x)
    (fun q => (F.coefficient l q : ℂ) * scale q) ?_ ?_
  · intro q _ hq
    simp only [PacketFormula.eval]
    rw [ih q hq]
  · intro q _ hq
    have hle : q ≤ l := not_lt.mp hq
    rw [show (F.coefficient l q : ℂ) = 0 by exact_mod_cast F.triangular l q hle, zero_mul]

/-- The supplied depth dominates the remaining strict triangular chain.
At a free node use CurrentRoom.free_scale; at a dependent node use its exact
flag equation, F.triangular to remove q<=l, and the induction at later q.
The zero-depth fallback is never used under this explicit depth bound.
Source: 02-flags.tex:33–49; 04-calculus.tex:315–336,407–452. -/
theorem triangularSourceScaleFormula_value {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {band : Fin m} (S : CurrentRoom C sign band)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (hx : x ∈ S.domain)
    (hbackground : ∀ q : Fin m, v (.background sign band q) x =
      (C.background sign band q).value (S.background q) x)
    (depth : ℕ) (l : Fin m) (hdepth : m - l.val ≤ depth) :
    (triangularSourceScaleFormula C sign band depth l).eval v x = S.scaleValue l x := by
  induction depth generalizing l with
  | zero =>
    have hlt : l.val < m := l.isLt
    omega
  | succ depth ih =>
    rw [triangularSourceScaleFormula.eq_2]
    by_cases hfree : l ∈ Set.range F.freeNode
    · rw [dite_eq_left hfree]
      simp only [PacketFormula.eval]
      have hnode : F.freeNode (Classical.choose hfree) = l := Classical.choose_spec hfree
      have hcoord := (S.free_scale (Classical.choose hfree) x hx).symm
      rw [hnode] at hcoord
      exact hcoord
    · rw [dite_eq_right hfree]
      simp only [PacketFormula.eval]
      have hrest : ∀ q : Fin m, l < q → m - q.val ≤ depth := by
        intro q hq
        have hqlt : l.val < q.val := hq
        have hqm : q.val < m := q.isLt
        omega
      have hsum :
          (PacketFormula.sum ((List.finRange m).filterMap fun q =>
            if l < q then
              some (.mul (.constant (F.coefficient l q : ℂ))
                (triangularSourceScaleFormula C sign band depth q))
            else none)).eval v x =
          ∑ q : Fin m, (F.coefficient l q : ℂ) * S.scaleValue q x := by
        rw [later_scale_sum_eval v x (fun q => S.scaleValue q x) depth l
          (fun q hq => ih q (hrest q hq))]
        exact finRange_map_sum _
      have hflag := (S.flag_equations x hx).2 l hfree
      apply congrArg Complex.exp
      rw [hsum, hbackground l, hflag]
      apply congrArg (fun t => t + (C.background sign band l).value (S.background l) x)
      apply Finset.sum_congr rfl
      intro q _
      apply congrArg (fun t => (F.coefficient l q : ℂ) * t)
      rfl

end Hilbert16.ExponentialMonomial
