import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ScalarReadback
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthSlots
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The single ordinary equation in a promotion

The stored width has strictly positive order. Multiplication by
the chosen sign leaves its constant coefficient zero, so the
limiting equation is the last ordinary variable.
Source: `05-elimination.tex:103–117,233–245,254–262,354–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m k d n : ℕ} {F : FlagSignature m k}

namespace Replacement

open PacketFormula

def promotionEquation (d n m k : ℕ) (sign : Bool) : PacketFormula (d + 1) (n + 1) m k :=
  .diff (.ordinary (Fin.last n)) (.mul (.const (lateralSign sign)) (.base (Fin.last d)))

theorem promotionEquation_admissible (sign : Bool) {a : ℕ → Space ((n + 1) + k)}
    {b : Space (n + 1)} {inputs : Fin (d + 1) → Space ((n + 1) + k) → ℝ}
    {scales : Space ((n + 1) + k) → Space m} :
    Admissible a b inputs scales (promotionEquation d n m k sign) :=
  ⟨trivial, trivial, trivial, trivial⟩

theorem promotionEquation_coefficients {c : Space (n + 1)}
    (Y : Fin (d + 1) → RealPacketField Tag F (n + 1) c) (A : PacketRegimeWitness (Y 0).core)
    (sign : Bool) (strict : StrictArray (Y (Fin.last d))) {R : RealPacketField Tag F (n + 1) c}
    (h : interpret Y A (promotionEquation d n m k sign) = some R) :
    R.Positive ∧ ∀ side, (R.core.tree.array side).coeff 0 =
      realCoefficientGerm (fun t : Space (n + 1) => t (Fin.last n))
        ((ContinuousLinearMap.proj (Fin.last n) : Space (n + 1) →L[ℝ] ℝ).analyticAt c) := by
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp h
  let I := CurrentState.initial Y A
  obtain ⟨X, Z, hX, hZ, formal⟩ := add_read Y computed
  obtain ⟨C, W, hC, hW, formalZ⟩ := mul_read Y hZ
  obtain ⟨S, base, hS, hBase, formalW⟩ := mul_read Y hW
  let past := CurrentState.Change.thenChange I X.change
    (CurrentState.Change.thenChange X.change.next C.change S.change)
  have strictBase : StrictArray (base.result S.change.next) := by
    intro side j hj
    have same : (base.result S.change.next).core.tree = (Y (Fin.last d)).core.tree :=
      base_tree_on Y past _ hBase
    rw [same]
    exact strict side j hj
  have strictW := strict_of_mul_right formalW (positive_const_on Y _ hS) strictBase
  have strictZ := strict_of_mul_right formalZ (positive_const_on Y _ hC) strictW
  refine ⟨positive_of_add formal (fun side μ lt => (ordinary_coefficients_on Y _ hX).2 side μ lt.ne)
    strictZ.positive, fun side => ?_⟩
  have added := formal side
  change ((out.result I).core.tree.array side).toHahnSeries =
    ((X.result I).core.tree.array side).toHahnSeries +
      ((Z.result X.change.next).core.tree.array side).toHahnSeries at added
  change ((out.result I).core.tree.array side).toHahnSeries.coeff 0 = _
  rw [added, HahnSeries.coeff_add]
  change ((X.result I).core.tree.array side).coeff 0 + ((Z.result X.change.next).core.tree.array side).coeff 0 = _
  rw [strictZ side 0 le_rfl, add_zero]
  exact (ordinary_coefficients_on Y _ hX).1 side

end Replacement

theorem Stage.regular_transverse {b : Space n}
    (Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b (0 : Space 1)))
    (i : Fin (d + 1))
    (coefficient : ∀ sign, ((Y i).core.tree.array sign).coeff 0 =
      realCoefficientGerm (fun t : Space (n + 1) => t (Fin.last n))
        ((ContinuousLinearMap.proj (Fin.last n) :
          Space (n + 1) →L[ℝ] ℝ).analyticAt (Fin.append b (0 : Space 1)))) :
    Stage.Regular Y (fun _ : Fin 1 => i) := by
  let L : Space (n + 1) →L[ℝ] Space 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj (Fin.last n)
  refine ⟨L, L.analyticAt _, fun _ side => (coefficient side).symm, ?_, ?_⟩
  · funext j
    change Fin.append b (0 : Space 1) (Fin.natAdd n (0 : Fin 1)) = 0
    rw [Fin.append_right]
    rfl
  · have eq : (fun x : Space 1 => L (Fin.append b x)) = id := by
      funext x j
      change Fin.append b x (Fin.natAdd n (0 : Fin 1)) = x j
      rw [Fin.append_right, Subsingleton.elim j 0]
    rw [eq, fderiv_id]
    exact Function.bijective_id

#print axioms Replacement.promotionEquation_coefficients
#print axioms Stage.regular_transverse

end Hilbert16.CleanRoom
