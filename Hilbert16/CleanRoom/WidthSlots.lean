import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.ScalarReadback
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The stored width and its equation across the fresh-variable moves -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Stage

variable {Tag : Type} {m n l k : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}

/-- A vanishing coefficient germ stays zero under an ordinary pullback. -/
theorem Pull.coeff_zero {φ : Space l → Space n} {π : Space (l + k) → Space (n + k)}
    {ci : ComplexSpace (l + k) → ComplexSpace (n + k)} {X : RealPacketField Tag F n b}
    {Z : PacketCore Tag F l c} (h : Pull φ π ci X Z) (hφ : Tendsto φ (𝓝 c) (𝓝 b))
    {sign : Bool} {ν : Retest.FlagExponent m}
    (zero : (X.core.tree.array sign).coeff ν = 0) : (Z.tree.array sign).coeff ν = 0 := by
  have g := h.2.2.2.2.2.2.2.2.2.1 sign ν
  simp only at g
  rw [zero] at g
  have out : ((Quotient.out ((0 : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) : Space n → ℂ) :
      Germ (𝓝 b) ℂ) = ((0 : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) := Quotient.out_eq _
  rw [ZeroMemClass.coe_zero] at out
  have ev : (Quotient.out ((0 : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) : Space n → ℂ) =ᶠ[𝓝 b]
      (fun _ => (0 : ℂ)) := Germ.coe_eq.mp out
  have ev' : (Quotient.out ((0 : ComplexOrdinaryGerm b) : Germ (𝓝 b) ℂ) ∘ φ : Space l → ℂ) =ᶠ[𝓝 c]
      (fun _ => (0 : ℂ)) := hφ.eventually ev
  apply Subtype.ext
  rw [g, ZeroMemClass.coe_zero]
  exact Germ.coe_eq.mpr ev'

end Stage

namespace Move

variable {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}

theorem ordinary_tendsto : ∀ {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c),
    Tendsto M.ordinary (𝓝 c) (𝓝 b)
  | _, _, _, _, .affine b c L => by
      have h := (affineOrdinaryMap_analytic b c L c).continuousAt.tendsto
      rwa [affineOrdinaryMap_base] at h
  | _, _, _, _, .passive (n := n) (q := q) b r _ _ => by
      have h := (passiveOrdinaryProjection (𝕜 := ℝ) n q).continuous.tendsto (Fin.append b r)
      have base : passiveOrdinaryProjection (𝕜 := ℝ) n q (Fin.append b r) = b := by
        funext j
        simp [passiveOrdinaryProjection, coordinateSelector]
      rwa [base] at h
  | _, _, _, _, .section n => by
      have cont : Continuous (fun t : Space n => (Fin.snoc t 0 : Space (n + 1))) := by
        refine continuous_pi fun j => ?_
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Fin.snoc_last]
          exact continuous_const
        · simp only [Fin.snoc_castSucc]
          exact continuous_apply i
      have h := cont.tendsto (0 : Space n)
      have base : (Fin.snoc (0 : Space n) 0 : Space (n + 1)) = 0 := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
      rw [base] at h
      exact h

/-- A slot coefficient that vanishes before a move vanishes after it. -/
theorem slots_coeff_zero (M : Move b c) (Y : Fin (d + 1) → RealPacketField Tag F n b)
    (ok : (M.calculate Y).isSome) (i : Fin (d + 1)) {sign : Bool} {ν : Retest.FlagExponent m}
    (zero : ((Y i).core.tree.array sign).coeff ν = 0) :
    ((M.slots Y ok i).core.tree.array sign).coeff ν = 0 :=
  Stage.Pull.coeff_zero (((M.calculate Y).get ok).property.2 i) M.ordinary_tendsto zero

theorem slots_strict (M : Move b c) (Y : Fin (d + 1) → RealPacketField Tag F n b)
    (ok : (M.calculate Y).isSome) (i : Fin (d + 1)) (h : PacketFormula.StrictArray (Y i)) :
    PacketFormula.StrictArray (M.slots Y ok i) :=
  fun _ μ le => slots_coeff_zero M Y ok i (h _ μ le)

end Move

namespace PacketFormula

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core)

theorem positive_of_add {R X Z : RealPacketField Tag F n b}
    (formal : ∀ sign, (R.core.tree.array sign).toHahnSeries =
      (X.core.tree.array sign).toHahnSeries + (Z.core.tree.array sign).toHahnSeries)
    (hX : X.Positive) (hZ : Z.Positive) : R.Positive := by
  intro sign μ lt
  change (R.core.tree.array sign).toHahnSeries.coeff μ = 0
  rw [formal, HahnSeries.coeff_add]
  change (X.core.tree.array sign).coeff μ + (Z.core.tree.array sign).coeff μ = 0
  rw [hX sign μ lt, hZ sign μ lt, add_zero]

end PacketFormula

namespace Replacement

open PacketFormula

variable {Tag : Type} {m k d n : ℕ} {F : FlagSignature m k} {c : Space (n + 2)}
  (Y : Fin (d + 1) → RealPacketField Tag F (n + 2) c) (A : PacketRegimeWitness (Y 0).core)

/-- The width equation of a positive stored width is positive. -/
theorem widthEquation_positive (power : ℕ) (pos : (Y (Fin.last d)).Positive)
    {R : RealPacketField Tag F (n + 2) c}
    (h : interpret Y A (widthEquation d n m k power) = some R) : R.Positive := by
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp h
  let S := CurrentState.initial Y A
  obtain ⟨X, Z, hX, hZ, formal⟩ := add_read Y computed
  obtain ⟨C, P, hC, hP, formalZ⟩ := mul_read Y hZ
  obtain ⟨W, U, hW, hU, formalP⟩ := mul_read Y hP
  have base (past : S.Change) {out : past.next.Execution}
      (hBase : interpretOn Y (.base (Fin.last d)) past.next = some out) : (out.result past.next).Positive := by
    change (out.result past.next).core.tree.array.IsPositive
    rw [base_tree_on Y past _ hBase]
    exact pos
  let past := CurrentState.Change.thenChange S X.change C.change
  have posW := positive_pow_on Y A base power past hW
  exact positive_of_add formal (fun side μ lt => (ordinary_coefficients_on Y _ hX).2 side μ lt.ne)
    (positive_of_mul formalZ (positive_const_on Y (-1) hC)
      (positive_of_mul formalP posW (fun side μ lt => (ordinary_coefficients_on Y _ hU).2 side μ lt.ne)))

/-- The width equation calls no analytic operation. -/
theorem widthEquation_admissible (power : ℕ) {a : ℕ → Space ((n + 2) + k)} {b : Space (n + 2)}
    {inputs : Fin (d + 1) → Space ((n + 2) + k) → ℝ} {scales : Space ((n + 2) + k) → Space m} :
    Admissible a b inputs scales (widthEquation d n m k power) :=
  ⟨trivial, trivial, admissible_pow (f := .base (Fin.last d)) trivial power, trivial⟩

end Replacement

#print axioms Stage.Pull.coeff_zero
#print axioms Move.ordinary_tendsto
#print axioms Move.slots_strict
#print axioms PacketFormula.positive_of_add
#print axioms Replacement.widthEquation_positive
#print axioms Replacement.widthEquation_admissible

end Hilbert16.CleanRoom
