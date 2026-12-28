import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.NetWidthProduct
import Hilbert16.CleanRoom.StoredFactors
/-! # Reading the exponents of a collected formula

A formula is read in the table of already computed pure
monomial slots. The test on the exponent of each product
is repeated inside every jet and analytic argument.
Source: `05-elimination.tex:264–281,283–317,419–423,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k d s : ℕ} {P : Space m → Prop} {f g : PacketFormula d n m k}
  {α : Space m} {known : ℕ → Option (Space m)}

def allTerms (P : Space m → Prop) (known : ℕ → Option (Space m))
    (f : PacketFormula d n m k) : Prop :=
  ∀ γ ∈ (f.expose known).exponents, P γ

def allReadings (P : Space m → Prop) (f : PacketFormula d n m k) : Prop :=
  ∀ known : ℕ → Option (Space m), (∀ i : Fin d, ∀ γ, known i.val = some γ → P γ) →
    f.allTerms P known

theorem allReadings.monomial (h : P α) :
    allReadings P (.monomial α : PacketFormula d n m k) := by
  intro _ _
  simpa [allTerms, expose, exponents, products, innerExponents] using h

theorem allReadings.base (zero : P 0) (j : Fin d) :
    allReadings P (.base j : PacketFormula d n m k) := by
  intro table names
  unfold allTerms
  rw [expose]
  split
  · next eq => simpa [exponents, products, innerExponents] using names j _ eq
  · simpa [exponents, products, innerExponents] using zero

theorem allReadings.ordinary (zero : P 0) (i : Fin n) :
    allReadings P (.ordinary i : PacketFormula d n m k) := by
  intro _ _
  simpa [allTerms, expose, exponents, products, innerExponents] using zero

theorem allReadings.const (zero : P 0) (c : ℝ) :
    allReadings P (.const c : PacketFormula d n m k) := by
  intro _ _
  simpa [allTerms, expose, exponents, products, innerExponents] using zero

theorem allReadings.add (left : allReadings P f) (right : allReadings P g) :
    allReadings P (.add f g) := by
  intro table names γ mem
  rw [expose, exponents, products, innerExponents, List.map_append] at mem
  rcases List.mem_append.mp mem with outer | inner
  · exact (List.mem_append.mp outer).elim
      (fun h => left table names _ (List.mem_append_left _ h))
      (fun h => right table names _ (List.mem_append_left _ h))
  · exact (List.mem_append.mp inner).elim
      (fun h => left table names _ (List.mem_append_right _ h))
      (fun h => right table names _ (List.mem_append_right _ h))

theorem allReadings.mul (left : allReadings P f) (right : allReadings P g)
    (sum : ∀ a b, P a → P b → P (a + b)) : allReadings P (.mul f g) := by
  intro table names γ mem
  rw [expose, exponents, products, innerExponents] at mem
  rcases List.mem_append.mp mem with outer | inner
  · obtain ⟨_, hx, rfl⟩ := List.mem_map.mp outer
    obtain ⟨x, first, pair⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, second, rfl⟩ := List.mem_map.mp pair
    exact sum _ _ (left table names _ (List.mem_append_left _ (List.mem_map_of_mem first)))
      (right table names _ (List.mem_append_left _ (List.mem_map_of_mem second)))
  · exact (List.mem_append.mp inner).elim
      (fun h => left table names _ (List.mem_append_right _ h))
      (fun h => right table names _ (List.mem_append_right _ h))

theorem allReadings.deriv (h : allReadings P f) (zero : P 0) (i : Fin n) :
    allReadings P (.deriv i f) := by
  intro table names γ mem
  change γ ∈ [0] ++ (f.expose table).exponents at mem
  rcases List.mem_append.mp mem with outer | inner
  · obtain rfl := List.mem_singleton.mp outer
    exact zero
  · exact h table names γ inner

theorem allReadings.freeDeriv (h : allReadings P f) (zero : P 0) (i : Fin k) :
    allReadings P (.freeDeriv i f) := by
  intro table names γ mem
  change γ ∈ [0] ++ (f.expose table).exponents at mem
  rcases List.mem_append.mp mem with outer | inner
  · obtain rfl := List.mem_singleton.mp outer
    exact zero
  · exact h table names γ inner

theorem allReadings.analytic {fs : Fin s → PacketFormula d n m k} (zero : P 0)
    (G : ComplexSpace s → ℂ) (O : Set (ComplexSpace s)) (args : ∀ j, allReadings P (fs j)) :
    allReadings P (.analytic s G O fs) := by
  intro table names γ mem
  change γ ∈ [0] ++ (List.ofFn fun i => ((fs i).expose table).exponents).flatten at mem
  rcases List.mem_append.mp mem with outer | inner
  · obtain rfl := List.mem_singleton.mp outer
    exact zero
  · obtain ⟨xs, listed, seen⟩ := List.mem_flatten.mp inner
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp listed
    exact args j table names γ seen

theorem allReadings.numerator (j : Fin d) (G : PacketFormula d n m k) (ν μ : Space m)
    (paid : allReadings P ((PacketFormula.base j).mul (G.mul (.monomial μ)))) :
    allReadings P ((numeratorUnit j G ν).mul (.monomial (ν + μ))) := by
  intro table names γ mem
  rw [numerator_exponents] at mem
  exact paid table names γ mem

#print axioms allReadings.mul
#print axioms allReadings.analytic
#print axioms allReadings.numerator

end Hilbert16.CleanRoom.PacketFormula
