import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.Retest.PrefixSupport
/-! # Collected exponents of ordinary units

The ordinary log remainder and its fixed powers have no
monomial denominator, even after exposing the preceding slots.
Source: `05-elimination.tex:103–115,264–269,405–406,598–605,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k : ℕ} {f g : PacketFormula d n m k} {a : Space m}

theorem zero_mul_orders (left : ∀ γ ∈ f.exponents, γ = 0)
    (right : ∀ γ ∈ g.exponents, γ = 0) :
    ∀ γ ∈ (f.mul g).exponents, γ = 0 := by
  intro γ h
  rcases List.mem_append.mp h with outer | inner
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp outer
    obtain ⟨x, hx, found⟩ := List.mem_flatMap.mp hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp found
    have lx := left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
    have ry := right _ (List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩))
    change x.1 + y.1 = 0
    rw [lx, ry, zero_add]
  rcases List.mem_append.mp inner with hx | hy
  · exact left _ (List.mem_append_right _ hx)
  · exact right _ (List.mem_append_right _ hy)

theorem zero_const_orders (ps : List Instruction) (c : ℝ) :
    ∀ γ ∈ ((PacketFormula.const c : PacketFormula d n m k).exposed ps).exponents, γ = 0 := by
  simp [exposed, expose, exponents, products, innerExponents]

theorem zero_power_orders (ps : List Instruction)
    (h : ∀ γ ∈ (f.exposed ps).exponents, γ = 0) (p : ℕ) :
    ∀ γ ∈ ((f.pow p).exposed ps).exponents, γ = 0 := by
  induction p with
  | zero => exact zero_const_orders ps 1
  | succ p ih => exact zero_mul_orders (f := (f.pow p).exposed ps) (g := f.exposed ps) ih h

theorem zero_ordinary_orders (ps : List Instruction) {s : ℕ}
    (G : ComplexSpace s → ℂ) (U : Set (ComplexSpace s)) (j : Fin s → Fin n) :
    ∀ γ ∈ ((PacketFormula.analytic s G U (fun i => .ordinary (j i)) :
      PacketFormula d n m k).exposed ps).exponents, γ = 0 := by
  intro γ mem
  change γ ∈ (PacketFormula.analytic s G U (fun i => .ordinary (j i)) :
      PacketFormula d n m k).exponents at mem
  rcases List.mem_append.mp mem with outer | inner
  · exact List.mem_singleton.mp outer
  · obtain ⟨l, hl, hγ⟩ := List.mem_flatten.mp inner
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact List.mem_singleton.mp hγ

theorem zero_log_orders (ps : List Instruction) (c : ℝ) (u : Space n) :
    ∀ γ ∈ ((logUnit c u : PacketFormula d n m k).exposed ps).exponents, γ = 0 :=
  zero_ordinary_orders ps _ _ (logInputs u)

theorem zero_log_power_orders (ps : List Instruction) (c : ℝ) (u : Space n) (p : ℕ) :
    ∀ γ ∈ (((logUnit c u : PacketFormula d n m k).pow p).exposed ps).exponents, γ = 0 :=
  zero_power_orders ps (zero_log_orders ps c u) p

theorem moderateDivisors_of_zero (ps : List Instruction)
    (h : ∀ γ ∈ (f.exposed ps).exponents, γ = 0)
    (scale : ℕ → Space m) (width : ℕ → ℝ) : f.moderateDivisors ps scale width := by
  intro δ member neg
  rw [h _ member, exponentOfCoordinates_zero] at neg
  exact (lt_irrefl _ neg).elim

#print axioms moderateDivisors_of_zero
#print axioms zero_const_orders
#print axioms zero_power_orders
#print axioms zero_ordinary_orders
#print axioms zero_log_orders
#print axioms zero_log_power_orders

end Hilbert16.CleanRoom.PacketFormula
