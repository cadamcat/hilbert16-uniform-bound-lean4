import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-! # Nonzero constant tails on full independent-coordinate domains -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

private def constantLiftedFunction (Tag : Type) (d : ℕ) (c : ℂ) : LiftedFunction Tag d where
  Representative := Tag
  tag := id
  domain := fun _ => univ
  domain_open := fun _ => isOpen_univ
  value := fun _ _ => c
  smooth := fun _ => contDiffOn_const
  overlap := fun _ _ _ _ _ => rfl

private def constantTailArray (m n : ℕ) (b : Space n) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm b) := by
  classical
  exact {
    coeff := fun ν => if ν = 0 then 1 else 0
    prefixLeftFinite := by
      apply Retest.PrefixLeftFinite.of_finite
      refine (Set.finite_singleton (0 : Retest.FlagExponent m)).subset ?_
      intro ν hν
      change ν = 0
      by_contra hn
      change (if ν = 0 then (1 : ComplexOrdinaryGerm b) else 0) ≠ 0 at hν
      exact hν (by simp only [hn, ite_false]) }

private def constantTailCoefficient {m n : ℕ} (b : Space n) (ν : Retest.FlagExponent m) :
    OrdinaryCoefficient n b (if ν = 0 then 1 else 0) := by
  classical
  exact {
    domain := univ
    domain_open := isOpen_univ
    contains_germ := mem_univ _
    value := fun _ => if ν = 0 then 1 else 0
    analytic := analyticOnNhd_const
    coefficient_germ := by
      by_cases hν : ν = 0 <;> simp only [hν, ite_true, ite_false] <;> rfl }

private theorem exponent_coordinates_zero (m : ℕ) :
    exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
  simpa only [exponentOfCoordinates_zero] using
    exponentCoordinates_ofCoordinates m (0 : Space m)

private theorem exponent_of_coordinates_eq_zero {m : ℕ} (ν : Space m) :
    exponentOfCoordinates m ν = 0 ↔ ν = 0 := by
  constructor
  · intro h
    have hcoords := congrArg (exponentCoordinates m) h
    simpa only [exponentCoordinates_ofCoordinates, exponent_coordinates_zero] using hcoords
  · rintro rfl
    exact exponentOfCoordinates_zero m

/-- The constant one has only zero children and its nonzero terminal
coefficient is the ordinary analytic unit. -/
def constantTailTree (m n : ℕ) (b : Space n) : PacketTree m n b where
  children := fun _ _ _ => {0}
  children_left_finite := fun _ _ _ _ =>
    (Set.finite_singleton 0).subset Set.inter_subset_left
  array := fun _ => constantTailArray m n b
  absent_leaf := by
    classical
    intro sign ν j hnot
    have hν : ν ≠ 0 := by
      intro h
      apply hnot
      simp only [h, Pi.zero_apply, mem_singleton_iff]
    change (if exponentOfCoordinates m ν = 0 then (1 : ComplexOrdinaryGerm b) else 0) = 0
    rw [ite_eq_right_iff]
    intro h
    exact (hν ((exponent_of_coordinates_eq_zero ν).mp h)).elim

/-- A nonzero tail exists at every start depth, including the ordinary
terminal level. Every representative has the entire independent domain;
there is no empty-domain realization. Source: 04-calculus.tex:95–109,1080–1087. -/
def constantLaterTailAtlas (Tag : Type) {m k : ℕ} (F : FlagSignature m k)
    (n : ℕ) (b : Space n) (start : Fin (m + 1)) : LaterTailAtlas Tag F n b start := by
  classical
  exact {
    tree := constantTailTree m n b
    raw := fun _ α => constantLiftedFunction Tag (n + k) (if α.2 = 0 then 1 else 0)
    raw_independent := fun _ _ _ _ _ _ _ _ _ _ => rfl
    earlier_zero := by
      intro sign ν hν j hj
      have hzero : ν = 0 := by
        by_contra hn
        exact hν (by simp only [constantTailTree, constantTailArray, hn, ite_false])
      rw [hzero, exponent_coordinates_zero]
      rfl
    coefficient := fun _ ν => constantTailCoefficient b (exponentOfCoordinates m ν)
    terminal_identity := by
      intro sign ν r x htail hx hordinary
      change (if ν = 0 then (1 : ℂ) else 0) =
        if exponentOfCoordinates m ν = 0 then (1 : ℂ) else 0
      simp only [exponent_of_coordinates_eq_zero]
    absent_raw := by
      intro sign j α a htail ha r x hx
      have ha0 : a ≠ 0 := by simpa only [constantTailTree, mem_singleton_iff] using ha
      have hsnoc : (Fin.snoc α a : Space (j.val + 1)) ≠ 0 := by
        intro h
        have hlast := congrFun h (Fin.last j.val)
        apply ha0
        simpa using hlast
      change (if (Fin.snoc α a : Space (j.val + 1)) = 0 then (1 : ℂ) else 0) = 0
      exact if_neg hsnoc }

/-- With any actual retained lift, the constant tail has a nonzero leaf
and an actual representative equal to one on the full independent space. -/
theorem constant_tail_atlas_nonvacuity {Tag : Type} (tag : Tag) {m k : ℕ}
    (F : FlagSignature m k) (n : ℕ) (b : Space n) (start : Fin (m + 1)) :
    ∃ V : LaterTailAtlas Tag F n b start,
      (∀ sign, (V.tree.array sign).coeff 0 = 1) ∧
      ∀ sign, ∃ r : (V.raw sign ⟨start, 0⟩).Representative,
        (V.raw sign ⟨start, 0⟩).tag r = tag ∧
        (V.raw sign ⟨start, 0⟩).domain r = univ ∧
        (V.raw sign ⟨start, 0⟩).value r = fun _ => 1 := by
  classical
  refine ⟨constantLaterTailAtlas Tag F n b start, ?_, ?_⟩
  · intro sign
    simp [constantLaterTailAtlas, constantTailTree, constantTailArray]
  · intro sign
    refine ⟨tag, rfl, rfl, ?_⟩
    funext x
    simp [constantLaterTailAtlas, constantLiftedFunction]

/-- Identical actual functions have two-way local coverage on their
original open representative domains. -/
theorem LocalLiftedInclusion.identity {Tag : Type} {d : ℕ} (f : LiftedFunction Tag d) :
    LocalLiftedInclusion f f where
  represented := fun r x hx =>
    ⟨f.domain r, r, f.domain_open r, hx, subset_rfl, subset_rfl, rfl, fun _ _ => rfl⟩

/-- The zero tail also uses full actual representative domains. -/
def zeroLaterTailAtlas (Tag : Type) {m k : ℕ} (F : FlagSignature m k)
    (n : ℕ) (b : Space n) (start : Fin (m + 1)) : LaterTailAtlas Tag F n b start where
  tree := {
    children := fun _ _ _ => ∅
    children_left_finite := by intros; exact Set.finite_empty.subset Set.inter_subset_left
    array := fun _ => {
      coeff := fun _ => 0
      prefixLeftFinite := by
        apply Retest.PrefixLeftFinite.of_finite
        simpa [Function.support] using (Set.finite_empty : (∅ : Set (Retest.FlagExponent m)).Finite) }
    absent_leaf := by intros; rfl }
  raw := fun _ _ => constantLiftedFunction Tag (n + k) 0
  raw_independent := fun _ _ _ _ _ _ _ _ _ _ => rfl
  earlier_zero := by intro sign ν hν; exact (hν rfl).elim
  coefficient := fun _ _ => {
    domain := univ
    domain_open := isOpen_univ
    contains_germ := mem_univ _
    value := fun _ => 0
    analytic := analyticOnNhd_const
    coefficient_germ := rfl }
  terminal_identity := by intros; rfl
  absent_raw := by intros; rfl

#print axioms constantLaterTailAtlas
#print axioms constant_tail_atlas_nonvacuity
#print axioms LocalLiftedInclusion.identity
#print axioms zeroLaterTailAtlas

end Hilbert16.Blueprint
