import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.LeadingNormalization
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Formal leading-exponent skeleton for real packet normalization

The quotient of a positive real packet field by its first current-scale
monomial has translated terminal arrays. This file records the purely formal
part of that construction: existence and nonnegativity of the first exponent,
and positivity and support-finiteness of the translated arrays. The analytic
packet-data construction is tracked separately.
-/

noncomputable section

namespace Hilbert16.EliminationNormalization

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The first nonzero paired exponent exists for a nonzero terminal array. -/
theorem first_exponent_exists (P : RealPacketField Tag F n b)
    (hnonzero : ¬ P.core.tree.array.IsZero) :
    ∃ ν : Retest.FlagExponent m, (∃ sign, (P.core.tree.array sign).coeff ν ≠ 0) ∧
      ∀ sign μ, μ < ν → (P.core.tree.array sign).coeff μ = 0 :=
  first_paired_coefficient P.core.tree.array hnonzero

/-- The first nonzero exponent of a positive array is nonnegative. -/
theorem first_exponent_nonnegative (P : RealPacketField Tag F n b)
    (hpositive : P.Positive) (ν : Retest.FlagExponent m)
    (hex : (∃ sign, (P.core.tree.array sign).coeff ν ≠ 0)) :
    0 ≤ ν := by
  by_contra hlt
  push Not at hlt
  obtain ⟨sign, hne⟩ := hex
  exact hne (hpositive sign ν hlt)

/-- The translated array has the exact shifted-coefficient rule. -/
theorem shifted_coeff (P : RealPacketField Tag F n b)
    (ν₀ : Retest.FlagExponent m) (sign : Bool) (μ : Retest.FlagExponent m) :
    (Retest.CoefficientArray.shift (-ν₀) (P.core.tree.array sign)).coeff μ =
      (P.core.tree.array sign).coeff (μ + ν₀) := by
  rw [Retest.CoefficientArray.coeff_shift, sub_neg_eq_add]

/-- The zero exponent has all zero coordinates. -/
theorem exponentCoordinates_zero_fun :
    exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have hhead : (ofLex (0 : Retest.FlagExponent (m + 1))).1 = (0 : ℝ) := rfl
    have htail0 : (ofLex (0 : Retest.FlagExponent (m + 1))).2 =
        (0 : Retest.FlagExponent m) := rfl
    calc exponentCoordinates (m + 1) (0 : Retest.FlagExponent (m + 1))
        = Fin.cons (0 : ℝ) (0 : Space m) := by
          simp only [exponentCoordinates, hhead, htail0, ih]
      _ = 0 := by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp

/-- Every coordinate of the zero exponent vanishes. -/
theorem exponentCoordinates_zero_eq (i : Fin m) :
    exponentCoordinates m (0 : Retest.FlagExponent m) i = 0 := by
  rw [exponentCoordinates_zero_fun]
  rfl

/-- The translated array stays positive when `ν₀` is the first exponent. -/
theorem shifted_positive (P : RealPacketField Tag F n b)
    (ν₀ : Retest.FlagExponent m)
    (hfirst : ∀ sign μ, μ < ν₀ → (P.core.tree.array sign).coeff μ = 0)
    (sign : Bool) (μ : Retest.FlagExponent m) (hμ : μ < 0) :
    (Retest.CoefficientArray.shift (-ν₀) (P.core.tree.array sign)).coeff μ = 0 := by
  rw [shifted_coeff]
  apply hfirst sign _ _
  calc μ + ν₀ < 0 + ν₀ := by gcongr
    _ = ν₀ := zero_add ν₀

/-- Every exponential monomial never vanishes. -/
theorem monomial_ne_zero (P : RealPacketField Tag F n b)
    (ν : Retest.FlagExponent m) (x : Space (n + k)) :
    P.monomial ν x ≠ 0 := by
  simp only [RealPacketField.monomial]
  exact Real.exp_ne_zero _

/-- Current scales agree with the analytic scale function on the domain. -/
theorem scale_eq_realScaleFunction (P : RealPacketField Tag F n b)
    (x : Space (n + k)) (hx : x ∈ P.core.realDomain) (i : Fin m) :
    P.scale x i = P.core.realScaleFunction x i := by
  simp only [RealPacketField.scale, dif_pos hx]
  rw [P.core.realScale_identity x hx i]

/-- The exponent-zero monomial is one, so the trivial quotient is the identity. -/
theorem monomial_zero_eq_one (P : RealPacketField Tag F n b)
    (x : Space (n + k)) :
    P.monomial 0 x = 1 := by
  simp only [RealPacketField.monomial, exponentCoordinates_zero_eq]
  simp

/-- Reflexivity of the same-flag relation. -/
theorem SamePacketFlag.refl' (P : RealPacketField Tag F n b) :
    SamePacketFlag P P where
  ordinary_subset := Set.Subset.rfl
  free_eq := rfl
  domain_subset := Set.Subset.rfl
  background_atlas := rfl
  background := rfl
  logarithm := rfl
  lift := fun _ _ => rfl
  scale := fun _ _ => rfl

/-- Transitivity of the same-flag relation, for chaining flag refinements. -/
theorem SamePacketFlag.trans' {P Q R : RealPacketField Tag F n b}
    (H1 : SamePacketFlag P Q) (H2 : SamePacketFlag Q R) :
    SamePacketFlag P R where
  ordinary_subset := H2.ordinary_subset.trans H1.ordinary_subset
  free_eq := H2.free_eq.trans H1.free_eq
  domain_subset := H2.domain_subset.trans H1.domain_subset
  background_atlas := H2.background_atlas.trans H1.background_atlas
  background := H2.background.trans H1.background
  logarithm := H2.logarithm.trans H1.logarithm
  lift := fun x hx => (H2.lift x hx).trans (H1.lift x (H2.domain_subset hx))
  scale := fun x hx => (H2.scale x hx).trans (H1.scale x (H2.domain_subset hx))

#print axioms SamePacketFlag.trans'

/-- Each scale coordinate is analytic on the domain. -/
theorem scaleComponent_analyticOnNhd (P : RealPacketField Tag F n b) (i : Fin m) :
    AnalyticOnNhd ℝ (fun x => P.core.realScaleFunction x i) P.core.realDomain := by
  have hL : AnalyticOnNhd ℝ (ContinuousLinearMap.proj i : (Space m →L[ℝ] ℝ)) Set.univ :=
    ContinuousLinearMap.analyticOnNhd _ _
  have hcomp := hL.comp P.core.realScale_analytic (Set.mapsTo_univ _ _)
  have heq : (ContinuousLinearMap.proj i : (Space m →L[ℝ] ℝ)) ∘ P.core.realScaleFunction =
      (fun x => P.core.realScaleFunction x i) := rfl
  rw [heq] at hcomp
  exact hcomp

/-- Every exponential monomial is analytic on the domain. -/
theorem monomial_analyticOnNhd (P : RealPacketField Tag F n b)
    (ν : Retest.FlagExponent m) :
    AnalyticOnNhd ℝ (fun x => P.monomial ν x) P.core.realDomain := by
  have hsum : AnalyticOnNhd ℝ
      (∑ i ∈ Finset.univ,
        fun x => exponentCoordinates m ν i * P.core.realScaleFunction x i)
      P.core.realDomain :=
    Finset.analyticOnNhd_sum Finset.univ
      (fun i _ => analyticOnNhd_const.mul (scaleComponent_analyticOnNhd P i))
  have hneg : AnalyticOnNhd ℝ
      (-(∑ i ∈ Finset.univ,
        fun x => exponentCoordinates m ν i * P.core.realScaleFunction x i))
      P.core.realDomain := hsum.neg
  have hexpcomp : AnalyticOnNhd ℝ
      (Real.exp ∘ (-(∑ i ∈ Finset.univ,
        fun x => exponentCoordinates m ν i * P.core.realScaleFunction x i)))
      P.core.realDomain :=
    analyticOnNhd_rexp.comp hneg (Set.mapsTo_univ _ _)
  have heq : Set.EqOn
      (Real.exp ∘ (-(∑ i ∈ Finset.univ,
        fun x => exponentCoordinates m ν i * P.core.realScaleFunction x i)))
      (fun x => P.monomial ν x) P.core.realDomain := by
    intro x hx
    show Real.exp (-((∑ i ∈ Finset.univ,
      fun y => exponentCoordinates m ν i * P.core.realScaleFunction y i) x)) =
      P.monomial ν x
    rw [Finset.sum_apply]
    simp only [RealPacketField.monomial]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [scale_eq_realScaleFunction P x hx i]
  exact AnalyticOnNhd.congr P.core.realDomain_open hexpcomp heq

/-- The quotient by a monomial is analytic on the domain. -/
theorem quotient_analyticOnNhd (P : RealPacketField Tag F n b)
    (ν : Retest.FlagExponent m) :
    AnalyticOnNhd ℝ (fun x => P.value x / P.monomial ν x) P.core.realDomain :=
  P.analytic.div (monomial_analyticOnNhd P ν)
    (fun x _ => monomial_ne_zero P ν x)

/-- Exponent coordinates add pointwise. -/
theorem exponentCoordinates_add (x y : Retest.FlagExponent m) :
    exponentCoordinates m (x + y) = exponentCoordinates m x + exponentCoordinates m y := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have hhead : (ofLex (x + y)).1 = (ofLex x).1 + (ofLex y).1 := rfl
    have htail : (ofLex (x + y)).2 = (ofLex x).2 + (ofLex y).2 := rfl
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [exponentCoordinates, Fin.cons_zero, Pi.add_apply, hhead]
    · intro j
      simp only [exponentCoordinates, Fin.cons_succ, Pi.add_apply, htail, ih]

/-- Exponentials of sums split over the coordinate sum. -/
theorem monomial_add (P : RealPacketField Tag F n b)
    (μ ν : Retest.FlagExponent m) (x : Space (n + k)) :
    P.monomial (μ + ν) x = P.monomial μ x * P.monomial ν x := by
  have hsum : (∑ i, (exponentCoordinates m μ i + exponentCoordinates m ν i)
        * P.scale x i)
      = (∑ i, exponentCoordinates m μ i * P.scale x i)
        + (∑ i, exponentCoordinates m ν i * P.scale x i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [RealPacketField.monomial, exponentCoordinates_add, Pi.add_apply, hsum,
    neg_add_rev, Real.exp_add, mul_comm]

/-- Prefix restriction distributes over pointwise addition. -/
theorem takePrefix_add (ν c : Space m) (j : Fin m) :
    PacketLabel.takePrefix (ν + c) j =
      PacketLabel.takePrefix ν j + PacketLabel.takePrefix c j := by
  funext i
  simp only [PacketLabel.takePrefix, Pi.add_apply]

/-- The translated child sets: shift every child exponent by the fixed
prefix coordinates. -/
def shiftedChildren (T : PacketTree m n b) (c : Space m) :
    Bool → (j : Fin m) → Space j.val → Set ℝ :=
  fun sign j α => (fun a => a - c j) '' (T.children sign j (α + PacketLabel.takePrefix c j))

/-- Translated child sets stay finite below every ceiling. -/
theorem shiftedChildren_left_finite (T : PacketTree m n b) (c : Space m)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    (shiftedChildren T c sign j α ∩ Set.Iic M).Finite := by
  classical
  have hS := T.children_left_finite sign j (α + PacketLabel.takePrefix c j) (M + c j)
  have heq : shiftedChildren T c sign j α ∩ Set.Iic M =
      (fun a => a - c j) '' (T.children sign j (α + PacketLabel.takePrefix c j) ∩ Set.Iic (M + c j)) := by
    ext x
    simp only [shiftedChildren, Set.mem_image, Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hx⟩
      refine ⟨a, ⟨ha, ?_⟩, rfl⟩
      have : a = (a - c j) + c j := by ring
      linarith
    · rintro ⟨a, ⟨ha, haM⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      have : a - c j ≤ M ↔ a ≤ M + c j := by constructor <;> intro h <;> linarith
      exact this.mpr haM
  rw [heq]
  exact hS.image _

/-- The translated tree: shifted children with the shifted terminal arrays. -/
def shiftedTree (T : PacketTree m n b) (ν₀ : Retest.FlagExponent m) :
    PacketTree m n b where
  children := shiftedChildren T (exponentCoordinates m ν₀)
  children_left_finite := fun sign j α M => shiftedChildren_left_finite T _ sign j α M
  array := fun sign => Retest.CoefficientArray.shift (-ν₀) (T.array sign)
  absent_leaf := by
    intro sign ν j hmem
    rw [Retest.CoefficientArray.coeff_shift, sub_neg_eq_add]
    have hcoord : exponentCoordinates m (exponentOfCoordinates m ν + ν₀) =
        ν + exponentCoordinates m ν₀ := by
      rw [exponentCoordinates_add, exponentCoordinates_ofCoordinates]
    have heq : exponentOfCoordinates m ν + ν₀ =
        exponentOfCoordinates m (ν + exponentCoordinates m ν₀) := by
      conv_lhs => rw [← exponentOfCoordinates_coordinates m (exponentOfCoordinates m ν + ν₀)]
      rw [hcoord]
    rw [heq]
    apply T.absent_leaf _ _ j
    rw [takePrefix_add]
    intro hcon
    apply hmem
    refine ⟨ν j + exponentCoordinates m ν₀ j, hcon, by ring⟩

/-- Shift a packet label by the fixed prefix coordinates. -/
def shiftLabel (c : Space m) (ℓ : PacketLabel m) : PacketLabel m :=
  if h : ℓ.1.val < m then
    ⟨ℓ.1, ℓ.2 + PacketLabel.takePrefix c ⟨ℓ.1.val, h⟩⟩
  else
    ⟨ℓ.1, ℓ.2 + (have hm : ℓ.1.val = m :=
      have hle : ℓ.1.val ≤ m := Nat.lt_succ_iff.mp ℓ.1.isLt
      have hge : m ≤ ℓ.1.val := not_lt.mp h
      Nat.le_antisymm hle hge
    hm.symm ▸ c)⟩

/-- Shifting preserves the label level. -/
theorem shiftLabel_fst (c : Space m) (ℓ : PacketLabel m) :
    (shiftLabel c ℓ).1 = ℓ.1 := by
  unfold shiftLabel
  by_cases h : ℓ.1.val < m
  · simp only [dif_pos h]
  · simp only [dif_neg h]

/-- The shifted germ at `ν` is the original germ at `ν + c`. -/
theorem shifted_germ_eq (T : PacketTree m n b) (ν₀ : Retest.FlagExponent m)
    (sign : Bool) (ν : Space m) :
    ((shiftedTree T ν₀).array sign).coeff (exponentOfCoordinates m ν) =
      (T.array sign).coeff
        (exponentOfCoordinates m (ν + exponentCoordinates m ν₀)) := by
  have hcoord : exponentCoordinates m (exponentOfCoordinates m ν + ν₀) =
      ν + exponentCoordinates m ν₀ := by
    rw [exponentCoordinates_add, exponentCoordinates_ofCoordinates]
  have heq : exponentOfCoordinates m ν + ν₀ =
      exponentOfCoordinates m (ν + exponentCoordinates m ν₀) := by
    calc exponentOfCoordinates m ν + ν₀
        = exponentOfCoordinates m
            (exponentCoordinates m (exponentOfCoordinates m ν + ν₀)) :=
          (exponentOfCoordinates_coordinates m _).symm
      _ = exponentOfCoordinates m (ν + exponentCoordinates m ν₀) := by
          rw [hcoord]
  show (Retest.CoefficientArray.shift (-ν₀) (T.array sign)).coeff _ = _
  rw [Retest.CoefficientArray.coeff_shift, sub_neg_eq_add, heq]

/-- The root coordinate type is empty. -/
theorem subsingleton_space_root : Subsingleton (Space ((0 : Fin (m + 1)).val)) := by
  have hv : ((0 : Fin (m + 1))).val = 0 := by simp
  rw [hv]
  exact ⟨fun a b => funext fun i => False.elim (absurd i.isLt (Nat.not_lt_zero _))⟩

/-- Shifting the root label does nothing. -/
theorem shiftLabel_root (c : Space m) : shiftLabel c (PacketLabel.root m) = PacketLabel.root m := by
  have hsub := subsingleton_space_root (m := m)
  unfold shiftLabel PacketLabel.root
  by_cases h : (0 : Fin (m + 1)).val < m
  · simp only [dif_pos h]
    exact Sigma.ext rfl (heq_of_eq (hsub.elim _ _))
  · simp only [dif_neg h]
    exact Sigma.ext rfl (heq_of_eq (hsub.elim _ _))

/-- Shifting a leaf adds the fixed coordinates. -/
theorem shiftLabel_leaf (c ν : Space m) :
    shiftLabel c (PacketLabel.leaf m ν) = PacketLabel.leaf m (ν + c) := by
  have hlast : (Fin.last m).val = m := rfl
  have hneg : ¬ (Fin.last m).val < m := by rw [hlast]; exact lt_irrefl _
  unfold shiftLabel PacketLabel.leaf
  simp only [dif_neg hneg]

/-- A shifted prefix agrees with the original at successor coordinates. -/
theorem snoc_add_takePrefix (c : Space m) (j : Fin m) (α : Space j.val) (a : ℝ)
    (h : j.val + 1 < m) :
    Fin.snoc α a + PacketLabel.takePrefix c ⟨j.val + 1, h⟩ =
      Fin.snoc (α + PacketLabel.takePrefix c j) (a + c j) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Pi.add_apply, Fin.snoc_last]
    congr 1
  · intro i'
    simp only [Pi.add_apply, Fin.snoc_castSucc]
    rfl

/-- Shifting a non-top child shifts its prefix and its new coordinate. -/
theorem shiftLabel_child (c : Space m) (j : Fin m) (α : Space j.val) (a : ℝ)
    (h : j.val + 1 < m) :
    shiftLabel c (PacketLabel.child j α a) =
      PacketLabel.child j (α + PacketLabel.takePrefix c j) (a + c j) := by
  have hcond : (PacketLabel.child j α a).1.val < m := h
  unfold shiftLabel
  simp only [dif_pos hcond]
  unfold PacketLabel.child
  simp only [snoc_add_takePrefix c j α a h]

/-- A cast Goldilocks-indexed function applies by reindexing. -/
theorem cast_space_apply {m n1 : ℕ} (c : Space m) (hm : n1 = m) (i : Fin n1) :
    (hm.symm ▸ c) i = c ⟨i.val, hm ▸ i.isLt⟩ := by
  cases hm
  rfl

/-- Forward-direction cast application. -/
theorem cast_space_forall {m n1 : ℕ} (c : Space m) (h : n1 = m) (i : Fin n1) :
    (h ▸ c) i = c ⟨i.val, h ▸ i.isLt⟩ := by
  cases h
  rfl

/-- Shifting a top child shifts its prefix and its new coordinate. -/
theorem shiftLabel_child_top (c : Space m) (j : Fin m) (α : Space j.val) (a : ℝ)
    (htop : j.val + 1 = m) :
    shiftLabel c (PacketLabel.child j α a) =
      PacketLabel.child j (α + PacketLabel.takePrefix c j) (a + c j) := by
  have hcond : ¬ (PacketLabel.child j α a).1.val < m := by
    have hval : (PacketLabel.child j α a).1.val = j.val + 1 := rfl
    rw [hval, htop]
    exact lt_irrefl _
  unfold shiftLabel
  simp only [dif_neg hcond]
  unfold PacketLabel.child
  refine Sigma.ext rfl ?_
  apply heq_of_eq
  show Fin.snoc α a + (htop ▸ c) =
    Fin.snoc (α + PacketLabel.takePrefix c j) (a + c j)
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [Pi.add_apply, Fin.snoc_last, Fin.val_last]
    congr 1
    exact cast_space_forall c htop _
  · intro i'
    simp only [Pi.add_apply, Fin.snoc_castSucc]
    congr 1
    exact cast_space_forall c htop _

/-- The shifted ordinary coefficient reuses the original at `ν + c`. -/
def shiftedCoefficient (C : PacketCore Tag F n b) (ν₀ : Retest.FlagExponent m)
    (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b
      (((shiftedTree C.tree ν₀).array sign).coeff (exponentOfCoordinates m ν)) where
  domain := (C.coefficient sign (ν + exponentCoordinates m ν₀)).domain
  domain_open := (C.coefficient sign _).domain_open
  contains_germ := (C.coefficient sign _).contains_germ
  value := (C.coefficient sign _).value
  analytic := (C.coefficient sign _).analytic
  coefficient_germ := by
    have hgerm := (C.coefficient sign (ν + exponentCoordinates m ν₀)).coefficient_germ
    rw [shifted_germ_eq]
    exact hgerm

/-- The relabeled packet atlas: same functions at shifted labels. -/
def shiftedAtlas (C : PacketCore Tag F n b) (ν₀ : Retest.FlagExponent m) :
    PacketAtlas Tag F n b where
  tree := shiftedTree C.tree ν₀
  raw := fun sign α => C.raw sign (shiftLabel (exponentCoordinates m ν₀) α)
  raw_independent := by
    intro sign α
    have h := C.raw_independent sign (shiftLabel (exponentCoordinates m ν₀) α)
    rw [shiftLabel_fst] at h
    exact h
  central := C.central
  central_holomorphic := C.central_holomorphic
  root_coverage := by
    intro sign
    have hfun : C.raw sign (shiftLabel (exponentCoordinates m ν₀) (PacketLabel.root m)) =
        C.raw sign (PacketLabel.root m) := by
      rw [shiftLabel_root]
    rw [hfun]
    intro r x hx
    exact C.root_coverage sign r x hx
  root_identity := by
    intro sign
    have hfun : C.raw sign (shiftLabel (exponentCoordinates m ν₀) (PacketLabel.root m)) =
        C.raw sign (PacketLabel.root m) := by
      rw [shiftLabel_root]
    rw [hfun]
    intro lift x r s
    exact C.root_identity sign lift x r s
  coefficient := shiftedCoefficient C ν₀
  terminal_identity := by
    intro sign ν
    have hfun : C.raw sign (shiftLabel (exponentCoordinates m ν₀) (PacketLabel.leaf m ν)) =
        C.raw sign (PacketLabel.leaf m (ν + exponentCoordinates m ν₀)) := by
      rw [shiftLabel_leaf]
    rw [hfun]
    intro r x hx hdom
    have hdom0 : (fun j => x (Fin.castAdd k j)) ∈
        (C.coefficient sign (ν + exponentCoordinates m ν₀)).domain := hdom
    have hterm := C.terminal_identity sign (ν + exponentCoordinates m ν₀) r x hx hdom0
    exact hterm
  absent_raw := by
    intro sign j α a hmem
    have hshift : shiftLabel (exponentCoordinates m ν₀) (PacketLabel.child j α a) =
        PacketLabel.child j (α + PacketLabel.takePrefix (exponentCoordinates m ν₀) j)
          (a + exponentCoordinates m ν₀ j) := by
      by_cases h : j.val + 1 < m
      · exact shiftLabel_child _ j α a h
      · have htop : j.val + 1 = m := by
          have hle : j.val + 1 ≤ m := Nat.succ_le_of_lt j.isLt
          have hge : m ≤ j.val + 1 := not_lt.mp h
          exact Nat.le_antisymm hle hge
        exact shiftLabel_child_top _ j α a htop
    have hfun : C.raw sign (shiftLabel (exponentCoordinates m ν₀) (PacketLabel.child j α a)) =
        C.raw sign (PacketLabel.child j
          (α + PacketLabel.takePrefix (exponentCoordinates m ν₀) j)
          (a + exponentCoordinates m ν₀ j)) := by
      rw [hshift]
    rw [hfun]
    intro r x hx
    have hmem0 : a + exponentCoordinates m ν₀ j ∉
        C.tree.children sign j (α + PacketLabel.takePrefix (exponentCoordinates m ν₀) j) := by
      intro hcon
      apply hmem
      exact ⟨a + exponentCoordinates m ν₀ j, hcon, by ring⟩
    have hzero := C.absent_raw sign j
      (α + PacketLabel.takePrefix (exponentCoordinates m ν₀) j)
      (a + exponentCoordinates m ν₀ j) hmem0 r x hx
    exact hzero

#print axioms shiftLabel_fst
#print axioms shifted_germ_eq
#print axioms shiftedCoefficient
#print axioms shiftedAtlas
#print axioms monomial_ne_zero
#print axioms scale_eq_realScaleFunction
#print axioms SamePacketFlag.refl'
#print axioms scaleComponent_analyticOnNhd
#print axioms monomial_analyticOnNhd
#print axioms quotient_analyticOnNhd
/-- The transplant core: shifted formal data with the original actual functions.
Any `RealPacketField` on this core has the original value; the quotient needs
new central data on top of this formal transplant. -/
def shiftedCore (C : PacketCore Tag F n b) (ν₀ : Retest.FlagExponent m) :
    PacketCore Tag F n b where
  toPacketAtlas := shiftedAtlas C ν₀
  PrimitiveLift := C.PrimitiveLift
  primitiveLift := C.primitiveLift
  backgroundAtlas := C.backgroundAtlas
  background_positive := C.background_positive
  background_nonnegative_children := C.background_nonnegative_children
  background := C.background
  background_raw_identity := C.background_raw_identity
  background_independent := C.background_independent
  logarithm := C.logarithm
  flag_identity := C.flag_identity
  firstBand := C.firstBand
  firstBand_zero := C.firstBand_zero
  realDomain := C.realDomain
  realDomain_open := C.realDomain_open
  ordinaryDomain := C.ordinaryDomain
  ordinaryDomain_open := C.ordinaryDomain_open
  ordinary_contains := C.ordinary_contains
  freeDomain := C.freeDomain
  freeDomain_open := C.freeDomain_open
  real_domain_product := C.real_domain_product
  realLift := C.realLift
  realLift_locally_fixed := C.realLift_locally_fixed
  realCentral := C.realCentral
  realRawRoot := by
    intro sign
    have hfun : C.raw sign (shiftLabel (exponentCoordinates m ν₀) (PacketLabel.root m)) =
        C.raw sign (PacketLabel.root m) := by
      rw [shiftLabel_root]
    show ∀ x ∈ C.realDomain,
      Nonempty (RepresentativeAt
        (C.raw sign (shiftLabel (exponentCoordinates m ν₀) (PacketLabel.root m)))
        (C.realLift x) fun j => (x j : ℂ))
    rw [hfun]
    intro x hx
    exact C.realRawRoot sign x hx
  realFunction := C.realFunction
  realFunction_analytic := C.realFunction_analytic
  realFunction_identity := C.realFunction_identity
  realLogarithm := C.realLogarithm
  realBackground := C.realBackground
  realScaleFunction := C.realScaleFunction
  realScale_analytic := C.realScale_analytic
  realScale_identity := C.realScale_identity
  realBackgroundFunction := C.realBackgroundFunction
  realBackground_analytic := C.realBackground_analytic
  realBackground_identity := C.realBackground_identity
  real_logarithm_values := C.real_logarithm_values
  real_background_values := C.real_background_values
  real_background_bounded := C.real_background_bounded
  Cutoff := C.Cutoff
  cutoff := C.cutoff
  cutoff_real := C.cutoff_real

#print axioms shiftLabel_fst
#print axioms shifted_germ_eq
#print axioms shiftedCoefficient
#print axioms shiftedAtlas
#print axioms shiftedCore
#print axioms first_exponent_exists
#print axioms first_exponent_nonnegative
#print axioms shifted_coeff
#print axioms shifted_positive
#print axioms exponentCoordinates_add
#print axioms takePrefix_add
#print axioms shiftedChildren_left_finite
#print axioms shiftedTree
#print axioms subsingleton_space_root
#print axioms shiftLabel_root
#print axioms shiftLabel_leaf
#print axioms snoc_add_takePrefix
#print axioms shiftLabel_child
#print axioms cast_space_apply
#print axioms cast_space_forall
#print axioms shiftLabel_child_top

/-- The ordinary-limit germ of a shifted quotient field is the first
nonzero lateral coefficient of the original field. -/
theorem quotient_germ_eq_first (P : RealPacketField Tag F n b)
    (ν : Retest.FlagExponent m) (Q : RealPacketField Tag F n b)
    (hshift : ∀ sign μ, (Q.core.tree.array sign).coeff μ =
      (P.core.tree.array sign).coeff (μ + ν))
    (lim : OrdinaryPacketLimit Q) (sign : Bool) :
    (P.core.tree.array sign).coeff ν =
      realCoefficientGerm lim.value lim.analytic_at := by
  have h0 := hshift sign 0
  rw [zero_add] at h0
  rw [← h0]
  exact lim.zero_coefficient sign

/-- Hence that germ is nonzero as soon as the first coefficient is. -/
theorem quotient_germ_nonzero (P : RealPacketField Tag F n b)
    (ν : Retest.FlagExponent m) (Q : RealPacketField Tag F n b)
    (hshift : ∀ sign μ, (Q.core.tree.array sign).coeff μ =
      (P.core.tree.array sign).coeff (μ + ν))
    (lim : OrdinaryPacketLimit Q) {sign : Bool}
    (hex : (P.core.tree.array sign).coeff ν ≠ 0) :
    realCoefficientGerm lim.value lim.analytic_at ≠ 0 := by
  rw [← quotient_germ_eq_first P ν Q hshift lim sign]
  exact hex

/-- Assembly of a leading normalization from explicit quotient data: first
exponent, a positive quotient field on the same flags with the factored
value and shifted formal arrays, and an ordinary limit with nonzero germ.
The exact shift makes the retained formal unit trivial (`unit = 1`); the
leading germ identifies the first coefficient. The remaining work is
constructing that quotient field, its packet data and path supply, and the
limit. -/
theorem leading_normalization_of_quotient (P : RealPacketField Tag F n b)
    (hpositive : P.Positive) (ν : Retest.FlagExponent m)
    (hex : ∃ sign, (P.core.tree.array sign).coeff ν ≠ 0)
    (hfirst : ∀ sign μ, μ < ν → (P.core.tree.array sign).coeff μ = 0)
    (Q : RealPacketField Tag F n b)
    (hQpos : Q.Positive)
    (hflag : SamePacketFlag P Q)
    (hfact : ∀ x ∈ Q.core.realDomain,
      P.value x = P.monomial ν x * Q.value x)
    (hshift : ∀ sign μ, (Q.core.tree.array sign).coeff μ =
      (P.core.tree.array sign).coeff (μ + ν))
    (lim : OrdinaryPacketLimit Q)
    (hgerm : realCoefficientGerm lim.value lim.analytic_at ≠ 0) :
    Nonempty (LeadingNormalization P) :=
  Nonempty.intro
    { exponent := ν,
      nonnegative := first_exponent_nonnegative P hpositive ν hex,
      first := hfirst,
      normalized := Q,
      positive := hQpos,
      flag := hflag,
      factorization := hfact,
      unit := fun _ => 1,
      unit_positive := by intro sign μ hμ; simp [HahnSeries.coeff_one, ne_of_lt hμ],
      unit_constant := by intro sign; simp,
      formal := by
        intro sign
        apply HahnSeries.ext
        funext μ
        simpa only [mul_one, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
          Retest.CoefficientArray.toHahnSeries]
          using hshift sign μ,
      ordinaryLimit := lim,
      nonzero_germ := hgerm,
      coefficient_germ := fun sign =>
        quotient_germ_eq_first P ν Q hshift lim sign }

#print axioms quotient_germ_eq_first
#print axioms quotient_germ_nonzero
#print axioms leading_normalization_of_quotient
#print axioms monomial_add

end Hilbert16.EliminationNormalization
