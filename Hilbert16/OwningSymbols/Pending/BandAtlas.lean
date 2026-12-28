import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Grafted band atlases

Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Classical

open Hilbert16.Blueprint

open Set Hilbert16.Retest

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem exponentCoordinates_zero (m : ℕ) (ν : FlagExponent (m + 1)) :
    exponentCoordinates (m + 1) ν 0 = (ofLex ν).1 := rfl

private theorem exponentCoordinates_succ (m : ℕ) (ν : FlagExponent (m + 1)) (j : Fin m) :
    exponentCoordinates (m + 1) ν j.succ = exponentCoordinates m (ofLex ν).2 j := rfl

private theorem exponentCoordinates_toLex_zero (m : ℕ) (c : ℝ) (y : FlagExponent m) :
    exponentCoordinates (m + 1) (toLex (c, y)) 0 = c := rfl

private theorem exponentCoordinates_toLex_succ (m : ℕ) (c : ℝ) (y : FlagExponent m) (j : Fin m) :
    exponentCoordinates (m + 1) (toLex (c, y)) j.succ = exponentCoordinates m y j := rfl

private theorem tailSupport_iUnion {n : ℕ} (T : ℝ → Set (FlagExponent (n + 1))) (c : ℝ) :
    tailSupport (⋃ a, T a) c = ⋃ a, tailSupport (T a) c := by
  ext y
  constructor
  · intro (hy : toLex (c, y) ∈ ⋃ a, T a)
    rcases mem_iUnion.mp hy with ⟨a, ha⟩
    exact mem_iUnion.mpr ⟨a, ha⟩
  · intro (hy : y ∈ ⋃ a, tailSupport (T a) c)
    rcases mem_iUnion.mp hy with ⟨a, ha⟩
    exact mem_iUnion.mpr ⟨a, ha⟩

private theorem tailSupport_empty {n : ℕ} (c : ℝ) :
    tailSupport (∅ : Set (FlagExponent (n + 1))) c = ∅ := by
  ext y
  constructor
  · intro (hy : toLex (c, y) ∈ (∅ : Set (FlagExponent (n + 1))))
    cases hy
  · intro hy
    cases hy

private theorem prefixLeftFinite_family :
    ∀ (m : ℕ) (i : Fin m) (π : Space i.val)
      (children : Set ℝ) (h_child : ∀ M, (children ∩ Set.Iic M).Finite)
      (T : ℝ → Set (FlagExponent m))
      (hT_finite : ∀ a ∈ children, PrefixLeftFinite (T a))
      (hT_empty : ∀ a ∉ children, T a = ∅)
      (hT_prefix : ∀ a, ∀ ν ∈ T a, ∀ (j : Fin m) (hj : j.val < i.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
      (hT_coord : ∀ a, ∀ ν ∈ T a, exponentCoordinates m ν i = a),
      PrefixLeftFinite (⋃ a, T a)
  | 0, i, _, _, _, _, _, _, _, _ => Fin.elim0 i
  | m + 1, i, π, children, h_child, T, hT_finite, hT_empty, hT_prefix, hT_coord => by
    cases i using Fin.cases with
    | zero =>
      constructor
      · intro M
        refine (h_child M).subset ?_
        rintro x ⟨⟨ν, hν, rfl⟩, hxM⟩
        obtain ⟨a, ha⟩ := mem_iUnion.mp hν
        have hcoord := hT_coord a ν ha
        rw [exponentCoordinates_zero] at hcoord
        have ha_mem : a ∈ children := by
          by_contra hna
          have hempty := hT_empty a hna
          rw [hempty] at ha
          cases ha
        rw [show (fun x => (ofLex x).1) ν = (ofLex ν).1 from rfl] at hxM ⊢
        rw [hcoord] at hxM ⊢
        exact ⟨ha_mem, hxM⟩
      · intro c
        have hsub : tailSupport (⋃ a, T a) c ⊆ tailSupport (T c) c := by
          rintro y hy
          obtain ⟨a, ha⟩ := mem_iUnion.mp hy
          have hcoord := hT_coord a (toLex (c, y)) ha
          rw [exponentCoordinates_toLex_zero] at hcoord
          exact hcoord ▸ ha
        by_cases hc : c ∈ children
        · exact PrefixLeftFinite.mono ((hT_finite c hc).2 c) hsub
        · have hempty : T c = ∅ := hT_empty c hc
          rw [hempty, tailSupport_empty] at hsub
          have : tailSupport (⋃ a, T a) c = ∅ := subset_empty_iff.mp hsub
          rw [this]
          exact PrefixLeftFinite.of_finite finite_empty
    | succ i' =>
      let π0 : Fin (i'.val + 1) := ⟨0, Nat.succ_pos i'.val⟩
      constructor
      · intro M
        refine (finite_singleton (π π0)).subset ?_
        rintro x ⟨⟨ν, hν, rfl⟩, _⟩
        obtain ⟨a, ha⟩ := mem_iUnion.mp hν
        have hpre := hT_prefix a ν ha 0 (Nat.succ_pos i'.val)
        rw [exponentCoordinates_zero] at hpre
        exact hpre.symm ▸ mem_singleton _
      · intro c
        by_cases hc : c = π π0
        · subst hc
          rw [tailSupport_iUnion]
          refine prefixLeftFinite_family m i' (Fin.tail π) children h_child
            (fun a => tailSupport (T a) (π π0)) ?_ ?_ ?_ ?_
          · intro a ha
            exact (hT_finite a ha).2 (π π0)
          · intro a ha
            rw [hT_empty a ha, tailSupport_empty]
          · intro a y hy j' hj'
            have hpre := hT_prefix a (toLex (π π0, y)) hy j'.succ (by simpa using hj')
            rw [exponentCoordinates_toLex_succ] at hpre
            exact hpre
          · intro a y hy
            have hcoord := hT_coord a (toLex (π π0, y)) hy
            rw [exponentCoordinates_toLex_succ] at hcoord
            exact hcoord
        · have : tailSupport (⋃ a, T a) c = ∅ := by
            ext y
            simp only [tailSupport, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hy
            obtain ⟨a, ha⟩ := mem_iUnion.mp hy
            have hpre := hT_prefix a (toLex (c, y)) ha 0 (Nat.succ_pos i'.val)
            rw [exponentCoordinates_toLex_zero] at hpre
            exact hc hpre
          rw [this]
          exact PrefixLeftFinite.of_finite finite_empty



private def zeroLiftedFunction (Tag : Type) (N : ℕ) : LiftedFunction Tag N where
  Representative := Tag
  tag := id
  domain := fun _ => univ
  domain_open := fun _ => isOpen_univ
  value := fun _ _ => 0
  smooth := fun _ => contDiffOn_const
  overlap := fun _ _ _ _ _ => rfl

private theorem zeroLiftedFunction_independentBefore (Tag : Type) {n k : ℕ}
    (node : Fin k → ℕ) (depth : ℕ) :
    (zeroLiftedFunction Tag (n + k)).IndependentBefore node depth :=
  fun _ _ _ _ _ _ _ => rfl

private def zeroOrdinaryCoefficient (n : ℕ) (b : Space n) :
    OrdinaryCoefficient n b (0 : ComplexOrdinaryGerm b) where
  domain := univ
  domain_open := isOpen_univ
  contains_germ := mem_univ _
  value := fun _ => 0
  analytic := analyticOnNhd_const
  coefficient_germ := rfl

private theorem inChild_val_lt {i : Fin m} {π : Space i.val} {a : ℝ} {α : PacketLabel m}
    (h : InChild i π a α) : i.val < α.1.val :=
  h.choose

private theorem inChild_unique {i : Fin m} {π : Space i.val} {a a' : ℝ} {α : PacketLabel m}
    (h1 : InChild i π a α) (h2 : InChild i π a' α) : a = a' := by
  rcases h1 with ⟨h1_lt, _, rfl⟩
  rcases h2 with ⟨h2_lt, _, h2_eq⟩
  exact h2_eq

private theorem not_inChild_root {i : Fin m} {π : Space i.val} {a : ℝ} :
    ¬ InChild i π a ⟨i.castSucc, π⟩ := by
  intro h
  have := inChild_val_lt h
  exact lt_irrefl _ this

private theorem not_inChild_child_of_lt {i : Fin m} (π : Space i.val) (a : ℝ)
    {j : Fin m} (hj : j.val < i.val) (β : Space j.val) (c : ℝ) :
    ¬ InChild i π a (PacketLabel.child j β c) := by
  intro h
  have hlt := inChild_val_lt h
  change i.val < j.val + 1 at hlt
  omega

private theorem inChild_child_self {i : Fin m} (_hi : i.val + 1 < m) (π : Space i.val) (a : ℝ) :
    InChild i π a (PacketLabel.child i π a) := by
  refine ⟨Nat.lt_succ_self i.val, ?_, ?_⟩
  · intro l
    have heq : (⟨l.val, by omega⟩ : Fin (i.val + 1)) = Fin.castSucc l := by ext; rfl
    dsimp [PacketLabel.child]
    rw [heq, Fin.snoc_castSucc]
  · have heq : (⟨i.val, by omega⟩ : Fin (i.val + 1)) = Fin.last i.val := by ext; rfl
    dsimp [PacketLabel.child]
    rw [heq, Fin.snoc_last]

private theorem inChild_child_of_gt {i : Fin m} (π : Space i.val) (a : ℝ)
    {j : Fin m} (hj : i.val < j.val) (β : Space j.val) (c : ℝ) :
    InChild i π a (PacketLabel.child j β c) ↔ InChild i π a ⟨j.castSucc, β⟩ := by
  constructor
  · rintro ⟨hlt, hpre, hcoord⟩
    refine ⟨hj, ?_, ?_⟩
    · intro l
      have hl := hpre l
      have heq : (⟨l.val, by omega⟩ : Fin (j.val + 1)) = Fin.castSucc ⟨l.val, by omega⟩ := by ext; rfl
      dsimp [PacketLabel.child] at hl
      rw [heq, Fin.snoc_castSucc] at hl
      exact hl
    · have heq : (⟨i.val, by omega⟩ : Fin (j.val + 1)) = Fin.castSucc ⟨i.val, hj⟩ := by ext; rfl
      dsimp [PacketLabel.child] at hcoord
      rw [heq, Fin.snoc_castSucc] at hcoord
      exact hcoord
  · rintro ⟨hlt, hpre, hcoord⟩
    refine ⟨by dsimp [PacketLabel.child]; omega, ?_, ?_⟩
    · intro l
      have heq : (⟨l.val, by omega⟩ : Fin (j.val + 1)) = Fin.castSucc ⟨l.val, by omega⟩ := by ext; rfl
      dsimp [PacketLabel.child]
      rw [heq, Fin.snoc_castSucc]
      exact hpre l
    · have heq : (⟨i.val, by omega⟩ : Fin (j.val + 1)) = Fin.castSucc ⟨i.val, hj⟩ := by ext; rfl
      dsimp [PacketLabel.child]
      rw [heq, Fin.snoc_castSucc]
      exact hcoord

private theorem inChild_leaf_iff {i : Fin m} (hi : i.val < m) (π : Space i.val) (ν : Space m) :
    (∃ a, InChild i π a (PacketLabel.leaf m ν)) ↔
      (∀ (j : Fin m) (hj : j.val < i.val), ν j = π ⟨j.val, hj⟩) := by
  constructor
  · rintro ⟨a, ⟨hlt, hpre, hcoord⟩⟩
    intro j hj
    exact hpre ⟨j.val, hj⟩
  · intro hpre
    refine ⟨ν ⟨i.val, hi⟩, hi, ?_, rfl⟩
    intro l
    exact hpre ⟨l.val, lt_trans l.isLt hi⟩ l.isLt

private theorem inChild_leaf_coord {i : Fin m} (_hi : i.val < m) (π : Space i.val) (ν : Space m)
    (a : ℝ) (h : InChild i π a (PacketLabel.leaf m ν)) : a = ν i := by
  rcases h with ⟨hlt, _, rfl⟩
  rfl

private theorem not_leaf_eq_root {i : Fin m} (hi : i.val < m) (π : Space i.val) (ν : Space m) :
    PacketLabel.leaf m ν ≠ ⟨i.castSucc, π⟩ := by
  intro h
  have h1 : (PacketLabel.leaf m ν).1 = i.castSucc := congrArg Sigma.fst h
  have hval : (PacketLabel.leaf m ν).1.val = i.castSucc.val := congrArg Fin.val h1
  change m = i.val at hval
  omega

private def graftedChildren {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (j : Fin m) (β : Space j.val) : Set ℝ :=
  if hj : j.val < i.val then
    if β = fun l => π ⟨l.val, lt_trans l.isLt hj⟩ then
      {π ⟨j.val, hj⟩}
    else
      ∅
  else if hroot : ⟨j.castSucc, β⟩ = (⟨i.castSucc, π⟩ : PacketLabel m) then
    BD.children sign
  else if hchild : ∃ a, InChild i π a ⟨j.castSucc, β⟩ then
    (BD.tail hchild.choose).atlas.tree.children sign j β
  else
    ∅

private theorem graftedChildren_left_finite {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (j : Fin m) (β : Space j.val) (M : ℝ) :
    (graftedChildren BD sign j β ∩ Set.Iic M).Finite := by
  dsimp [graftedChildren]
  split_ifs with _ _ _ hchild
  · exact (finite_singleton _).subset (Set.inter_subset_left)
  · exact finite_empty.subset (Set.inter_subset_left)
  · exact BD.children_left_finite sign M
  · exact (BD.tail hchild.choose).atlas.tree.children_left_finite sign j β M
  · exact finite_empty.subset (Set.inter_subset_left)

private def graftedRaw {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (α : PacketLabel m) :
    LiftedFunction Tag (n + k) :=
  if hroot : α = ⟨i.castSucc, π⟩ then
    root sign
  else if hchild : ∃ a, InChild i π a α then
    (BD.tail hchild.choose).atlas.raw sign α
  else
    zeroLiftedFunction Tag (n + k)

private theorem graftedRaw_independent {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (α : PacketLabel m) :
    (graftedRaw BD sign α).IndependentBefore (fun l => (F.freeNode l).val) α.1.val := by
  dsimp [graftedRaw]
  split_ifs with hroot hchild
  · subst hroot
    exact BD.root_independent sign
  · exact (BD.tail hchild.choose).atlas.raw_independent sign α
  · exact zeroLiftedFunction_independentBefore Tag (fun l => (F.freeNode l).val) α.1.val

private theorem root_label_eq_root_of_zero {i : Fin m} (hi0 : i.val = 0) (π : Space i.val) :
    (⟨i.castSucc, π⟩ : PacketLabel m) = PacketLabel.root m := by
  obtain ⟨val, hlt⟩ := i
  dsimp at hi0
  subst hi0
  have : π = Fin.elim0 := Subsingleton.elim _ _
  rw [this]
  rfl

private theorem root_label_ne_root_of_pos {i : Fin m} (hi0 : i.val ≠ 0) (π : Space i.val) :
    PacketLabel.root m ≠ (⟨i.castSucc, π⟩ : PacketLabel m) := by
  intro h
  have h1 : (PacketLabel.root m).1 = i.castSucc := congrArg Sigma.fst h
  have hval : (PacketLabel.root m).1.val = i.castSucc.val := congrArg Fin.val h1
  change 0 = i.val at hval
  exact hi0 hval.symm

private theorem not_inChild_root_label {i : Fin m} (π : Space i.val) (a : ℝ) :
    ¬ InChild i π a (PacketLabel.root m) := by
  intro h
  have := inChild_val_lt h
  change i.val < 0 at this
  exact Nat.not_lt_zero _ this

private def graftedCentral {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) : LiftedFunction Tag (n + k) :=
  if h : i.val = 0 then
    (BD.first h).choose
  else
    zeroLiftedFunction Tag (n + k)

private lemma central_holomorphic_aux (c c' : LiftedFunction Tag (n + k)) (h : c = c')
    (han : ∀ (r : c'.Representative), AnalyticOnNhd ℂ (c'.value r) (c'.domain r))
    (r : c.Representative) : AnalyticOnNhd ℂ (c.value r) (c.domain r) := by
  subst h
  exact han r

private lemma central_holomorphic_zero_aux (c : LiftedFunction Tag (n + k))
    (h : c = zeroLiftedFunction Tag (n + k))
    (r : c.Representative) : AnalyticOnNhd ℂ (c.value r) (c.domain r) := by
  subst h
  exact analyticOnNhd_const

private theorem graftedCentral_holomorphic {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (r : (graftedCentral BD).Representative) :
    AnalyticOnNhd ℂ ((graftedCentral BD).value r) ((graftedCentral BD).domain r) := by
  by_cases h : i.val = 0
  · have hc : graftedCentral BD = (BD.first h).choose := by
      dsimp [graftedCentral]
      rw [dif_pos h]
    exact central_holomorphic_aux (graftedCentral BD) (BD.first h).choose hc
      (BD.first h).choose_spec.1 r
  · have hc : graftedCentral BD = zeroLiftedFunction Tag (n + k) := by
      dsimp [graftedCentral]
      rw [dif_neg h]
    exact central_holomorphic_zero_aux (graftedCentral BD) hc r

private lemma root_coverage_aux (g1 g2 central : LiftedFunction Tag (n + k)) (h : g1 = g2)
    (hcov : ∀ (r : g2.Representative) (x : ComplexSpace (n + k)), x ∈ g2.domain r →
      Nonempty (RepresentativeAt central (g2.tag r) x))
    (r : g1.Representative) (x : ComplexSpace (n + k)) (hx : x ∈ g1.domain r) :
    Nonempty (RepresentativeAt central (g1.tag r) x) := by
  subst h
  exact hcov r x hx

private lemma root_coverage_zero_aux (g c : LiftedFunction Tag (n + k))
    (hg : g = zeroLiftedFunction Tag (n + k)) (hc : c = zeroLiftedFunction Tag (n + k))
    (r : g.Representative) (x : ComplexSpace (n + k)) (_hx : x ∈ g.domain r) :
    Nonempty (RepresentativeAt c (g.tag r) x) := by
  subst hg hc
  exact ⟨⟨r, mem_univ x, rfl⟩⟩

private lemma root_identity_aux (g1 g2 c1 c2 : LiftedFunction Tag (n + k)) (hg : g1 = g2) (hc : c1 = c2)
    (hid : ∀ (lift : Tag) (x : ComplexSpace (n + k))
      (r : RepresentativeAt g2 lift x) (s : RepresentativeAt c2 lift x), r.value = s.value)
    (lift : Tag) (x : ComplexSpace (n + k))
    (r : RepresentativeAt g1 lift x) (s : RepresentativeAt c1 lift x) :
    r.value = s.value := by
  subst hg hc
  exact hid lift x r s

private lemma root_identity_zero_aux (g c : LiftedFunction Tag (n + k))
    (hg : g = zeroLiftedFunction Tag (n + k)) (hc : c = zeroLiftedFunction Tag (n + k))
    (lift : Tag) (x : ComplexSpace (n + k))
    (r : RepresentativeAt g lift x) (s : RepresentativeAt c lift x) :
    r.value = s.value := by
  subst hg hc
  rfl

private theorem graftedRoot_coverage {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool)
    (r : (graftedRaw BD sign (PacketLabel.root m)).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ (graftedRaw BD sign (PacketLabel.root m)).domain r) :
    Nonempty (RepresentativeAt (graftedCentral BD)
      ((graftedRaw BD sign (PacketLabel.root m)).tag r) x) := by
  by_cases hi0 : i.val = 0
  · have hroot_eq : (⟨i.castSucc, π⟩ : PacketLabel m) = PacketLabel.root m :=
      root_label_eq_root_of_zero hi0 π
    have hraw : graftedRaw BD sign (PacketLabel.root m) = root sign := by
      dsimp [graftedRaw]
      rw [if_pos hroot_eq.symm]
    have hcentral : graftedCentral BD = (BD.first hi0).choose := by
      dsimp [graftedCentral]
      rw [dif_pos hi0]
    rw [hcentral]
    exact root_coverage_aux (graftedRaw BD sign (PacketLabel.root m)) (root sign)
      (BD.first hi0).choose hraw (fun r x hx => (BD.first hi0).choose_spec.2.1 sign r x hx) r x hx
  · have hroot_ne : PacketLabel.root m ≠ (⟨i.castSucc, π⟩ : PacketLabel m) :=
      root_label_ne_root_of_pos hi0 π
    have hnot_child : ¬ ∃ a, InChild i π a (PacketLabel.root m) := by
      rintro ⟨a, ha⟩
      exact not_inChild_root_label π a ha
    have hraw : graftedRaw BD sign (PacketLabel.root m) = zeroLiftedFunction Tag (n + k) := by
      dsimp [graftedRaw]
      rw [if_neg hroot_ne, dif_neg hnot_child]
    have hcentral : graftedCentral BD = zeroLiftedFunction Tag (n + k) := by
      dsimp [graftedCentral]
      rw [dif_neg hi0]
    exact root_coverage_zero_aux (graftedRaw BD sign (PacketLabel.root m)) (graftedCentral BD)
      hraw hcentral r x hx

private theorem graftedRoot_identity {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (lift : Tag) (x : ComplexSpace (n + k))
    (r : RepresentativeAt (graftedRaw BD sign (PacketLabel.root m)) lift x)
    (s : RepresentativeAt (graftedCentral BD) lift x) :
    r.value = s.value := by
  by_cases hi0 : i.val = 0
  · have hroot_eq : (⟨i.castSucc, π⟩ : PacketLabel m) = PacketLabel.root m :=
      root_label_eq_root_of_zero hi0 π
    have hraw : graftedRaw BD sign (PacketLabel.root m) = root sign := by
      dsimp [graftedRaw]
      rw [if_pos hroot_eq.symm]
    have hcentral : graftedCentral BD = (BD.first hi0).choose := by
      dsimp [graftedCentral]
      rw [dif_pos hi0]
    exact root_identity_aux (graftedRaw BD sign (PacketLabel.root m)) (root sign)
      (graftedCentral BD) (BD.first hi0).choose hraw hcentral
      (fun lift x r s => (BD.first hi0).choose_spec.2.2 sign lift x r s) lift x r s
  · have hroot_ne : PacketLabel.root m ≠ (⟨i.castSucc, π⟩ : PacketLabel m) :=
      root_label_ne_root_of_pos hi0 π
    have hnot_child : ¬ ∃ a, InChild i π a (PacketLabel.root m) := by
      rintro ⟨a, ha⟩
      exact not_inChild_root_label π a ha
    have hraw : graftedRaw BD sign (PacketLabel.root m) = zeroLiftedFunction Tag (n + k) := by
      dsimp [graftedRaw]
      rw [if_neg hroot_ne, dif_neg hnot_child]
    have hcentral : graftedCentral BD = zeroLiftedFunction Tag (n + k) := by
      dsimp [graftedCentral]
      rw [dif_neg hi0]
    exact root_identity_zero_aux (graftedRaw BD sign (PacketLabel.root m)) (graftedCentral BD)
      hraw hcentral lift x r s

private def graftedArrayCoeff {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (ν : FlagExponent m) : ComplexOrdinaryGerm b :=
  if ∀ (j : Fin m) (hj : j.val < i.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩ then
    ((BD.tail (exponentCoordinates m ν i)).atlas.tree.array sign).coeff ν
  else 0

private theorem snoc_eq_castSucc {k : ℕ} (π : Space k) (a : ℝ) (j : Fin k) (h : j.val < k + 1) :
    (Fin.snoc π a : Space (k + 1)) ⟨j.val, h⟩ = π j := by
  have heq : (⟨j.val, h⟩ : Fin (k + 1)) = Fin.castSucc j := by ext; rfl
  rw [heq, Fin.snoc_castSucc]

private theorem snoc_eq_last {k : ℕ} (π : Space k) (a : ℝ) (h : k < k + 1) :
    (Fin.snoc π a : Space (k + 1)) ⟨k, h⟩ = a := by
  have heq : (⟨k, h⟩ : Fin (k + 1)) = Fin.last k := by ext; rfl
  rw [heq, Fin.snoc_last]

private theorem graftedArray_prefixLeftFinite {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) :
    PrefixLeftFinite (Function.support (graftedArrayCoeff BD sign)) := by
  let children := BD.children sign
  let T : ℝ → Set (FlagExponent m) :=
    fun a => Function.support ((BD.tail a).atlas.tree.array sign).coeff
  have hT_finite : ∀ a ∈ children, PrefixLeftFinite (T a) :=
    fun a _ => ((BD.tail a).atlas.tree.array sign).prefixLeftFinite
  have hT_empty : ∀ a ∉ children, T a = ∅ := by
    intro a ha
    ext ν
    simp only [T, Function.mem_support, mem_empty_iff_false, iff_false, not_not]
    exact BD.absent_tail sign a ha ν
  have hT_prefix : ∀ a, ∀ ν ∈ T a, ∀ (j : Fin m) (hj : j.val < i.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩ := by
    intro a ν hν j hj
    have htail_supp := (BD.tail a).prefix_support sign ν hν
    have hj' : j.val < (⟨i.val + 1, hi⟩ : Fin m).val := by
      change j.val < i.val + 1
      omega
    have hcoord := htail_supp j hj'
    have hsnoc := snoc_eq_castSucc π a ⟨j.val, hj⟩ hj'
    exact hcoord.trans hsnoc
  have hT_coord : ∀ a, ∀ ν ∈ T a, exponentCoordinates m ν i = a := by
    intro a ν hν
    have htail_supp := (BD.tail a).prefix_support sign ν hν
    have hi' : i.val < (⟨i.val + 1, hi⟩ : Fin m).val := by
      change i.val < i.val + 1
      omega
    have hcoord := htail_supp i hi'
    have hsnoc := snoc_eq_last π a hi'
    exact hcoord.trans hsnoc
  have h_fam := prefixLeftFinite_family m i π children (BD.children_left_finite sign) T
    hT_finite hT_empty hT_prefix hT_coord
  refine PrefixLeftFinite.mono h_fam ?_
  intro ν hν
  simp only [Function.mem_support, graftedArrayCoeff] at hν
  split_ifs at hν with hpre
  · simp only [mem_iUnion, T, Function.mem_support]
    exact ⟨exponentCoordinates m ν i, hν⟩
  · contradiction

private def graftedArray {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) : PairedArray m n b :=
  fun sign => {
    coeff := graftedArrayCoeff BD sign
    prefixLeftFinite := graftedArray_prefixLeftFinite BD sign
  }

private lemma packetLabel_eq_of_eq_of_ext {m : ℕ} (j i : Fin m) (hji : j = i)
    (β : Space j.val) (π : Space i.val)
    (hpref : ∀ l : Fin i.val, β ⟨l.val, by rw [hji]; exact l.isLt⟩ = π l) :
    (⟨j.castSucc, β⟩ : PacketLabel m) = ⟨i.castSucc, π⟩ := by
  subst hji
  have : β = π := funext hpref
  rw [this]

private lemma in_graftedChildren_root {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val}
    {root : Bool → LiftedFunction Tag (n + k)} (BD : BandData C D i hi π root)
    (sign : Bool) (j : Fin m) (hji : j = i) (ν : Space m)
    (hpre : ∀ (l : Fin m) (hl : l.val < i.val), ν l = π ⟨l.val, hl⟩)
    (hchild_i : ν i ∈ BD.children sign) (hj_lt : ¬ j.val < i.val) :
    ν j ∈ graftedChildren BD sign j (PacketLabel.takePrefix ν j) := by
  have hroot := packetLabel_eq_of_eq_of_ext j i hji (PacketLabel.takePrefix ν j) π (fun l => hpre ⟨l.val, by omega⟩ l.isLt)
  have hj_val : ν j = ν i := congrArg (fun k => ν k) hji
  dsimp [graftedChildren]
  rw [dif_neg hj_lt, if_pos hroot, hj_val]
  exact hchild_i

private lemma in_graftedChildren_child {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val}
    {root : Bool → LiftedFunction Tag (n + k)} (BD : BandData C D i hi π root)
    (sign : Bool) (j : Fin m) (hj_gt : i.val < j.val) (ν : Space m)
    (hpre : ∀ (l : Fin m) (hl : l.val < i.val), ν l = π ⟨l.val, hl⟩)
    (htail : ν j ∈ (BD.tail (ν i)).atlas.tree.children sign j (PacketLabel.takePrefix ν j))
    (hj_lt : ¬ j.val < i.val) :
    ν j ∈ graftedChildren BD sign j (PacketLabel.takePrefix ν j) := by
  have hroot_ne : (⟨j.castSucc, PacketLabel.takePrefix ν j⟩ : PacketLabel m) ≠ ⟨i.castSucc, π⟩ := by
    intro h
    have hval : (⟨j.castSucc, PacketLabel.takePrefix ν j⟩ : PacketLabel m).1.val = (⟨i.castSucc, π⟩ : PacketLabel m).1.val :=
      congrArg (fun x => x.1.val) h
    change j.val = i.val at hval
    omega
  have hchild : InChild i π (ν i) ⟨j.castSucc, PacketLabel.takePrefix ν j⟩ :=
    ⟨hj_gt, fun l => hpre ⟨l.val, by omega⟩ l.isLt, rfl⟩
  have hchild_ex : ∃ a, InChild i π a ⟨j.castSucc, PacketLabel.takePrefix ν j⟩ := ⟨ν i, hchild⟩
  dsimp [graftedChildren]
  rw [dif_neg hj_lt, if_neg hroot_ne, dif_pos hchild_ex]
  have heq : hchild_ex.choose = ν i := inChild_unique hchild_ex.choose_spec hchild
  rw [heq]
  exact htail

private theorem graftedArray_absent_leaf {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (ν : Space m) (j : Fin m) :
    ν j ∉ graftedChildren BD sign j (PacketLabel.takePrefix ν j) →
      (graftedArray BD sign).coeff (exponentOfCoordinates m ν) = 0 := by
  intro hnot
  by_contra hnz
  change graftedArrayCoeff BD sign (exponentOfCoordinates m ν) ≠ 0 at hnz
  dsimp [graftedArrayCoeff] at hnz
  rw [exponentCoordinates_ofCoordinates] at hnz
  split_ifs at hnz with hpre
  · have htail_nz : ((BD.tail (ν i)).atlas.tree.array sign).coeff (exponentOfCoordinates m ν) ≠ 0 := hnz
    have hchild_i : ν i ∈ BD.children sign := by
      by_contra hnc
      have := BD.absent_tail sign (ν i) hnc (exponentOfCoordinates m ν)
      exact htail_nz this
    apply hnot
    by_cases hj_lt : j.val < i.val
    · dsimp [graftedChildren]
      rw [dif_pos hj_lt]
      have hpref : PacketLabel.takePrefix ν j = fun l => π ⟨l.val, lt_trans l.isLt hj_lt⟩ := by
        ext l
        dsimp [PacketLabel.takePrefix]
        exact hpre ⟨l.val, by omega⟩ (lt_trans l.isLt hj_lt)
      rw [if_pos hpref]
      have hj_val : ν j = π ⟨j.val, hj_lt⟩ := hpre j hj_lt
      rw [hj_val]
      exact mem_singleton _
    · by_cases hji : j = i
      · exact in_graftedChildren_root BD sign j hji ν hpre hchild_i hj_lt
      · have hj_gt : i.val < j.val := by
          have : j.val ≠ i.val := fun heq => hji (Fin.ext heq)
          omega
        have htail := (BD.tail (ν i)).atlas.tree.absent_leaf sign ν j
        have htail_in : ν j ∈ (BD.tail (ν i)).atlas.tree.children sign j (PacketLabel.takePrefix ν j) := by
          by_contra hnc
          exact htail_nz (htail hnc)
        exact in_graftedChildren_child BD sign j hj_gt ν hpre htail_in hj_lt
  · contradiction

private def graftedPacketTree {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) : PacketTree m n b where
  children := graftedChildren BD
  children_left_finite := graftedChildren_left_finite BD
  array := graftedArray BD
  absent_leaf := graftedArray_absent_leaf BD

/- Proof sketch (classical). Raws: `root sign` at `⟨i.castSucc, π⟩`;
`(BD.tail a).atlas.raw sign α` when `InChild i π a α` (the child value `a` is
determined by `α`); otherwise the constant zero lifted function with
`Representative := Tag`, domain `univ`. Children: `BD.children sign` at `(i, π)`;
the tail's children at labels in a child region; `{π j}` at `(j, π|_j)` for
`j < i` (the path to the root label); `∅` elsewhere. Array: the `if` of the
`array` field; its successive-prefix left-finiteness uses
`BD.children_left_finite` at coordinate `i` (other `a` give zero coefficients by
`BD.absent_tail`) and the tails' own arrays beyond. `absent_leaf`, `absent_raw`,
`terminal_identity`, `coefficient` and `raw_independent` come from the tails in
the child regions, from `BD.absent`/`BD.absent_tail` for absent children, from
`BD.root_independent` at the root label, and are trivial for zero raws. Central:
from `BD.first` when `i.val = 0` (then `⟨i.castSucc, π⟩` is the root label),
otherwise the constant zero function. -/
private def OrdinaryCoefficient.congr {n : ℕ} {b : Space n} {c1 c2 : ComplexOrdinaryGerm b}
    (h : c1 = c2) (O : OrdinaryCoefficient n b c1) : OrdinaryCoefficient n b c2 where
  domain := O.domain
  domain_open := O.domain_open
  contains_germ := O.contains_germ
  value := O.value
  analytic := O.analytic
  coefficient_germ := by rw [← h, O.coefficient_germ]

private theorem graftedArray_coeff_leaf {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (ν : Space m) :
    (graftedArray BD sign).coeff (exponentOfCoordinates m ν) =
      if ∀ (j : Fin m) (hj : j.val < i.val), ν j = π ⟨j.val, hj⟩ then
        ((BD.tail (ν i)).atlas.tree.array sign).coeff (exponentOfCoordinates m ν)
      else 0 := by
  dsimp [graftedArray, graftedArrayCoeff]
  rw [exponentCoordinates_ofCoordinates]

private def graftedCoefficient {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b (((graftedPacketTree BD).array sign).coeff (exponentOfCoordinates m ν)) :=
  if hpre : ∀ (j : Fin m) (hj : j.val < i.val), ν j = π ⟨j.val, hj⟩ then
    have heq : ((BD.tail (ν i)).atlas.tree.array sign).coeff (exponentOfCoordinates m ν) =
      ((graftedPacketTree BD).array sign).coeff (exponentOfCoordinates m ν) := by
      change _ = (graftedArray BD sign).coeff (exponentOfCoordinates m ν)
      rw [graftedArray_coeff_leaf, if_pos hpre]
    OrdinaryCoefficient.congr heq ((BD.tail (ν i)).atlas.coefficient sign ν)
  else
    have heq : (0 : ComplexOrdinaryGerm b) =
      ((graftedPacketTree BD).array sign).coeff (exponentOfCoordinates m ν) := by
      change (0 : ComplexOrdinaryGerm b) = (graftedArray BD sign).coeff (exponentOfCoordinates m ν)
      rw [graftedArray_coeff_leaf, if_neg hpre]
    OrdinaryCoefficient.congr heq (zeroOrdinaryCoefficient n b)

private lemma value_eq_zero_aux {N : ℕ} {g1 g2 : LiftedFunction Tag N} (hg : g1 = g2)
    (hzero : ∀ (r : g2.Representative) (x : ComplexSpace N), x ∈ g2.domain r → g2.value r x = 0)
    (r : g1.Representative) (x : ComplexSpace N) (hx : x ∈ g1.domain r) :
    g1.value r x = 0 := by
  subst hg
  exact hzero r x hx

private lemma value_eq_zero_of_zero_aux {N : ℕ} {g : LiftedFunction Tag N}
    (hg : g = zeroLiftedFunction Tag N)
    (r : g.Representative) (x : ComplexSpace N) :
    g.value r x = 0 := by
  subst hg
  rfl

private lemma terminal_identity_aux {g1 g2 : LiftedFunction Tag (n + k)} (hg : g1 = g2)
    (O_val : ComplexSpace n → ℂ) (O_dom : Set (ComplexSpace n))
    (hid : ∀ (r : g2.Representative) (x : ComplexSpace (n + k)),
      x ∈ g2.domain r → (fun j => x (Fin.castAdd k j)) ∈ O_dom →
      g2.value r x = O_val (fun j => x (Fin.castAdd k j)))
    (r : g1.Representative) (x : ComplexSpace (n + k))
    (hx : x ∈ g1.domain r) (hx_dom : (fun j => x (Fin.castAdd k j)) ∈ O_dom) :
    g1.value r x = O_val (fun j => x (Fin.castAdd k j)) := by
  subst hg
  exact hid r x hx hx_dom

private theorem graftedTerminal_identity {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (ν : Space m)
    (r : (graftedRaw BD sign (PacketLabel.leaf m ν)).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ (graftedRaw BD sign (PacketLabel.leaf m ν)).domain r)
    (hdom : (fun j => x (Fin.castAdd k j)) ∈ (graftedCoefficient BD sign ν).domain) :
    (graftedRaw BD sign (PacketLabel.leaf m ν)).value r x =
      (graftedCoefficient BD sign ν).value (fun j => x (Fin.castAdd k j)) := by
  have hi_lt : i.val < m := by omega
  have hleaf_ne : PacketLabel.leaf m ν ≠ ⟨i.castSucc, π⟩ := not_leaf_eq_root hi_lt π ν
  by_cases hpre : ∀ (j : Fin m) (hj : j.val < i.val), ν j = π ⟨j.val, hj⟩
  · have hchild_ex : ∃ a, InChild i π a (PacketLabel.leaf m ν) :=
      (inChild_leaf_iff hi_lt π ν).mpr hpre
    have hraw : graftedRaw BD sign (PacketLabel.leaf m ν) =
        (BD.tail (ν i)).atlas.raw sign (PacketLabel.leaf m ν) := by
      dsimp [graftedRaw]
      rw [if_neg hleaf_ne, dif_pos hchild_ex]
      have heq : hchild_ex.choose = ν i :=
        inChild_leaf_coord hi_lt π ν hchild_ex.choose hchild_ex.choose_spec
      rw [heq]
    have hcoeff : graftedCoefficient BD sign ν =
        OrdinaryCoefficient.congr (by
          change _ = (graftedArray BD sign).coeff (exponentOfCoordinates m ν)
          rw [graftedArray_coeff_leaf, if_pos hpre])
        ((BD.tail (ν i)).atlas.coefficient sign ν) := by
      dsimp [graftedCoefficient]
      rw [dif_pos hpre]
    have hdom' : (fun j => x (Fin.castAdd k j)) ∈ ((BD.tail (ν i)).atlas.coefficient sign ν).domain := by
      have : (graftedCoefficient BD sign ν).domain =
          ((BD.tail (ν i)).atlas.coefficient sign ν).domain := by
        rw [hcoeff]
        rfl
      rwa [this] at hdom
    have hval' : (graftedCoefficient BD sign ν).value =
        ((BD.tail (ν i)).atlas.coefficient sign ν).value := by
      rw [hcoeff]
      rfl
    have htid := (BD.tail (ν i)).atlas.terminal_identity sign ν
    have htid' := terminal_identity_aux hraw
      ((BD.tail (ν i)).atlas.coefficient sign ν).value
      ((BD.tail (ν i)).atlas.coefficient sign ν).domain
      htid r x hx hdom'
    rw [htid', hval']
  · have hnot_child : ¬ ∃ a, InChild i π a (PacketLabel.leaf m ν) := by
      rw [inChild_leaf_iff hi_lt π ν]
      exact hpre
    have hraw : graftedRaw BD sign (PacketLabel.leaf m ν) =
        zeroLiftedFunction Tag (n + k) := by
      dsimp [graftedRaw]
      rw [if_neg hleaf_ne, dif_neg hnot_child]
    have hcoeff : graftedCoefficient BD sign ν =
        OrdinaryCoefficient.congr (by
          change (0 : ComplexOrdinaryGerm b) = (graftedArray BD sign).coeff (exponentOfCoordinates m ν)
          rw [graftedArray_coeff_leaf, if_neg hpre])
        (zeroOrdinaryCoefficient n b) := by
      dsimp [graftedCoefficient]
      rw [dif_neg hpre]
    have hval' : (graftedCoefficient BD sign ν).value =
        (zeroOrdinaryCoefficient n b).value := by
      rw [hcoeff]
      rfl
    have hzero_raw : (graftedRaw BD sign (PacketLabel.leaf m ν)).value r x = 0 :=
      value_eq_zero_of_zero_aux hraw r x
    rw [hzero_raw, hval']
    rfl

private def packetLabel_eval (α : PacketLabel m) (pos : ℕ) : ℝ :=
  if h : pos < α.1.val then α.2 ⟨pos, h⟩ else 0

private theorem packetLabel_eval_child_last (j : Fin m) (α : Space j.val) (a : ℝ) :
    packetLabel_eval (PacketLabel.child j α a) j.val = a := by
  dsimp [packetLabel_eval, PacketLabel.child]
  have hpos : j.val < j.val + 1 := Nat.lt_succ_self j.val
  rw [dif_pos hpos]
  have heq : (⟨j.val, hpos⟩ : Fin (j.val + 1)) = Fin.last j.val := by ext; rfl
  rw [heq, Fin.snoc_last]

private theorem packetLabel_eval_child_castSucc (j : Fin m) (α : Space j.val) (a : ℝ) (l : Fin j.val) :
    packetLabel_eval (PacketLabel.child j α a) l.val = α l := by
  dsimp [packetLabel_eval, PacketLabel.child]
  have hpos : l.val < j.val + 1 := Nat.lt_succ_of_lt l.isLt
  rw [dif_pos hpos]
  have heq : (⟨l.val, hpos⟩ : Fin (j.val + 1)) = Fin.castSucc l := by ext; rfl
  rw [heq, Fin.snoc_castSucc]

private theorem packetLabel_eval_root_label (i : Fin m) (π : Space i.val) (pos : ℕ) (hpos : pos < i.val) :
    packetLabel_eval (⟨i.castSucc, π⟩ : PacketLabel m) pos = π ⟨pos, hpos⟩ := by
  dsimp [packetLabel_eval]
  rw [dif_pos hpos]

private theorem not_child_eq_root_of_not_mem {C : PacketCore Tag F n b} {D : PacketData C}
    {i : Fin m} {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (ha : a ∉ graftedChildren BD sign j α) :
    PacketLabel.child j α a ≠ ⟨i.castSucc, π⟩ := by
  intro hroot
  have h1 : (PacketLabel.child j α a).1.val = (⟨i.castSucc, π⟩ : PacketLabel m).1.val :=
    congrArg (fun x => x.1.val) hroot
  change j.val + 1 = i.val at h1
  have hj_lt : j.val < i.val := by omega
  have ha_eq : a = π ⟨j.val, hj_lt⟩ := by
    have h_eval := congrArg (fun x => packetLabel_eval x j.val) hroot
    rw [packetLabel_eval_child_last, packetLabel_eval_root_label i π j.val hj_lt] at h_eval
    exact h_eval
  have hα_eq : α = fun l => π ⟨l.val, lt_trans l.isLt hj_lt⟩ := by
    ext l
    have h_eval := congrArg (fun x => packetLabel_eval x l.val) hroot
    rw [packetLabel_eval_child_castSucc, packetLabel_eval_root_label i π l.val (lt_trans l.isLt hj_lt)] at h_eval
    exact h_eval
  have hin : a ∈ graftedChildren BD sign j α := by
    dsimp [graftedChildren]
    rw [dif_pos hj_lt, if_pos hα_eq, ha_eq]
    exact mem_singleton _
  exact ha hin

private lemma child_eq_of_label_eq {i : Fin m} {π : Space i.val}
    {j : Fin m} {α : Space j.val} {a : ℝ}
    (h : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨i.castSucc, π⟩) :
    PacketLabel.child j α a = PacketLabel.child i π a := by
  have h_val : i.val = j.val := (congrArg (fun (x : PacketLabel m) => x.1.val) h).symm
  have hij : i = j := Fin.ext h_val
  subst hij
  have hα : α = π := by
    ext l
    have h_eval := congrArg (fun x => packetLabel_eval x l.val) h
    rw [packetLabel_eval_root_label i α l.val l.isLt,
        packetLabel_eval_root_label i π l.val l.isLt] at h_eval
    exact h_eval
  subst hα
  rfl

private lemma inChild_child_imp_inChild {i : Fin m} {π : Space i.val}
    {j : Fin m} {α : Space j.val} {a b : ℝ}
    (hroot_ne : (⟨j.castSucc, α⟩ : PacketLabel m) ≠ ⟨i.castSucc, π⟩)
    (hb : InChild i π b (PacketLabel.child j α a)) :
    i.val < j.val ∧ InChild i π b ⟨j.castSucc, α⟩ := by
  by_cases hj_lt : j.val < i.val
  · exfalso
    exact not_inChild_child_of_lt π b hj_lt α a hb
  · by_cases hji : j.val = i.val
    · exfalso
      have heq_j : i = j := (Fin.ext hji).symm
      subst heq_j
      rcases hb with ⟨hlt, hpre, hcoord⟩
      have hα : α = π := by
        ext l
        have hl := hpre l
        have heq_cast : (⟨l.val, by omega⟩ : Fin (i.val + 1)) = Fin.castSucc l := by ext; rfl
        dsimp [PacketLabel.child] at hl
        rw [heq_cast, Fin.snoc_castSucc] at hl
        exact hl
      subst hα
      exact hroot_ne rfl
    · have hj_gt : i.val < j.val := by omega
      refine ⟨hj_gt, (inChild_child_of_gt π b hj_gt α a).mp hb⟩

private theorem graftedAbsent_raw {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (ha : a ∉ (graftedPacketTree BD).children sign j α)
    (r : (graftedRaw BD sign (PacketLabel.child j α a)).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ (graftedRaw BD sign (PacketLabel.child j α a)).domain r) :
    (graftedRaw BD sign (PacketLabel.child j α a)).value r x = 0 := by
  change a ∉ graftedChildren BD sign j α at ha
  have hroot_ne := not_child_eq_root_of_not_mem BD sign j α a ha
  by_cases hroot_label : (⟨j.castSucc, α⟩ : PacketLabel m) = ⟨i.castSucc, π⟩
  · have hchild_eq := child_eq_of_label_eq hroot_label (a := a)
    have hj_val : j.val = i.val := congrArg (fun x : PacketLabel m => x.1.val) hroot_label
    have hj_lt : ¬ j.val < i.val := by omega
    have ha_child : a ∉ BD.children sign := by
      intro hin
      apply ha
      dsimp [graftedChildren]
      rw [dif_neg hj_lt, if_pos hroot_label]
      exact hin
    have hchild : InChild i π a (PacketLabel.child j α a) := by
      rw [hchild_eq]
      exact inChild_child_self hi π a
    have hchild_ex : ∃ b, InChild i π b (PacketLabel.child j α a) := ⟨a, hchild⟩
    have hraw : graftedRaw BD sign (PacketLabel.child j α a) =
        (BD.tail a).atlas.raw sign (PacketLabel.child j α a) := by
      dsimp [graftedRaw]
      rw [if_neg hroot_ne, dif_pos hchild_ex]
      have heq : hchild_ex.choose = a := inChild_unique hchild_ex.choose_spec hchild
      rw [heq]
    have hroot_eq : (BD.tail a).atlas.raw sign ⟨(⟨i.val + 1, hi⟩ : Fin m).castSucc, Fin.snoc π a⟩ =
        BD.coefficient a sign := (BD.tail a).root_eq sign
    have hchild_is_root : PacketLabel.child i π a = ⟨(⟨i.val + 1, hi⟩ : Fin m).castSucc, Fin.snoc π a⟩ := rfl
    have hraw' : graftedRaw BD sign (PacketLabel.child j α a) = BD.coefficient a sign := by
      rw [hraw, hchild_eq, hchild_is_root, hroot_eq]
    have habsent := BD.absent sign a ha_child
    exact value_eq_zero_aux hraw' habsent r x hx
  · by_cases hchild_c_ex : ∃ b, InChild i π b (PacketLabel.child j α a)
    · obtain ⟨b, hb⟩ := hchild_c_ex
      have ⟨hj_gt, hb_label⟩ := inChild_child_imp_inChild hroot_label hb
      have hj_lt : ¬ j.val < i.val := by omega
      have hchild_label_ex : ∃ b', InChild i π b' ⟨j.castSucc, α⟩ := ⟨b, hb_label⟩
      have ha_child : a ∉ (BD.tail b).atlas.tree.children sign j α := by
        intro hin
        apply ha
        dsimp [graftedChildren]
        rw [dif_neg hj_lt, if_neg hroot_label, dif_pos hchild_label_ex]
        have heq : hchild_label_ex.choose = b := inChild_unique hchild_label_ex.choose_spec hb_label
        rw [heq]
        exact hin
      have hraw : graftedRaw BD sign (PacketLabel.child j α a) =
          (BD.tail b).atlas.raw sign (PacketLabel.child j α a) := by
        dsimp [graftedRaw]
        rw [if_neg hroot_ne, dif_pos (⟨b, hb⟩ : ∃ b', InChild i π b' (PacketLabel.child j α a))]
        have heq : (⟨b, hb⟩ : ∃ b', InChild i π b' (PacketLabel.child j α a)).choose = b :=
          inChild_unique (⟨b, hb⟩ : ∃ b', InChild i π b' (PacketLabel.child j α a)).choose_spec hb
        rw [heq]
      have habsent := (BD.tail b).atlas.absent_raw sign j α a ha_child
      exact value_eq_zero_aux hraw habsent r x hx
    · have hraw : graftedRaw BD sign (PacketLabel.child j α a) = zeroLiftedFunction Tag (n + k) := by
        dsimp [graftedRaw]
        rw [if_neg hroot_ne, dif_neg hchild_c_ex]
      exact value_eq_zero_of_zero_aux hraw r x

private def graftedPacketAtlas {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) : PacketAtlas Tag F n b where
  tree := graftedPacketTree BD
  raw := graftedRaw BD
  raw_independent := graftedRaw_independent BD
  central := graftedCentral BD
  central_holomorphic := graftedCentral_holomorphic BD
  root_coverage := graftedRoot_coverage BD
  root_identity := graftedRoot_identity BD
  coefficient := graftedCoefficient BD
  terminal_identity := graftedTerminal_identity BD
  absent_raw := graftedAbsent_raw BD

private theorem graftedAtlas_root_eq {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) :
    (graftedPacketAtlas BD).raw sign ⟨i.castSucc, π⟩ = root sign := by
  dsimp [graftedPacketAtlas, graftedRaw]
  rw [if_pos rfl]

private theorem graftedAtlas_child_raw {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (a : ℝ) (α : PacketLabel m)
    (hchild : InChild i π a α) :
    (graftedPacketAtlas BD).raw sign α = (BD.tail a).atlas.raw sign α := by
  have hroot : α ≠ ⟨i.castSucc, π⟩ := by
    intro heq
    subst heq
    exact not_inChild_root hchild
  have hchild_ex : ∃ a', InChild i π a' α := ⟨a, hchild⟩
  dsimp [graftedPacketAtlas, graftedRaw]
  rw [if_neg hroot, dif_pos hchild_ex]
  have heq : hchild_ex.choose = a := inChild_unique hchild_ex.choose_spec hchild
  rw [heq]

private lemma other_raw_aux {N : ℕ} (g : LiftedFunction Tag N)
    (hg : g = zeroLiftedFunction Tag N) :
    (∀ t : Tag, ∃ r : g.Representative, g.tag r = t ∧ g.domain r = Set.univ) ∧
    ∀ r x, g.value r x = 0 := by
  subst hg
  refine ⟨fun t => ⟨t, rfl, rfl⟩, fun _ _ => rfl⟩

private theorem graftedAtlas_other_raw {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (α : PacketLabel m)
    (hroot : α ≠ ⟨i.castSucc, π⟩) (hchild : ∀ a, ¬ InChild i π a α) :
    (∀ t : Tag, ∃ r : ((graftedPacketAtlas BD).raw sign α).Representative,
      ((graftedPacketAtlas BD).raw sign α).tag r = t ∧ ((graftedPacketAtlas BD).raw sign α).domain r = Set.univ) ∧
    ∀ r x, ((graftedPacketAtlas BD).raw sign α).value r x = 0 := by
  have hchild_ex : ¬ ∃ a, InChild i π a α := by
    intro ⟨a, ha⟩
    exact hchild a ha
  have heq : (graftedPacketAtlas BD).raw sign α = zeroLiftedFunction Tag (n + k) := by
    dsimp [graftedPacketAtlas, graftedRaw]
    rw [if_neg hroot, dif_neg hchild_ex]
  exact other_raw_aux ((graftedPacketAtlas BD).raw sign α) heq

private theorem graftedAtlas_root_children {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) :
    (graftedPacketAtlas BD).tree.children sign i π = BD.children sign := by
  change graftedChildren BD sign i π = BD.children sign
  dsimp [graftedChildren]
  rw [dif_neg (lt_irrefl _), if_pos rfl]

private theorem graftedAtlas_child_children {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (a : ℝ) (j : Fin m) (β : Space j.val)
    (hchild : InChild i π a ⟨j.castSucc, β⟩) :
    (graftedPacketAtlas BD).tree.children sign j β = (BD.tail a).atlas.tree.children sign j β := by
  change graftedChildren BD sign j β = _
  have hj_val := inChild_val_lt hchild
  change i.val < j.val at hj_val
  have hj_lt : ¬ j.val < i.val := by omega
  have hroot_ne : (⟨j.castSucc, β⟩ : PacketLabel m) ≠ ⟨i.castSucc, π⟩ := by
    intro heq
    have h1 := congrArg (fun x : PacketLabel m => x.1.val) heq
    change j.val = i.val at h1
    omega
  have hchild_ex : ∃ a', InChild i π a' ⟨j.castSucc, β⟩ := ⟨a, hchild⟩
  dsimp [graftedChildren]
  rw [dif_neg hj_lt, if_neg hroot_ne, dif_pos hchild_ex]
  have heq : hchild_ex.choose = a := inChild_unique hchild_ex.choose_spec hchild
  rw [heq]

private theorem graftedAtlas_array {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) (sign : Bool) (ν : FlagExponent m) :
    ((graftedPacketAtlas BD).tree.array sign).coeff ν =
      if ∀ (j : Fin m) (hj : j.val < i.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩ then
        ((BD.tail (exponentCoordinates m ν i)).atlas.tree.array sign).coeff ν
      else 0 := rfl

private def graftedBandAtlas {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) : BandAtlas BD where
  atlas := graftedPacketAtlas BD
  root_eq := graftedAtlas_root_eq BD
  child_raw := graftedAtlas_child_raw BD
  other_raw := graftedAtlas_other_raw BD
  root_children := graftedAtlas_root_children BD
  child_children := graftedAtlas_child_children BD
  array := graftedAtlas_array BD

/-- Band data have a grafted atlas. Source: 03-separation.tex:62–76,238–253. -/
theorem bandAtlas_exists {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) : Nonempty (BandAtlas BD) :=
  ⟨graftedBandAtlas BD⟩

/- Proof sketch. `⟨graftedBandAtlas BD, _⟩`: its tree's children are `graftedChildren BD` (above), whose first branch
(`j.val < i.val` and the prefix is `π`'s) is `{π ⟨j.val, hj⟩}`; `Set.mem_singleton`. -/
/-- The grafted band atlas has the fixed prefix `π` as a branch below the band: at each band `j < i`, on the prefix of
`π`, the child `π j`. Source: 03-separation.tex:62–76; 04-calculus.tex:245–313,356–390. -/
theorem bandAtlas_exists_path {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {hi : i.val + 1 < m} {π : Space i.val} {root : Bool → LiftedFunction Tag (n + k)}
    (BD : BandData C D i hi π root) :
    ∃ BA : BandAtlas BD, ∀ sign (j : Fin m) (hj : j.val < i.val),
      π ⟨j.val, hj⟩ ∈ BA.atlas.tree.children sign j (fun l => π ⟨l.val, lt_trans l.isLt hj⟩) := by
  refine ⟨graftedBandAtlas BD, fun sign j hj => ?_⟩
  change π ⟨j.val, hj⟩ ∈ graftedChildren BD sign j (fun l => π ⟨l.val, lt_trans l.isLt hj⟩)
  dsimp only [graftedChildren]
  rw [dif_pos hj, if_pos rfl, Set.mem_singleton_iff]

end Hilbert16.OwningSymbols
