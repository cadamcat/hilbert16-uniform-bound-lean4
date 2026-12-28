import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Ordinary raw functions of a formal packet series

A coefficient germ that already has a holomorphic representative becomes a
raw function of the ordinary coordinates. Full-length labels use that
representative. The root, when it is shorter than a leaf, uses a supplied
constant, and every proper nonterminal label is zero. A zero germ has to be
represented by the zero function, so an absent leaf vanishes.
Source: 04-calculus.tex:90–109,315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint
open Set

variable {m n k : ℕ} {b : Space n}

/-- Projection onto the ordinary coordinates of an independent chart. -/
def ordinaryProjectionCLM (n k : ℕ) : ComplexSpace (n + k) →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ) (Fin.castAdd k j)

def ordinaryProjection {n k : ℕ} (x : ComplexSpace (n + k)) : ComplexSpace n :=
  ordinaryProjectionCLM n k x

theorem ordinaryProjection_apply {n k : ℕ} (x : ComplexSpace (n + k)) (j : Fin n) :
    ordinaryProjection x j = x (Fin.castAdd k j) := rfl

/-- The ordinary representative, viewed on the independent chart and constant
in the free coordinates. -/
def ordinaryLifted (Tag : Type) {n : ℕ} (k : ℕ) {b : Space n} {c : ComplexOrdinaryGerm b}
    (A : OrdinaryCoefficient n b c) : LiftedFunction Tag (n + k) where
  Representative := Tag
  tag := id
  domain := fun _ => ordinaryProjection ⁻¹' A.domain
  domain_open := fun _ => A.domain_open.preimage (ordinaryProjectionCLM n k).continuous
  value := fun _ x => A.value (ordinaryProjection x)
  smooth := fun _ => by
    have hA : AnalyticOnNhd ℂ
        (fun y : ComplexSpace (n + k) => A.value (ordinaryProjection (k := k) y))
        (ordinaryProjection (k := k) ⁻¹' A.domain) := by
      intro y hy
      exact (A.analytic (ordinaryProjection (k := k) y) hy).comp
        (AnalyticAt.pi fun j =>
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
            (Fin.castAdd k j)).analyticAt y)
    exact AnalyticOnNhd.contDiffOn_of_completeSpace (n := (⊤ : ℕ∞))
      (AnalyticOnNhd.restrictScalars (𝕜 := ℝ) hA)
  overlap := fun _ _ _ _ _ => rfl

theorem ordinaryLifted_value (Tag : Type) {n : ℕ} (k : ℕ) {b : Space n}
    {c : ComplexOrdinaryGerm b} (A : OrdinaryCoefficient n b c) (r : Tag)
    (x : ComplexSpace (n + k)) :
    (ordinaryLifted Tag k A).value r x = A.value (ordinaryProjection x) := rfl

theorem ordinaryLifted_independent (Tag : Type) {n : ℕ} (k : ℕ) {b : Space n}
    {c : ComplexOrdinaryGerm b} (A : OrdinaryCoefficient n b c) (node : Fin k → ℕ)
    (depth : ℕ) :
    (ordinaryLifted Tag k A).IndependentBefore node depth := by
  intro r x y _ _ hord _
  exact congrArg A.value (funext fun j => hord j)

/-- The last coordinate of a full-length child is the appended child value. -/
theorem castLeaf_child {m : ℕ} (j : Fin m) (α : Space j.val) (a : ℝ)
    (h : (PacketLabel.child j α a).1.val = m) :
    castLeaf (PacketLabel.child j α a) h j = a := by
  simp only [castLeaf]
  rw [show Fin.cast h.symm j = Fin.last j.val from Fin.ext rfl]
  simp only [PacketLabel.child, Fin.snoc_last]

/-- The earlier coordinates of a full-length child reproduce the prefix. -/
theorem castLeaf_child_prefix {m : ℕ} (j : Fin m) (α : Space j.val) (a : ℝ)
    (h : (PacketLabel.child j α a).1.val = m) :
    PacketLabel.takePrefix (castLeaf (PacketLabel.child j α a) h) j = α := by
  funext i
  simp only [PacketLabel.takePrefix, castLeaf]
  rw [show Fin.cast h.symm ⟨i.val, lt_trans i.isLt j.isLt⟩ = Fin.castSucc i from Fin.ext rfl]
  simp only [PacketLabel.child, Fin.snoc_castSucc]

/-- Ordinary domain of one label. A leaf uses the coefficient domain, and every
shorter label uses the whole independent space. -/
def seriesTailDomain {m n : ℕ} (k : ℕ) {b : Space n} (T : PacketTree m n b)
    (coeff : ∀ sign ν, OrdinaryCoefficient n b
      ((T.array sign).coeff (exponentOfCoordinates m ν)))
    (sign : Bool) (α : PacketLabel m) : Set (ComplexSpace (n + k)) :=
  if h : α.1.val = m then
    ordinaryProjection ⁻¹' (coeff sign (castLeaf α h)).domain
  else
    Set.univ

theorem seriesTailDomain_open {m n : ℕ} (k : ℕ) {b : Space n} (T : PacketTree m n b)
    (coeff : ∀ sign ν, OrdinaryCoefficient n b
      ((T.array sign).coeff (exponentOfCoordinates m ν)))
    (sign : Bool) (α : PacketLabel m) : IsOpen (seriesTailDomain k T coeff sign α) := by
  by_cases h : α.1.val = m
  · simp only [seriesTailDomain, dite_eq_left h]
    exact ((coeff sign (castLeaf α h)).domain_open).preimage
      (ordinaryProjectionCLM n k).continuous
  · simp only [seriesTailDomain, dite_eq_right h]
    exact isOpen_univ

/-- Value of one label. A leaf reads its ordinary coefficient. A shorter root
reads `rootValue`, and every other nonterminal label is zero. -/
def seriesTailValue {m n : ℕ} (k : ℕ) {b : Space n} (T : PacketTree m n b)
    (coeff : ∀ sign ν, OrdinaryCoefficient n b
      ((T.array sign).coeff (exponentOfCoordinates m ν)))
    (rootValue : ℂ) (sign : Bool) (α : PacketLabel m) (x : ComplexSpace (n + k)) : ℂ :=
  if h : α.1.val = m then
    (coeff sign (castLeaf α h)).value (ordinaryProjection x)
  else if α.1.val = 0 then
    rootValue
  else
    0

theorem seriesTailValue_smooth {m n : ℕ} (k : ℕ) {b : Space n} (T : PacketTree m n b)
    (coeff : ∀ sign ν, OrdinaryCoefficient n b
      ((T.array sign).coeff (exponentOfCoordinates m ν)))
    (rootValue : ℂ) (sign : Bool) (α : PacketLabel m) :
    ContDiffOn ℝ ⊤ (seriesTailValue k T coeff rootValue sign α)
      (seriesTailDomain k T coeff sign α) := by
  by_cases h : α.1.val = m
  · have hdom : seriesTailDomain k T coeff sign α =
        ordinaryProjection ⁻¹' (coeff sign (castLeaf α h)).domain := by
      simp only [seriesTailDomain, dite_eq_left h]
    have hfun : seriesTailValue k T coeff rootValue sign α =
        fun x => (coeff sign (castLeaf α h)).value (ordinaryProjection x) := by
      funext x
      simp only [seriesTailValue, dite_eq_left h]
    rw [hdom, hfun]
    have hA : AnalyticOnNhd ℂ
        (fun y : ComplexSpace (n + k) =>
          (coeff sign (castLeaf α h)).value (ordinaryProjection (k := k) y))
        (ordinaryProjection (k := k) ⁻¹' (coeff sign (castLeaf α h)).domain) := by
      intro y hy
      exact ((coeff sign (castLeaf α h)).analytic (ordinaryProjection (k := k) y) hy).comp
        (AnalyticAt.pi fun j =>
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
            (Fin.castAdd k j)).analyticAt y)
    exact AnalyticOnNhd.contDiffOn_of_completeSpace (n := ⊤)
      (AnalyticOnNhd.restrictScalars (𝕜 := ℝ) hA)
  · have hdom : seriesTailDomain k T coeff sign α = Set.univ := by
      simp only [seriesTailDomain, dite_eq_right h]
    have hfun : seriesTailValue k T coeff rootValue sign α =
        fun _ => if α.1.val = 0 then rootValue else 0 := by
      funext x
      simp only [seriesTailValue, dite_eq_right h]
    rw [hdom, hfun]
    exact contDiffOn_const

/-- One raw function for every label, with a single representative type. -/
def seriesTailRaw (Tag : Type) {m n : ℕ} (k : ℕ) {b : Space n} (T : PacketTree m n b)
    (coeff : ∀ sign ν, OrdinaryCoefficient n b
      ((T.array sign).coeff (exponentOfCoordinates m ν)))
    (rootValue : ℂ) (sign : Bool) (α : PacketLabel m) : LiftedFunction Tag (n + k) where
  Representative := Tag
  tag := id
  domain := fun _ => seriesTailDomain k T coeff sign α
  domain_open := fun _ => seriesTailDomain_open k T coeff sign α
  value := fun _ => seriesTailValue k T coeff rootValue sign α
  smooth := fun _ => (seriesTailValue_smooth k T coeff rootValue sign α).of_le le_top
  overlap := fun _ _ _ _ _ => rfl

/-- A tail at depth zero whose leaves are the supplied ordinary representatives.
`hzero` forces a zero germ to be the zero function on its representative. -/
def seriesTail (Tag : Type) (F : FlagSignature m k) (T : PacketTree m n b)
    (coeff : ∀ sign ν, OrdinaryCoefficient n b
      ((T.array sign).coeff (exponentOfCoordinates m ν)))
    (hzero : ∀ sign ν, (T.array sign).coeff (exponentOfCoordinates m ν) = 0 →
      ∀ x, (coeff sign ν).value x = 0)
    (rootValue : ℂ) : LaterTailAtlas Tag F n b 0 where
  tree := T
  raw := seriesTailRaw Tag k T coeff rootValue
  raw_independent := by
    intro sign α _ r x y _ _ hord _
    dsimp only [seriesTailRaw]
    by_cases h : α.1.val = m
    · simp only [seriesTailValue, dite_eq_left h]
      refine congrArg (fun z => (coeff sign (castLeaf α h)).value z) ?_
      funext j
      exact hord j
    · simp only [seriesTailValue, dite_eq_right h]
  earlier_zero := by
    intro _ _ _ j hj
    exact (Nat.not_lt_zero j.val hj).elim
  coefficient := coeff
  terminal_identity := by
    intro sign ν r x _ _ _
    dsimp only [seriesTailRaw]
    have hlen : (PacketLabel.leaf m ν).1.val = m := rfl
    simp only [seriesTailValue, dite_eq_left hlen]
    have hleaf : castLeaf (PacketLabel.leaf m ν) hlen = ν := by
      funext i
      simp only [castLeaf, PacketLabel.leaf]
      exact congrArg ν (Fin.ext rfl)
    rw [hleaf]
    exact congrArg ((coeff sign ν).value)
      (funext fun j => ordinaryProjection_apply x j)
  absent_raw := by
    intro sign j α a _ ha r x _
    dsimp only [seriesTailRaw]
    by_cases hlen : (PacketLabel.child j α a).1.val = m
    · simp only [seriesTailValue, dite_eq_left hlen]
      have hcoeff : (T.array sign).coeff
          (exponentOfCoordinates m (castLeaf (PacketLabel.child j α a) hlen)) = 0 := by
        refine T.absent_leaf sign (castLeaf (PacketLabel.child j α a) hlen) j ?_
        rw [castLeaf_child j α a hlen, castLeaf_child_prefix j α a hlen]
        exact ha
      exact hzero sign (castLeaf (PacketLabel.child j α a) hlen) hcoeff
        (ordinaryProjection x)
    · simp only [seriesTailValue, dite_eq_right hlen]
      exact ite_eq_right (by simpa only [PacketLabel.child] using Nat.succ_ne_zero j.val)

/-- When the root is not itself a leaf, its raw value is the supplied constant. -/
theorem seriesTail_root_value (Tag : Type) (F : FlagSignature m k) (T : PacketTree m n b)
    (coeff : ∀ sign ν, OrdinaryCoefficient n b
      ((T.array sign).coeff (exponentOfCoordinates m ν)))
    (hzero : ∀ sign ν, (T.array sign).coeff (exponentOfCoordinates m ν) = 0 →
      ∀ x, (coeff sign ν).value x = 0)
    (rootValue : ℂ) (hm : m ≠ 0) (sign : Bool) (r : Tag) (x : ComplexSpace (n + k)) :
    ((seriesTail Tag F T coeff hzero rootValue).raw sign (PacketLabel.root m)).value r x =
      rootValue := by
  dsimp only [seriesTail, seriesTailRaw]
  have hlen : (PacketLabel.root m).1.val ≠ m := by
    intro h
    have h0 : (PacketLabel.root m).1.val = 0 := rfl
    exact hm (h0.symm.trans h).symm
  rw [seriesTailValue, dite_eq_right hlen]
  simp only [PacketLabel.root]
  exact ite_eq_left rfl

#print axioms ordinaryLifted_independent
#print axioms castLeaf_child
#print axioms castLeaf_child_prefix
#print axioms seriesTailDomain_open
#print axioms seriesTailValue_smooth
#print axioms seriesTail
#print axioms seriesTail_root_value

end Hilbert16.ExponentialMonomial
