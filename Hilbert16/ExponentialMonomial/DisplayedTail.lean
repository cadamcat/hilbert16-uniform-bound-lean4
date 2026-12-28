import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.ExponentialOrdinary
import Hilbert16.ExponentialMonomial.ProductOrdinary
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.TaylorAtlas
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LateralMonomial
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Depth-zero tail of the displayed monomial

The root label is the sign-symmetric first-band monomial. Each full-length label
reads the ordinary coefficient of the leading monomial times the later-rate
unit. Every proper nonterminal label is zero.
Source: 04-calculus.tex:337–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open Set

variable {m n k : ℕ} {b : Space n}

/-- The displayed tree: the Taylor tree of the monomial, whose children are the
formally nonvanishing coefficients of the successive band expansions. -/
def displayedPacketTree {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (_scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b) :
    PacketTree m n b :=
  taylorTree C γ

/-- Ordinary coefficient of that tree at a coordinate exponent: the leaf terms'
actual holomorphic representative, replaced by zero when the germ vanishes. -/
def displayedCoeff {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (_scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b
      (((displayedPacketTree F C γ scaleCoeff).array sign).coeff
        (exponentOfCoordinates m ν)) :=
  ordinaryVanish (ordinaryCoefficientRewrite (by
    change _ = leafGerm C sign (leafTerms C γ sign (exponentCoordinates m (exponentOfCoordinates m ν)))
    rw [exponentCoordinates_ofCoordinates]) (leafOrdinary C sign (leafTerms C γ sign ν)))

/-- Which raw function a label uses. -/
inductive DisplayedSpec {m : ℕ} (γ : Space m) (α : PacketLabel m) : Type where
  | root : α.1.val = 0 → DisplayedSpec γ α
  | leaf : (h : α.1.val = m) → DisplayedSpec γ α
  | tail : α.1.val ≠ 0 → (hm : α.1.val ≠ m) → labelAgrees γ α → DisplayedSpec γ α
  | offPath : α.1.val ≠ 0 → α.1.val ≠ m → ¬ labelAgrees γ α → DisplayedSpec γ α

def displayedSpec (γ : Space m) (α : PacketLabel m) : DisplayedSpec γ α :=
  haveI : Decidable (labelAgrees γ α) := Classical.dec _
  if h0 : α.1.val = 0 then
    .root h0
  else if hm : α.1.val = m then
    .leaf hm
  else if hagree : labelAgrees γ α then
    .tail h0 hm hagree
  else
    .offPath h0 hm hagree

theorem displayedSpec_of_root {γ : Space m} {α : PacketLabel m} (h : α.1.val = 0) :
    displayedSpec γ α = .root h := by
  unfold displayedSpec
  exact dite_eq_left h

theorem displayedSpec_of_leaf {γ : Space m} {α : PacketLabel m}
    (h : α.1.val = m) (h0 : α.1.val ≠ 0) :
    displayedSpec γ α = .leaf h := by
  unfold displayedSpec
  rw [dite_eq_right h0, dite_eq_left h]

theorem displayedSpec_of_tail {γ : Space m} {α : PacketLabel m}
    (h0 : α.1.val ≠ 0) (hm : α.1.val ≠ m) (hagree : labelAgrees γ α) :
    displayedSpec γ α = .tail h0 hm hagree := by
  unfold displayedSpec
  rw [dite_eq_right h0, dite_eq_right hm, dite_eq_left hagree]

theorem displayedSpec_of_offPath {γ : Space m} {α : PacketLabel m}
    (h0 : α.1.val ≠ 0) (hm : α.1.val ≠ m) (hagree : ¬ labelAgrees γ α) :
    displayedSpec γ α = .offPath h0 hm hagree := by
  unfold displayedSpec
  rw [dite_eq_right h0, dite_eq_right hm, dite_eq_right hagree]

/-- Root monomial, ordinary leaf, later-band tail monomial along `γ`, or the
Taylor raw of an off-path label. -/
def displayedRaw {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) : LiftedFunction Tag (n + k) :=
  match displayedSpec γ α with
  | .root _ => symmetricMonomial C γ
  | .leaf h =>
      ordinaryLifted Tag k
        (displayedCoeff F C γ scaleCoeff scaleRep sign (castLeaf α h))
  | .tail _ hm _ =>
      bandMonomial C sign (labelBand α hm) (tailExponent γ (labelBand α hm))
  | .offPath _ hm _ =>
      taylorLifted C sign (labelBand α hm)
        (labelTerms C γ sign α.1.val (Nat.le_of_lt_succ α.1.isLt) α.2)

theorem displayedRaw_of_root {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = 0) :
    displayedRaw F C γ scaleCoeff scaleRep sign α = symmetricMonomial C γ := by
  unfold displayedRaw
  rw [displayedSpec_of_root h]

theorem displayedRaw_of_leaf {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) (h : α.1.val = m) (h0 : α.1.val ≠ 0) :
    displayedRaw F C γ scaleCoeff scaleRep sign α =
      ordinaryLifted Tag k
        (displayedCoeff F C γ scaleCoeff scaleRep sign (castLeaf α h)) := by
  unfold displayedRaw
  rw [displayedSpec_of_leaf h h0]

theorem displayedRaw_of_tail {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) (h0 : α.1.val ≠ 0) (hm : α.1.val ≠ m)
    (hagree : labelAgrees γ α) :
    displayedRaw F C γ scaleCoeff scaleRep sign α =
      bandMonomial C sign (labelBand α hm) (tailExponent γ (labelBand α hm)) := by
  unfold displayedRaw
  rw [displayedSpec_of_tail h0 hm hagree]

theorem displayedRaw_of_offPath {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) (α : PacketLabel m) (h0 : α.1.val ≠ 0) (hm : α.1.val ≠ m)
    (hagree : ¬ labelAgrees γ α) :
    displayedRaw F C γ scaleCoeff scaleRep sign α =
      taylorLifted C sign (labelBand α hm)
        (labelTerms C γ sign α.1.val (Nat.le_of_lt_succ α.1.isLt) α.2) := by
  unfold displayedRaw
  rw [displayedSpec_of_offPath h0 hm hagree]

private theorem value_of_raw_eq {Tag : Type} {d : ℕ} {g k : LiftedFunction Tag d}
    (h : g = k) (r : g.Representative) (x : ComplexSpace d) :
    g.value r x = k.value (cast (congrArg LiftedFunction.Representative h) r) x := by
  subst h
  rfl

/-- A leaf raw value is the ordinary representative. The representative of
`ordinaryLifted` is `Tag`, so the equality is substituted before reading
`.value`; a cast representative does not match `ordinaryLifted_value`. -/
private theorem lifted_ordinary_value {Tag : Type} {n k : ℕ} {b : Space n}
    {c : ComplexOrdinaryGerm b} {A : OrdinaryCoefficient n b c}
    {g : LiftedFunction Tag (n + k)}
    (h : g = ordinaryLifted Tag k A) (r : g.Representative) (x : ComplexSpace (n + k)) :
    g.value r x = A.value (ordinaryProjection x) := by
  subst h
  rfl

private theorem taylorLifted_value_of_nil {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (sign : Bool)
    (band : Fin m) {terms : List (TaylorTerm m band.val)} (h : terms = [])
    (R : (taylorLifted C sign band terms).Representative) (x : ComplexSpace (n + k)) :
    (taylorLifted C sign band terms).value R x = 0 := by
  subst h
  rfl

/-- The displayed monomial as a depth-zero tail. -/
def displayedTail {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i)) :
    LaterTailAtlas Tag F n b 0 where
  tree := displayedPacketTree F C γ scaleCoeff
  raw := displayedRaw F C γ scaleCoeff scaleRep
  raw_independent := by
    intro sign α _
    by_cases h0 : α.1.val = 0
    · rw [displayedRaw_of_root F C γ scaleCoeff scaleRep sign α h0]
      simpa [h0] using symmetricMonomial_independent C γ
    · by_cases hm : α.1.val = m
      · rw [displayedRaw_of_leaf F C γ scaleCoeff scaleRep sign α hm h0]
        exact ordinaryLifted_independent Tag k
          (displayedCoeff F C γ scaleCoeff scaleRep sign (castLeaf α hm))
          (fun l => (F.freeNode l).val) α.1.val
      · by_cases hagree : labelAgrees γ α
        · rw [displayedRaw_of_tail F C γ scaleCoeff scaleRep sign α h0 hm hagree]
          exact bandMonomial_independent C sign (labelBand α hm)
            (tailExponent γ (labelBand α hm))
            (tailExponent_earlier γ (labelBand α hm))
        · rw [displayedRaw_of_offPath F C γ scaleCoeff scaleRep sign α h0 hm hagree]
          exact taylorLifted_independent C sign (labelBand α hm) _
  earlier_zero := by
    intro _ _ _ j hj
    exact (Nat.not_lt_zero j.val hj).elim
  coefficient := fun sign ν => displayedCoeff F C γ scaleCoeff scaleRep sign ν
  terminal_identity := by
    intro sign ν r x _ _ _
    have hm0 : m ≠ 0 := by
      have hlt := C.firstBand.isLt
      omega
    have hlen : (PacketLabel.leaf m ν).1.val = m := rfl
    have hnot : (PacketLabel.leaf m ν).1.val ≠ 0 :=
      fun h => hm0 (hlen.symm.trans h)
    have hleaf : castLeaf (PacketLabel.leaf m ν) hlen = ν := by
      funext i
      simp only [castLeaf, PacketLabel.leaf]
      exact congrArg ν (Fin.ext rfl)
    rw [lifted_ordinary_value (displayedRaw_of_leaf F C γ scaleCoeff scaleRep sign
      (PacketLabel.leaf m ν) hlen hnot), hleaf]
    exact congrArg ((displayedCoeff F C γ scaleCoeff scaleRep sign ν).value)
      (funext fun j => ordinaryProjection_apply x j)
  absent_raw := by
    intro sign j α a _ ha r x _
    have hpos : (PacketLabel.child j α a).1.val ≠ 0 := by
      simp only [PacketLabel.child]
      exact Nat.succ_ne_zero j.val
    by_cases hlen : (PacketLabel.child j α a).1.val = m
    · have hcoeff : ((displayedPacketTree F C γ scaleCoeff).array sign).coeff
          (exponentOfCoordinates m (castLeaf (PacketLabel.child j α a) hlen)) = 0 := by
        refine (displayedPacketTree F C γ scaleCoeff).absent_leaf sign
          (castLeaf (PacketLabel.child j α a) hlen) j ?_
        rw [castLeaf_child j α a hlen, castLeaf_child_prefix j α a hlen]
        exact ha
      rw [lifted_ordinary_value (displayedRaw_of_leaf F C γ scaleCoeff scaleRep sign
        (PacketLabel.child j α a) hlen hpos)]
      exact ordinaryVanish_zero _ hcoeff (ordinaryProjection x)
    · have hnot_agree : ¬ labelAgrees γ (PacketLabel.child j α a) := by
        intro hagree
        have hα : α = PacketLabel.takePrefix γ j := by
          funext i
          have hi := hagree (Fin.castSucc i)
          simpa [PacketLabel.child, Fin.snoc_castSucc, PacketLabel.takePrefix] using hi
        have ha_eq : a = γ j := by
          have hj := hagree (Fin.last j.val)
          simpa [PacketLabel.child, Fin.snoc_last] using hj
        have hmem := onPath_mem_taylorChildren C γ sign j
        rw [← hα, ← ha_eq] at hmem
        exact ha hmem
      rw [value_of_raw_eq (displayedRaw_of_offPath F C γ scaleCoeff scaleRep sign
        (PacketLabel.child j α a) hpos hlen hnot_agree)]
      have hnil : labelTerms C γ sign (PacketLabel.child j α a).1.val
          (Nat.le_of_lt_succ (PacketLabel.child j α a).1.isLt) (PacketLabel.child j α a).2 = [] :=
        labelTerms_absent C γ sign j α ha
      exact taylorLifted_value_of_nil C sign (labelBand (PacketLabel.child j α a) hlen) hnil _ x

/-- The root raw function is the sign-symmetric current monomial. -/
theorem displayedTail_root {Tag : Type} (F : FlagSignature m k) (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    (sign : Bool) :
    (displayedTail F C γ scaleCoeff scaleRep).raw sign (PacketLabel.root m) =
      symmetricMonomial C γ := by
  unfold displayedTail
  exact displayedRaw_of_root F C γ scaleCoeff scaleRep sign (PacketLabel.root m) rfl

#print axioms displayedPacketTree
#print axioms displayedCoeff
#print axioms displayedSpec_of_root
#print axioms displayedSpec_of_leaf
#print axioms displayedSpec_of_tail
#print axioms displayedSpec_of_offPath
#print axioms displayedRaw
#print axioms displayedRaw_of_root
#print axioms displayedRaw_of_leaf
#print axioms displayedRaw_of_tail
#print axioms displayedRaw_of_offPath
#print axioms displayedTail
#print axioms displayedTail_root

end Hilbert16.ExponentialMonomial
