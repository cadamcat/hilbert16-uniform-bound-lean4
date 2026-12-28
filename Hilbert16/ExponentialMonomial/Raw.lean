import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Formal
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LateralMonomial
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Raw functions of the leading exponential monomial

The root is the actual first-band monomial. Each proper on-path prefix is
the own-band tail with earlier exponents set to zero, and every other label
is a constant. Constants do not depend on discarded free coordinates.
Source: 04-calculus.tex:95–109,315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Classical
open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A constant raw function on the whole independent space. -/
def constantLifted (Tag : Type) (d : ℕ) (c : ℂ) : LiftedFunction Tag d where
  Representative := Tag
  tag := id
  domain := fun _ => Set.univ
  domain_open := fun _ => isOpen_univ
  value := fun _ _ => c
  smooth := fun _ => contDiffOn_const
  overlap := fun _ _ _ _ _ => rfl

theorem constantLifted_independent (Tag : Type) (d k : ℕ) (c : ℂ)
    (node : Fin k → ℕ) (depth : ℕ) :
    (constantLifted Tag (d + k) c).IndependentBefore node depth :=
  fun _ _ _ _ _ _ _ => rfl

/-- Read a full-length label as an exponent tuple. -/
def castLeaf (α : PacketLabel m) (h : α.1.val = m) : Space m :=
  fun i => α.2 (Fin.cast h.symm i)

/-- The exponent with coordinates before `j` cleared. -/
def tailExponent (γ : Space m) (j : Fin m) : Space m :=
  fun i => if i < j then 0 else γ i

theorem tailExponent_earlier (γ : Space m) (j : Fin m) :
    ∀ i, i < j → tailExponent γ j i = 0 := by
  intro i hi
  simp [tailExponent, hi]

theorem tailExponent_root (γ : Space m) (j : Fin m) (hj : j.val = 0) :
    tailExponent γ j = γ := by
  funext i
  have hlt : ¬ i < j := by
    intro hi
    have hval : i.val < j.val := (Fin.lt_def).mp hi
    rw [hj] at hval
    exact Nat.not_lt_zero _ hval
  simp [tailExponent, hlt]

/-- A length strictly between the root and the leaf determines a band. -/
def labelBand (α : PacketLabel m) (hm : α.1.val ≠ m) : Fin m :=
  ⟨α.1.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ α.1.isLt) hm⟩

theorem labelBand_val (α : PacketLabel m) (hm : α.1.val ≠ m) :
    (labelBand α hm).val = α.1.val := rfl

/-- The whole label reproduces the displayed monomial. A packet label has
length at most `m`, so each coordinate index lands in `Fin m`. -/
def labelAgrees (γ : Space m) (α : PacketLabel m) : Prop :=
  ∀ i : Fin α.1.val,
    α.2 i = γ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ α.1.isLt)⟩

theorem labelAgrees_band (γ : Space m) (α : PacketLabel m) (hm : α.1.val ≠ m)
    (h : labelAgrees γ α) : onExponentPath γ (labelBand α hm) α.2 := by
  intro i
  have hi : i.val < α.1.val := by simpa [labelBand] using i.isLt
  have harg : (⟨i.val, hi⟩ : Fin α.1.val) = i := Fin.ext rfl
  have hcoord := h ⟨i.val, hi⟩
  have hfin :
      (⟨i.val, Nat.lt_of_lt_of_le hi (Nat.le_of_lt_succ α.1.isLt)⟩ : Fin m) =
        ⟨i.val, Nat.lt_trans i.isLt (labelBand α hm).isLt⟩ := by
    apply Fin.ext
    rfl
  simpa [labelBand, harg, hfin] using hcoord

/-- Classification of one raw label. The root is separated before the leaf
because a packet always has a first band, so the two lengths differ. -/
inductive RawSpec (m : ℕ) where
  | root
  | constant (c : ℂ)
  | tail (j : Fin m)

def rawSpec (γ : Space m) (α : PacketLabel m) : RawSpec m :=
  if α.1.val = 0 then .root
  else if h : α.1.val = m then
    .constant (if castLeaf α h = γ then 1 else 0)
  else if labelAgrees γ α then
    .tail (labelBand α h)
  else
    .constant 0

def monomialRaw (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool)
    (α : PacketLabel m) : LiftedFunction Tag (n + k) :=
  match rawSpec γ α with
  | .root => currentMonomial C γ
  | .constant c => constantLifted Tag (n + k) c
  | .tail j => bandMonomial C sign j (tailExponent γ j)

theorem currentMonomial_independent (C : PacketCore Tag F n b) (γ : Space m) :
    (currentMonomial C γ).IndependentBefore (fun l => (F.freeNode l).val) 0 := by
  have hzero : ∀ i, i < C.firstBand → γ i = 0 := by
    intro i hi
    have hval : i.val < C.firstBand.val := (Fin.lt_def).mp hi
    rw [C.firstBand_zero] at hval
    exact (Nat.not_lt_zero _ hval).elim
  have h := bandMonomial_independent C true C.firstBand γ hzero
  rw [bandMonomial_first, C.firstBand_zero] at h
  exact h

theorem monomialRaw_independent (C : PacketCore Tag F n b) (γ : Space m)
    (sign : Bool) (α : PacketLabel m) :
    (monomialRaw C γ sign α).IndependentBefore
      (fun l => (F.freeNode l).val) α.1.val := by
  unfold monomialRaw
  cases hspec : rawSpec γ α with
  | root =>
      have hlen : α.1.val = 0 := by
        by_cases h0 : α.1.val = 0
        · exact h0
        · exfalso
          by_cases hm : α.1.val = m
          · simp [rawSpec, hm] at hspec
            exact h0 (hm.trans hspec)
          · by_cases hagree : labelAgrees γ α
            · simp [rawSpec, h0, hm, hagree] at hspec
            · simp [rawSpec, h0, hm, hagree] at hspec
      simpa [hspec, hlen] using currentMonomial_independent C γ
  | constant c =>
      simpa [hspec] using constantLifted_independent Tag n k c
        (fun l => (F.freeNode l).val) α.1.val
  | tail j =>
      have htail := bandMonomial_independent C sign j (tailExponent γ j)
        (tailExponent_earlier γ j)
      have hlen : α.1.val = j.val := by
        by_cases h0 : α.1.val = 0
        · simp [rawSpec, h0] at hspec
        · by_cases hm : α.1.val = m
          · exfalso
            have hm0 : m ≠ 0 := by
              rintro rfl
              exact h0 hm
            simp [rawSpec, h0, hm, hm0] at hspec
          · by_cases hagree : labelAgrees γ α
            · have htailSpec : rawSpec γ α = .tail (labelBand α hm) := by
                simp [rawSpec, h0, hm, hagree]
              rw [htailSpec] at hspec
              injection hspec with hj
              simpa [labelBand] using congrArg Fin.val hj
            · simp [rawSpec, h0, hm, hagree] at hspec
      simpa [hspec, hlen] using htail

theorem rawSpec_root (γ : Space m) : rawSpec γ (PacketLabel.root m) = .root := by
  simp [rawSpec, PacketLabel.root]

theorem monomialRaw_root (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) :
    monomialRaw C γ sign (PacketLabel.root m) = currentMonomial C γ := by
  simp [monomialRaw, rawSpec_root]

theorem castLeaf_leaf (ν : Space m) :
    castLeaf (PacketLabel.leaf m ν) rfl = ν := by
  funext i
  simp [castLeaf, PacketLabel.leaf]

theorem rawSpec_leaf (γ ν : Space m) (hm : m ≠ 0) :
    rawSpec γ (PacketLabel.leaf m ν) = .constant (if ν = γ then 1 else 0) := by
  have hval : (PacketLabel.leaf m ν).1.val = m := rfl
  have hne : (PacketLabel.leaf m ν).1.val ≠ 0 := fun h => hm (hval.symm.trans h)
  rw [rawSpec, if_neg hne, dif_pos hval]
  simp [castLeaf_leaf]

theorem monomialRaw_leaf (C : PacketCore Tag F n b) (γ ν : Space m) (sign : Bool)
    (hm : m ≠ 0) :
    monomialRaw C γ sign (PacketLabel.leaf m ν) =
      constantLifted Tag (n + k) (if ν = γ then 1 else 0) := by
  simp [monomialRaw, rawSpec_leaf γ ν hm]

/-- A coordinate of `Fin.snoc` before the last entry is the prefix coordinate. -/
theorem child_coord_castSucc (j : Fin m) (α : Space j.val) (a : ℝ) (i : Fin j.val) :
    (PacketLabel.child j α a).2 (Fin.castSucc i) = α i := by
  simp [PacketLabel.child, Fin.snoc_castSucc]

/-- The last coordinate of a child label is the new child exponent. -/
theorem child_coord_last (j : Fin m) (α : Space j.val) (a : ℝ) :
    (PacketLabel.child j α a).2 (Fin.last j.val) = a := by
  simp [PacketLabel.child, Fin.snoc_last]

theorem exponent_eq_iff (γ ν : Space m) :
    exponentOfCoordinates m ν = exponentOfCoordinates m γ ↔ ν = γ :=
  (exponentCoordinateEquiv m).injective.eq_iff

/-- The leaf germ is the ordinary unit at `γ` and zero elsewhere. -/
def leadingCoefficient (γ ν : Space m) (sign : Bool) :
    OrdinaryCoefficient n b (((leadingArray (b := b) γ) sign).coeff
      (exponentOfCoordinates m ν)) where
  domain := Set.univ
  domain_open := isOpen_univ
  contains_germ := Set.mem_univ _
  value := fun _ => if ν = γ then 1 else 0
  analytic := analyticOnNhd_const
  coefficient_germ := by
    classical
    simp only [leadingArray_coeff (b := b), exponent_eq_iff]
    by_cases hν : ν = γ <;> simp only [hν, ite_true, ite_false] <;> rfl

end Hilbert16.ExponentialMonomial
