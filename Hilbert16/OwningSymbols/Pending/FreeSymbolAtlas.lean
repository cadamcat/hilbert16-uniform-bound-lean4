import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.PacketCalculus.FreeOwningDerivatives
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Existence of free-node symbol atlases

Source: 04-calculus.tex:356–363.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. Put `c := freeSymbolValue slot l` and work classically.
* Tree: children `fun _ _ _ => {0}` (finite, so left finite); array of every
  sign with `coeff ν := if ν = 0 then ComplexOrdinaryGerm.ofFun (fun _ => c)
  analyticAt_const else 0` (support `{0}`, so prefix left finite);
  `absent_leaf`: `ν j ≠ 0` forces `exponentOfCoordinates m ν ≠ 0`.
* Raws: `raw sign α := if α = ⟨i.castSucc, 0⟩ then owningDerivativeFunction C sign i slot
  else` the constant lifted function with `Representative := Tag`, `tag := id`,
  domain `univ` and value `if α.2 = 0 then c else 0` (smooth: `contDiffOn_const`).
  Central: the constant `c` in the same form (analytic).
* `free_owningDerivativeValue l` (after `hl ▸`) gives value `c` of the root
  representative on its room, hence `raw_independent`, `root_coverage`,
  `root_identity` (also when `i = firstBand`, where `⟨i.castSucc, 0⟩` is the root).
* Leaves are never `⟨i.castSucc, 0⟩` (`i.castSucc ≠ Fin.last m`); their
  coefficient is `OrdinaryCoefficient` with domain `univ` and the constant value.
  `absent_raw`: a child `a ≠ 0` has prefix `Fin.snoc α a ≠ 0`, so value `0`. -/

/-- The constant lifted function of value `c`: every tag is a representative,
with the whole independent space as its domain. -/
private def freeConstantLifted (Tag : Type) (d : ℕ) (c : ℂ) : LiftedFunction Tag d where
  Representative := Tag
  tag := id
  domain := fun _ => Set.univ
  domain_open := fun _ => isOpen_univ
  value := fun _ _ => c
  smooth := fun _ => contDiffOn_const
  overlap := fun _ _ _ _ _ => rfl

/-- The value of a lifted function that has been identified with the constant
one. -/
private theorem freeConstantLifted_value {Tag : Type} {d : ℕ} {v : ℂ}
    {g : LiftedFunction Tag d} (hg : g = freeConstantLifted Tag d v)
    (r : g.Representative) (x : ComplexSpace d) : g.value r x = v := by
  subst hg
  rfl

private theorem freeConstantLifted_domain {Tag : Type} {d : ℕ} {v : ℂ}
    {g : LiftedFunction Tag d} (hg : g = freeConstantLifted Tag d v)
    (r : g.Representative) : g.domain r = Set.univ := by
  subst hg
  rfl

/-- The formal coefficient array with the single germ `c` at the zero
exponent. -/
private def freeConstantArray (m n : ℕ) (b : Space n) (c : ℂ) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm b) := by
  classical
  exact {
    coeff := fun ν =>
      if ν = 0 then ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const else 0
    prefixLeftFinite := by
      apply Retest.PrefixLeftFinite.of_finite
      refine (Set.finite_singleton (0 : Retest.FlagExponent m)).subset ?_
      intro ν hν
      change ν = 0
      by_contra hn
      change (if ν = 0 then
        ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const
        else (0 : ComplexOrdinaryGerm b)) ≠ 0 at hν
      exact hν (by simp only [hn, ite_false]) }

/-- The constant `c` represents the coefficient of the zero exponent; every
other coefficient is the zero germ. -/
private def freeConstantCoefficient {m n : ℕ} {b : Space n} (c : ℂ)
    (ν : Retest.FlagExponent m) :
    OrdinaryCoefficient n b ((freeConstantArray m n b c).coeff ν) := by
  classical
  have hcoeff : (freeConstantArray m n b c).coeff ν =
      (if ν = 0 then ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const
        else (0 : ComplexOrdinaryGerm b)) := rfl
  rw [hcoeff]
  exact {
    domain := Set.univ
    domain_open := isOpen_univ
    contains_germ := Set.mem_univ _
    value := fun _ => if ν = 0 then c else 0
    analytic := analyticOnNhd_const
    coefficient_germ := by
      by_cases hν : ν = 0 <;> simp only [hν, ite_true, ite_false] <;> rfl }

/-- The raw functions of the free-node atlas: the actual owning derivative at
the owning label and constants everywhere else. -/
private def freeRaw {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (i : Fin m) (slot : ComplexDerivativeSlot (n + k)) (c : ℂ) :
    Bool → PacketLabel m → LiftedFunction Tag (n + k) := by
  classical
  exact fun sign α =>
    if α = (⟨i.castSucc, 0⟩ : PacketLabel m) then
      owningDerivativeFunction C sign i slot
    else freeConstantLifted Tag (n + k) (if α.2 = 0 then c else 0)

private theorem freeRaw_root {C : PacketCore Tag F n b} {i : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} {c : ℂ} (sign : Bool) :
    freeRaw C i slot c sign (⟨i.castSucc, 0⟩ : PacketLabel m) =
      owningDerivativeFunction C sign i slot := by
  simp only [freeRaw, ite_true]

private theorem freeRaw_other {C : PacketCore Tag F n b} {i : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} {c : ℂ} {sign : Bool} {α : PacketLabel m}
    (hα : α ≠ (⟨i.castSucc, 0⟩ : PacketLabel m)) :
    freeRaw C i slot c sign α =
      freeConstantLifted Tag (n + k) (if α.2 = 0 then c else 0) := by
  simp only [freeRaw, hα, ite_false]

/-- The owning derivative of a free node is constant on each room, hence
independent of the coordinates not yet retained. -/
private theorem freeNode_independent {C : PacketCore Tag F n b}
    {slot : ComplexDerivativeSlot (n + k)} (l : Fin k) (sign : Bool) :
    (owningDerivativeFunction C sign (F.freeNode l) slot).IndependentBefore
      (fun j => (F.freeNode j).val) (F.freeNode l).val := by
  intro r x y hx hy _ _
  change owningDerivativeValue r slot x = owningDerivativeValue r slot y
  rw [free_owningDerivativeValue l r slot x hx, free_owningDerivativeValue l r slot y hy]

/-- The owning label's raw value is the free symbol value. -/
private theorem owningDerivative_value {C : PacketCore Tag F n b}
    {slot : ComplexDerivativeSlot (n + k)} {l : Fin k} {sign : Bool}
    {g : LiftedFunction Tag (n + k)}
    (hg : g = owningDerivativeFunction C sign (F.freeNode l) slot)
    (r : g.Representative) (x : ComplexSpace (n + k)) (hx : x ∈ g.domain r) :
    g.value r x = freeSymbolValue slot l := by
  subst hg
  exact free_owningDerivativeValue l r slot x hx

private theorem freeExponentCoordinates_zero (m : ℕ) :
    exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
  simpa only [exponentOfCoordinates_zero] using
    exponentCoordinates_ofCoordinates m (0 : Space m)

private theorem freeExponent_zero_iff {m : ℕ} (ν : Space m) :
    exponentOfCoordinates m ν = 0 ↔ ν = 0 := by
  constructor
  · intro h
    have hcoords := congrArg (exponentCoordinates m) h
    simpa only [exponentCoordinates_ofCoordinates, freeExponentCoordinates_zero] using hcoords
  · rintro rfl
    exact exponentOfCoordinates_zero m

/-- A leaf label is never the owning label. -/
private theorem leaf_ne_owning {F : FlagSignature m k} (l : Fin k) (ν : Space m) :
    PacketLabel.leaf m ν ≠ (⟨(F.freeNode l).castSucc, 0⟩ : PacketLabel m) := by
  intro h
  have hval := congrArg (fun α : PacketLabel m => α.1.val) h
  simp only [PacketLabel.leaf] at hval
  have hlast : (Fin.last m).val = m := rfl
  have hcast : ((F.freeNode l).castSucc).val = (F.freeNode l).val := rfl
  rw [hlast, hcast] at hval
  have := (F.freeNode l).isLt
  omega

/-- A child label with nonzero last exponent is never the owning label. -/
private theorem child_ne_owning {F : FlagSignature m k} (l : Fin k) {j : Fin m}
    {α : Space j.val} {a : ℝ} (ha : a ≠ 0) :
    PacketLabel.child j α a ≠ (⟨(F.freeNode l).castSucc, 0⟩ : PacketLabel m) := by
  intro h
  obtain ⟨hfst, hsnd⟩ := Sigma.ext_iff.mp h
  have hval : j.val + 1 = (F.freeNode l).val := by
    have hv := congrArg Fin.val hfst
    simp only [PacketLabel.child] at hv
    have hcast : ((F.freeNode l).castSucc).val = (F.freeNode l).val := rfl
    rwa [hcast] at hv
  have hsnoc : ((Fin.snoc α a : Space (j.val + 1)) ≍ (0 : Space (F.freeNode l).val)) := by
    simpa only [PacketLabel.child] using hsnd
  have hpt : ∀ i : Fin (j.val + 1), (Fin.snoc α a : Space (j.val + 1)) i = 0 := by
    intro i
    simpa using (Fin.heq_fun_iff hval).mp hsnoc i
  have hlast : (Fin.snoc α a : Space (j.val + 1)) (Fin.last j.val) = a := by
    simp only [Fin.snoc_last]
  exact ha (by rw [← hlast]; exact hpt (Fin.last j.val))

/-- Every free-node symbol has a tail atlas. Source: 04-calculus.tex:356–363. -/
theorem freeSymbolAtlas_exists (C : PacketCore Tag F n b) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i) :
    Nonempty (FreeSymbolAtlas C i slot (freeSymbolValue slot l)) := by
  classical
  subst hl
  let c : ℂ := freeSymbolValue slot l
  let V : PacketAtlas Tag F n b := {
    tree := {
      children := fun _ _ _ => {0}
      children_left_finite := fun _ _ _ _ =>
        (Set.finite_singleton (0 : ℝ)).subset Set.inter_subset_left
      array := fun _ => freeConstantArray m n b c
      absent_leaf := by
        intro sign ν j hnot
        have hν : ν ≠ 0 := by
          intro h
          apply hnot
          simp only [h, Pi.zero_apply, Set.mem_singleton_iff]
        change (if exponentOfCoordinates m ν = 0 then
          ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const
          else (0 : ComplexOrdinaryGerm b)) = 0
        rw [ite_eq_right_iff]
        intro h
        exact (hν ((freeExponent_zero_iff ν).mp h)).elim
    }
    raw := freeRaw C (F.freeNode l) slot c
    raw_independent := by
      intro sign α
      by_cases hα : α = (⟨(F.freeNode l).castSucc, 0⟩ : PacketLabel m)
      · rw [hα, freeRaw_root (C := C) (i := F.freeNode l) (slot := slot) (c := c) sign]
        exact freeNode_independent l sign
      · rw [freeRaw_other (C := C) (i := F.freeNode l) (slot := slot) (c := c)
          (sign := sign) (α := α) hα]
        intro r x y _ _ _ _
        rfl
    central := freeConstantLifted Tag (n + k) c
    central_holomorphic := fun _ => analyticOnNhd_const
    root_coverage := by
      intro sign r x _
      exact ⟨⟨(freeRaw C (F.freeNode l) slot c sign (PacketLabel.root m)).tag r,
        Set.mem_univ _, rfl⟩⟩
    root_identity := by
      intro sign lift x r s
      have hs : s.value = c := rfl
      rw [hs]
      by_cases hroot : PacketLabel.root m = (⟨(F.freeNode l).castSucc, 0⟩ : PacketLabel m)
      · have hfun : freeRaw C (F.freeNode l) slot c sign (PacketLabel.root m) =
            owningDerivativeFunction C sign (F.freeNode l) slot := by
          rw [hroot]
          exact freeRaw_root sign
        show (freeRaw C (F.freeNode l) slot c sign (PacketLabel.root m)).value
          r.representative x = c
        exact owningDerivative_value hfun r.representative x r.contains
      · have hfun : freeRaw C (F.freeNode l) slot c sign (PacketLabel.root m) =
            freeConstantLifted Tag (n + k) (if (PacketLabel.root m).2 = 0 then c else 0) :=
          freeRaw_other (c := c) hroot
        show (freeRaw C (F.freeNode l) slot c sign (PacketLabel.root m)).value
          r.representative x = c
        rw [freeConstantLifted_value hfun r.representative x]
        have hz : (PacketLabel.root m).2 = 0 := by
          funext i
          exact i.elim0
        rw [ite_eq_left hz]
    coefficient := fun sign ν => freeConstantCoefficient (m := m) c (exponentOfCoordinates m ν)
    terminal_identity := by
      intro sign ν r x hleaf hcoef
      have hne := leaf_ne_owning (F := F) l ν
      have hfun : freeRaw C (F.freeNode l) slot c sign (PacketLabel.leaf m ν) =
          freeConstantLifted Tag (n + k) (if (PacketLabel.leaf m ν).2 = 0 then c else 0) :=
        freeRaw_other (C := C) (i := F.freeNode l) (slot := slot) (c := c)
          (sign := sign) (α := PacketLabel.leaf m ν) hne
      show (freeRaw C (F.freeNode l) slot c sign (PacketLabel.leaf m ν)).value r x =
        (if exponentOfCoordinates m ν = 0 then c else 0)
      rw [freeConstantLifted_value hfun r x]
      by_cases hν : exponentOfCoordinates m ν = 0
      · rw [ite_eq_left (show (PacketLabel.leaf m ν).2 = 0 from (freeExponent_zero_iff ν).mp hν),
          ite_eq_left hν]
      · rw [ite_eq_right (show ¬ ((PacketLabel.leaf m ν).2 = 0) from
            fun h => hν ((freeExponent_zero_iff ν).mpr h)), ite_eq_right hν]
    absent_raw := by
      intro sign j α a ha r x hx
      have ha0 : a ≠ 0 := by simpa only [Set.mem_singleton_iff] using ha
      have hne := child_ne_owning (F := F) (l := l) (j := j) (α := α) (a := a) ha0
      have hsnoc : (PacketLabel.child j α a).2 ≠ 0 := by
        intro h
        have hlast : (Fin.snoc α a : Space (j.val + 1)) (Fin.last j.val) = a := by
          simp only [Fin.snoc_last]
        exact ha0 (by rw [← hlast]; exact congrFun h (Fin.last j.val))
      have hfun : freeRaw C (F.freeNode l) slot c sign (PacketLabel.child j α a) =
          freeConstantLifted Tag (n + k)
            (if (PacketLabel.child j α a).2 = 0 then c else 0) :=
        freeRaw_other (C := C) (i := F.freeNode l) (slot := slot) (c := c)
          (sign := sign) (α := PacketLabel.child j α a) hne
      show (freeRaw C (F.freeNode l) slot c sign (PacketLabel.child j α a)).value r x = 0
      rw [freeConstantLifted_value hfun r x]
      exact ite_eq_right hsnoc
  }
  refine ⟨{
    atlas := V
    root := fun sign => freeRaw_root sign
    children := fun sign j α => rfl
    array_support := by
      intro sign ν hν
      by_contra h
      apply hν
      change (if ν = 0 then
        ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) analyticAt_const
        else (0 : ComplexOrdinaryGerm b)) = 0
      rw [ite_eq_right h]
    other_cover := by
      intro sign α hα t
      change ∃ r : (freeRaw C (F.freeNode l) slot c sign α).Representative,
        (freeRaw C (F.freeNode l) slot c sign α).tag r = t ∧
        (freeRaw C (F.freeNode l) slot c sign α).domain r = Set.univ
      rw [freeRaw_other (C := C) (i := F.freeNode l) (slot := slot) (c := c)
        (sign := sign) (α := α) hα]
      exact ⟨t, rfl, rfl⟩
    other_value := by
      intro sign α hα r x
      show (freeRaw C (F.freeNode l) slot c sign α).value r x = (if α.2 = 0 then c else 0)
      exact freeConstantLifted_value (freeRaw_other (C := C) (i := F.freeNode l)
        (slot := slot) (c := c) (sign := sign) (α := α) hα) r x
    other_domain := by
      intro sign α hα r
      exact freeConstantLifted_domain (freeRaw_other (C := C) (i := F.freeNode l)
        (slot := slot) (c := c) (sign := sign) (α := α) hα) r }⟩

end Hilbert16.OwningSymbols
