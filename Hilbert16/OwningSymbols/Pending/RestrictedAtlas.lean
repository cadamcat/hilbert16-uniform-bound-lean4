import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# The subtree of a background packet under a prefix

Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:141–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The identically zero lifted function, with every tag as a representative on
the whole independent space. -/
private def globalZero (T : Type) (d : ℕ) : LiftedFunction T d where
  Representative := T
  tag := id
  domain := fun _ => Set.univ
  domain_open := fun _ => isOpen_univ
  value := fun _ _ => 0
  smooth := fun _ => contDiffOn_const
  overlap := fun _ _ _ _ _ => rfl

/-- The prefix condition on an exponent vector: its first `p` coordinates are
`π`. -/
private def flagPrefix (p : Fin m) (π : Space p.val) (ν : Retest.FlagExponent m) : Prop :=
  ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩

/-- The prefix condition on a displayed exponent tuple. -/
private def spacePrefix (p : Fin m) (π : Space p.val) (ν : Space m) : Prop :=
  ∀ (j : Fin m) (hj : j.val < p.val), ν j = π ⟨j.val, hj⟩

private theorem spacePrefix_iff_flagPrefix {p : Fin m} {π : Space p.val} {ν : Space m} :
    flagPrefix p π (exponentOfCoordinates m ν) ↔ spacePrefix p π ν := by
  simp only [flagPrefix, spacePrefix, exponentCoordinates_ofCoordinates]

private theorem spacePrefix_iff_underPrefix_leaf {p : Fin m} {π : Space p.val} {ν : Space m} :
    UnderPrefix p π (PacketLabel.leaf m ν) ↔ spacePrefix p π ν := by
  constructor
  · rintro ⟨h, hα⟩ j hj
    exact hα ⟨j.val, hj⟩
  · intro H
    refine ⟨Nat.le_of_lt p.isLt, fun j => ?_⟩
    exact H ⟨j.val, lt_trans j.isLt p.isLt⟩ j.isLt

/-- The background array restricted to the exponents whose displayed
coordinates satisfy the prefix condition. -/
private def restrictedArray (Bg : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) :
    PairedArray m n b := by
  classical
  exact fun sign =>
    { coeff := fun ν => if flagPrefix p π ν then (Bg.tree.array sign).coeff ν else 0
      prefixLeftFinite := by
        refine Retest.PrefixLeftFinite.mono (Bg.tree.array sign).prefixLeftFinite ?_
        intro x hx
        simp only [Function.mem_support] at hx ⊢
        intro hzero
        apply hx
        by_cases hc : flagPrefix p π x
        · rw [ite_eq_left hc]; exact hzero
        · rw [ite_eq_right hc] }

/-- The coefficients of the restricted array, with the condition expanded. -/
private theorem restrictedArray_coeff (Bg : PacketAtlas Tag F n b) (p : Fin m)
    (π : Space p.val) (sign : Bool) (ν : Retest.FlagExponent m) :
    (restrictedArray Bg p π sign).coeff ν =
      if ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩ then
        (Bg.tree.array sign).coeff ν
      else 0 := by
  classical
  by_cases h : flagPrefix p π ν
  · have h' : ∀ (j : Fin m) (hj : j.val < p.val),
        exponentCoordinates m ν j = π ⟨j.val, hj⟩ := h
    rw [show (restrictedArray Bg p π sign).coeff ν = (Bg.tree.array sign).coeff ν from by
      simp only [restrictedArray, ite_eq_left h]]
    rw [ite_eq_left h']
  · have h' : ¬ ∀ (j : Fin m) (hj : j.val < p.val),
        exponentCoordinates m ν j = π ⟨j.val, hj⟩ := h
    rw [show (restrictedArray Bg p π sign).coeff ν = 0 from by
      simp only [restrictedArray, ite_eq_right h]]
    rw [ite_eq_right h']

/-- The background tree with its array restricted by the prefix condition. -/
private def restrictedTree (Bg : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) :
    PacketTree m n b where
  children := Bg.tree.children
  children_left_finite := Bg.tree.children_left_finite
  array := restrictedArray Bg p π
  absent_leaf := by
    intro sign ν j h
    rw [restrictedArray_coeff]
    by_cases hc : ∀ (j' : Fin m) (hj : j'.val < p.val),
        exponentCoordinates m (exponentOfCoordinates m ν) j' = π ⟨j'.val, hj⟩
    · rw [ite_eq_left hc]
      exact Bg.tree.absent_leaf sign ν j h
    · rw [ite_eq_right hc]

/-- The background raw under the prefix, the zero function elsewhere. -/
private def restrictedRaw (Bg : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    (sign : Bool) (α : PacketLabel m) : LiftedFunction Tag (n + k) := by
  classical
  exact if UnderPrefix p π α then Bg.raw sign α else globalZero Tag (n + k)

private theorem restrictedRaw_of_under {Bg : PacketAtlas Tag F n b} {p : Fin m}
    {π : Space p.val} {sign : Bool} {α : PacketLabel m} (h : UnderPrefix p π α) :
    restrictedRaw Bg p π sign α = Bg.raw sign α := by
  simp only [restrictedRaw, ite_eq_left h]

private theorem restrictedRaw_of_not_under {Bg : PacketAtlas Tag F n b} {p : Fin m}
    {π : Space p.val} {sign : Bool} {α : PacketLabel m} (h : ¬ UnderPrefix p π α) :
    restrictedRaw Bg p π sign α = globalZero Tag (n + k) := by
  simp only [restrictedRaw, ite_eq_right h]

/-- The background central at the root band, the zero function otherwise. -/
private def restrictedCentral (Bg : PacketAtlas Tag F n b) (p : Fin m) :
    LiftedFunction Tag (n + k) := by
  classical
  exact if p.val = 0 then Bg.central else globalZero Tag (n + k)

private theorem restrictedCentral_of_zero {Bg : PacketAtlas Tag F n b} {p : Fin m}
    (h : p.val = 0) : restrictedCentral Bg p = Bg.central := by
  simp only [restrictedCentral, ite_eq_left h]

private theorem restrictedCentral_of_ne_zero {Bg : PacketAtlas Tag F n b} {p : Fin m}
    (h : p.val ≠ 0) : restrictedCentral Bg p = globalZero Tag (n + k) := by
  simp only [restrictedCentral, ite_eq_right h]

/-- A zero ordinary coefficient germ on the whole ordinary space. -/
private def zeroOrdinaryCoefficient : OrdinaryCoefficient n b (0 : ComplexOrdinaryGerm b) where
  domain := Set.univ
  domain_open := isOpen_univ
  contains_germ := Set.mem_univ _
  value := fun _ => 0
  analytic := analyticOnNhd_const
  coefficient_germ := rfl

/-- The coefficient of a restricted exponent: the background coefficient under
the prefix, the zero coefficient elsewhere. -/
private def restrictedCoefficient (Bg : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val)
    (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b ((restrictedArray Bg p π sign).coeff (exponentOfCoordinates m ν)) := by
  classical
  by_cases h : flagPrefix p π (exponentOfCoordinates m ν)
  · refine
      { domain := (Bg.coefficient sign ν).domain
        domain_open := (Bg.coefficient sign ν).domain_open
        contains_germ := (Bg.coefficient sign ν).contains_germ
        value := (Bg.coefficient sign ν).value
        analytic := (Bg.coefficient sign ν).analytic
        coefficient_germ := ?_ }
    rw [show (restrictedArray Bg p π sign).coeff (exponentOfCoordinates m ν) =
        (Bg.tree.array sign).coeff (exponentOfCoordinates m ν) from by
      rw [restrictedArray_coeff]
      rw [ite_eq_left (show ∀ (j : Fin m) (hj : j.val < p.val),
          exponentCoordinates m (exponentOfCoordinates m ν) j = π ⟨j.val, hj⟩ from h)]]
    exact (Bg.coefficient sign ν).coefficient_germ
  · have hz : (restrictedArray Bg p π sign).coeff (exponentOfCoordinates m ν) = 0 := by
      rw [restrictedArray_coeff]
      rw [ite_eq_right (show ¬ ∀ (j : Fin m) (hj : j.val < p.val),
          exponentCoordinates m (exponentOfCoordinates m ν) j = π ⟨j.val, hj⟩ from h)]
    refine
      { domain := Set.univ
        domain_open := isOpen_univ
        contains_germ := Set.mem_univ _
        value := fun _ => 0
        analytic := analyticOnNhd_const
        coefficient_germ := ?_ }
    rw [hz]
    rfl

private theorem restrictedCoefficient_value_of_flagPrefix {Bg : PacketAtlas Tag F n b}
    {p : Fin m} {π : Space p.val} {sign : Bool} {ν : Space m}
    (h : flagPrefix p π (exponentOfCoordinates m ν)) :
    (restrictedCoefficient Bg p π sign ν).value = (Bg.coefficient sign ν).value := by
  classical
  simp only [restrictedCoefficient, dite_eq_left h]

private theorem restrictedCoefficient_value_of_not_flagPrefix {Bg : PacketAtlas Tag F n b}
    {p : Fin m} {π : Space p.val} {sign : Bool} {ν : Space m}
    (h : ¬ flagPrefix p π (exponentOfCoordinates m ν)) :
    (restrictedCoefficient Bg p π sign ν).value = fun _ => 0 := by
  classical
  simp only [restrictedCoefficient, dite_eq_right h]

private theorem restrictedCoefficient_domain_of_flagPrefix {Bg : PacketAtlas Tag F n b}
    {p : Fin m} {π : Space p.val} {sign : Bool} {ν : Space m}
    (h : flagPrefix p π (exponentOfCoordinates m ν)) :
    (restrictedCoefficient Bg p π sign ν).domain = (Bg.coefficient sign ν).domain := by
  classical
  simp only [restrictedCoefficient, dite_eq_left h]

private theorem restrictedCoefficient_domain_of_not_flagPrefix {Bg : PacketAtlas Tag F n b}
    {p : Fin m} {π : Space p.val} {sign : Bool} {ν : Space m}
    (h : ¬ flagPrefix p π (exponentOfCoordinates m ν)) :
    (restrictedCoefficient Bg p π sign ν).domain = Set.univ := by
  classical
  simp only [restrictedCoefficient, dite_eq_right h]

/-- The root label is under the prefix of a band of index zero. -/
private theorem underPrefix_root_of_zero {p : Fin m} {π : Space p.val} (h : p.val = 0) :
    UnderPrefix p π (PacketLabel.root m) := by
  refine ⟨by simp [PacketLabel.root, h], fun j => ?_⟩
  exact absurd j.isLt (by simp [h])

/-- A band of nonzero index has no root under its prefix. -/
private theorem not_underPrefix_root_of_ne_zero {p : Fin m} {π : Space p.val}
    (h : p.val ≠ 0) : ¬ UnderPrefix p π (PacketLabel.root m) := by
  intro hu
  obtain ⟨hle, _⟩ := hu
  exact h (Nat.le_zero.mp (by simpa [PacketLabel.root] using hle))

/-- The restricted atlas. -/
private def restrictedPacketAtlas (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val) :
    PacketAtlas Tag F n b where
  tree := restrictedTree (C.backgroundAtlas l) p π
  raw := restrictedRaw (C.backgroundAtlas l) p π
  raw_independent := by
    intro sign α
    by_cases h : UnderPrefix p π α
    · rw [restrictedRaw_of_under h]
      exact (C.backgroundAtlas l).raw_independent sign α
    · rw [restrictedRaw_of_not_under h]
      exact fun r x y _ _ _ _ => rfl
  central := restrictedCentral (C.backgroundAtlas l) p
  central_holomorphic := by
    by_cases h : p.val = 0
    · rw [restrictedCentral_of_zero h]
      exact fun r => (C.backgroundAtlas l).central_holomorphic r
    · rw [restrictedCentral_of_ne_zero h]
      exact fun r => analyticOnNhd_const
  root_coverage := by
    intro sign
    by_cases h : p.val = 0
    · rw [restrictedRaw_of_under (Bg := C.backgroundAtlas l) (underPrefix_root_of_zero h),
        restrictedCentral_of_zero h]
      intro r x hx
      exact (C.backgroundAtlas l).root_coverage sign r x hx
    · rw [restrictedRaw_of_not_under (Bg := C.backgroundAtlas l)
          (not_underPrefix_root_of_ne_zero h),
        restrictedCentral_of_ne_zero h]
      intro r x hx
      exact ⟨⟨r, Set.mem_univ x, rfl⟩⟩
  root_identity := by
    intro sign
    by_cases h : p.val = 0
    · rw [restrictedRaw_of_under (Bg := C.backgroundAtlas l) (underPrefix_root_of_zero h),
        restrictedCentral_of_zero h]
      intro lift x r s
      exact (C.backgroundAtlas l).root_identity sign lift x r s
    · rw [restrictedRaw_of_not_under (Bg := C.backgroundAtlas l)
          (not_underPrefix_root_of_ne_zero h),
        restrictedCentral_of_ne_zero h]
      intro lift x r s
      rfl
  coefficient := restrictedCoefficient (C.backgroundAtlas l) p π
  terminal_identity := by
    intro sign ν
    by_cases h : UnderPrefix p π (PacketLabel.leaf m ν)
    · have hf : flagPrefix p π (exponentOfCoordinates m ν) :=
        spacePrefix_iff_flagPrefix.mpr (spacePrefix_iff_underPrefix_leaf.mp h)
      rw [restrictedRaw_of_under (Bg := C.backgroundAtlas l) h,
        restrictedCoefficient_value_of_flagPrefix (Bg := C.backgroundAtlas l) hf,
        restrictedCoefficient_domain_of_flagPrefix (Bg := C.backgroundAtlas l) hf]
      intro r x hx hx'
      exact (C.backgroundAtlas l).terminal_identity sign ν r x hx hx'
    · have hf : ¬ flagPrefix p π (exponentOfCoordinates m ν) := fun hf =>
        h (spacePrefix_iff_underPrefix_leaf.mpr (spacePrefix_iff_flagPrefix.mp hf))
      rw [restrictedRaw_of_not_under (Bg := C.backgroundAtlas l) h,
        restrictedCoefficient_value_of_not_flagPrefix (Bg := C.backgroundAtlas l) hf,
        restrictedCoefficient_domain_of_not_flagPrefix (Bg := C.backgroundAtlas l) hf]
      intro r x hx hx'
      rfl
  absent_raw := by
    intro sign j α a ha
    by_cases h : UnderPrefix p π (PacketLabel.child j α a)
    · rw [restrictedRaw_of_under (Bg := C.backgroundAtlas l) h]
      intro r x hx
      exact (C.backgroundAtlas l).absent_raw sign j α a ha r x hx
    · rw [restrictedRaw_of_not_under (Bg := C.backgroundAtlas l) h]
      intro r x hx
      rfl

/- Proof sketch. Tree: the children of the background tree, the array restricted
by the prefix condition (a `Retest.CoefficientArray`; `prefixLeftFinite` by `mono`
from the background array), `absent_leaf` from the background tree's. Raws:
`if UnderPrefix p π α then (C.backgroundAtlas l).raw sign α else` the global zero
function (representatives `Tag`, domain `univ`, value `0`). Central: the background
central when `p.val = 0` (then the root label is under the prefix), otherwise the
global zero function, whose representatives cover the zero root raw with the same
tags. Coefficients: the background coefficients under the prefix, zero ordinary
coefficients otherwise (`constOrdinaryCoefficient`-style, rewritten along the `if`).
`terminal_identity`, `absent_raw`, `raw_independent`: the background atlas's under
the prefix (a leaf `⟨m, ν⟩` is under the prefix exactly when the coordinates of `ν`
satisfy the prefix condition), `0 = 0` otherwise. -/
/-- The background atlas restricted under a prefix: background raws under it,
global zero functions elsewhere, the same children and the restricted array.
Source: 03-separation.tex:62–76,238–253. -/
theorem restrictedAtlas_exists (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val) :
    ∃ V : PacketAtlas Tag F n b,
      (∀ sign α, UnderPrefix p π α → V.raw sign α = (C.backgroundAtlas l).raw sign α) ∧
      (∀ sign α, ¬ UnderPrefix p π α →
        (∀ t : Tag, ∃ r : (V.raw sign α).Representative,
          (V.raw sign α).tag r = t ∧ (V.raw sign α).domain r = Set.univ) ∧
        ∀ r x, (V.raw sign α).value r x = 0) ∧
      V.tree.children = (C.backgroundAtlas l).tree.children ∧
      (∀ sign ν, (V.tree.array sign).coeff ν =
        if ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩ then
          ((C.backgroundAtlas l).tree.array sign).coeff ν
        else 0) ∧
      ∀ sign α, ¬ UnderPrefix p π α →
        ∀ r : (V.raw sign α).Representative, (V.raw sign α).domain r = Set.univ := by
  refine ⟨restrictedPacketAtlas C l p π, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign α h
    exact restrictedRaw_of_under h
  · intro sign α h
    have hr : (restrictedPacketAtlas C l p π).raw sign α = globalZero Tag (n + k) :=
      restrictedRaw_of_not_under (Bg := C.backgroundAtlas l) h
    rw [hr]
    exact ⟨fun t => ⟨t, rfl, rfl⟩, fun r x => rfl⟩
  · rfl
  · intro sign ν
    exact restrictedArray_coeff (C.backgroundAtlas l) p π sign ν
  · intro sign α h
    have raw : (restrictedPacketAtlas C l p π).raw sign α = globalZero Tag (n + k) :=
      restrictedRaw_of_not_under (Bg := C.backgroundAtlas l) h
    rw [raw]
    exact fun _ => rfl

end Hilbert16.OwningSymbols
