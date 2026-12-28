import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Pending.BandAtlas
import Hilbert16.PacketCalculus.RawProductCoefficients
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-! # Coefficient arrays of one owning child

The coefficient arrays of an old packet tree are read at one owning exponent,
differentiated in the independent unknowns, and restored at that exponent.
These are finite operations on the arrays alone.
Source: `04-calculus.tex:78–93,356–402,1018–1049`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Classical Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {m : ℕ}

/-- The exponent coordinate reads commute with addition of arbitrary
formal exponents, including negative translations. -/
theorem exponentCoordinates_add_exact (v w : FlagExponent m) :
    exponentCoordinates m (v+w) = exponentCoordinates m v + exponentCoordinates m w := by
  have eq := PacketCalculus.exponentOfCoordinates_add (exponentCoordinates m v) (exponentCoordinates m w)
  rw [exponentOfCoordinates_coordinates,exponentOfCoordinates_coordinates] at eq
  rw [← eq,exponentCoordinates_ofCoordinates]

end Hilbert16.OwningSymbols

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest

section Scalars

variable {n : ℕ}

/-- The constant ordinary germ of the scalar multiplier. -/
def tailScalarGerm (b : Space n) (c : ℂ) : ComplexOrdinaryGerm b :=
  ComplexOrdinaryGerm.ofFun (fun _ => c) analyticAt_const

/-- The constant complex scalar as an ordinary analytic germ. -/
def tailScalarGermHom {d : ℕ} (a : Space d) : ℂ →+* ComplexOrdinaryGerm a where
  toFun := tailScalarGerm a
  map_one' := by apply Subtype.ext; rfl
  map_mul' _ _ := by apply Subtype.ext; rfl
  map_zero' := by apply Subtype.ext; rfl
  map_add' _ _ := by apply Subtype.ext; rfl

end Scalars

section Slices

/-- Retain all formal coefficients satisfying a given exponent predicate. -/
def selectSeries {m : ℕ} {R : Type*} [Zero R] (test : Retest.FlagExponent m → Prop)
    (X : HahnSeries (Retest.FlagExponent m) R) : HahnSeries (Retest.FlagExponent m) R where
  coeff ν := if test ν then X.coeff ν else 0
  isPWO_support' := X.isPWO_support.mono (by
    intro ν h
    by_contra hn
    have hz : X.coeff ν = 0 := by
      by_contra hnz
      exact hn hnz
    exact h (by change (if test ν then X.coeff ν else 0) = 0; simp [hz]))

variable {m : ℕ} {R : Type*} [CommRing R]

/-- Extract the coefficient at the stated owning exponent, reset it to
zero, and retain every later coordinate. -/
def owningSlice (j : Fin m) (a : ℝ) (X : HahnSeries (Retest.FlagExponent m) R) :
    HahnSeries (Retest.FlagExponent m) R :=
  selectSeries (fun ν => ∀ l : Fin m, l.val ≤ j.val → exponentCoordinates m ν l = 0)
    (HahnSeries.single (-exponentOfCoordinates m (Pi.single j a)) 1 * X)

/-- The selected coefficient of an owning slice is precisely the full
old coefficient with the extracted coordinate restored. -/
theorem owningSlice_coeff (j : Fin m) (a : ℝ) (X : HahnSeries (Retest.FlagExponent m) R)
    (ν : Retest.FlagExponent m) : (owningSlice j a X).coeff ν =
      if ∀ l : Fin m, l.val ≤ j.val → exponentCoordinates m ν l = 0 then
        X.coeff (exponentOfCoordinates m (Function.update (exponentCoordinates m ν) j a)) else 0 := by
  classical
  simp only [owningSlice, selectSeries]
  by_cases h : ∀ l : Fin m, l.val ≤ j.val → exponentCoordinates m ν l = 0
  · simp only [if_pos h]
    rw [HahnSeries.coeff_single_mul,one_mul,sub_neg_eq_add,← exponentOfCoordinates_coordinates m ν,
      ← PacketCalculus.exponentOfCoordinates_add]
    congr 1
    rw [exponentCoordinates_ofCoordinates]
    apply congrArg (exponentOfCoordinates m)
    funext l
    by_cases eq : l = j
    · subst l
      simp [h j le_rfl]
    · simp [Pi.single_apply,Function.update_of_ne eq,eq]
  · simp only [if_neg h]

end Slices

section Prefixes

variable {m n : ℕ} {b : Space n} {next : Fin (m+1)}

/-- The fixed prefix, extended by zeros at later coordinates. -/
def tailPrefixVector (β : Space next.val) : Space m :=
  fun i => if h : i.val < next.val then β ⟨i.val,h⟩ else 0

private def prefixRestoredArray (T : PacketTree m n b) (β : Space next.val) (sign : Bool) :
    Hilbert16.Retest.CoefficientArray m (ComplexOrdinaryGerm b) :=
  let moved := Hilbert16.Retest.CoefficientArray.shift (-exponentOfCoordinates m (tailPrefixVector β)) (T.array sign)
  { coeff := fun e => if ∀ i : Fin m, i.val < next.val → exponentCoordinates m e i = 0 then moved.coeff e else 0
    prefixLeftFinite := moved.prefixLeftFinite.mono (by
      intro e he
      intro hz
      exact he (by simp [hz])) }

private theorem prefixRestoredArray_coeff (T : PacketTree m n b) (β : Space next.val)
    (sign : Bool) (ν : Space m) :
    (prefixRestoredArray T β sign).coeff (exponentOfCoordinates m ν) =
      if ∀ i : Fin m, i.val < next.val → ν i = 0 then
        (T.array sign).coeff (exponentOfCoordinates m (ν+tailPrefixVector β)) else 0 := by
  change (if ∀ i : Fin m, i.val < next.val → exponentCoordinates m (exponentOfCoordinates m ν) i = 0
    then (Hilbert16.Retest.CoefficientArray.shift (-exponentOfCoordinates m (tailPrefixVector β)) (T.array sign)).coeff
      (exponentOfCoordinates m ν) else 0) = _
  rw [exponentCoordinates_ofCoordinates,Hilbert16.Retest.CoefficientArray.coeff_shift,sub_neg_eq_add,← PacketCalculus.exponentOfCoordinates_add]

/-- The selected original owning child is reset to a zero prefix, with
all later exponent coordinates and ordinary germs kept. -/
def owningSliceArray (T : PacketTree m n b) (sign : Bool) (j : Fin m) (a : ℝ) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm b) :=
  prefixRestoredArray (next := owningTailStart j) T (Fin.snoc 0 a) sign

private theorem owningPrefixVector (j : Fin m) (a : ℝ) :
    tailPrefixVector (next := owningTailStart j) (Fin.snoc 0 a) = Pi.single j a := by
  funext l
  by_cases same : l = j
  · subst l
    change (if h : j.val < j.val+1 then (Fin.snoc (0 : Space j.val) a : Space (j.val+1)) ⟨j.val,h⟩ else (0 : ℝ)) = _
    rw [dif_pos (Nat.lt_succ_self _),show (⟨j.val,Nat.lt_succ_self j.val⟩ : Fin (j.val+1)) = Fin.last j.val from rfl,Fin.snoc_last,Pi.single_eq_same]
  · change (if h : l.val < j.val+1 then (Fin.snoc (0 : Space j.val) a : Space (j.val+1)) ⟨l.val,h⟩ else (0 : ℝ)) = _
    rw [Pi.single_eq_of_ne same]
    by_cases earlier : l.val < j.val+1
    · have lt : l.val < j.val := by
        have eq : l.val ≠ j.val := fun h => same (Fin.ext h)
        omega
      rw [dif_pos earlier,show (⟨l.val,earlier⟩ : Fin (j.val+1)) = Fin.castSucc ⟨l.val,lt⟩ from rfl,
        Fin.snoc_castSucc]
      rfl
    · rw [dif_neg earlier]

/-- The successive-prefix support is retained by the formal owning slice. -/
theorem owningSliceArray_series (T : PacketTree m n b) (sign : Bool) (j : Fin m) (a : ℝ) :
    (owningSliceArray T sign j a).toHahnSeries = owningSlice j a (T.array sign).toHahnSeries := by
  apply HahnSeries.ext
  funext e
  let ν := exponentCoordinates m e
  have exp : e = exponentOfCoordinates m ν := (exponentOfCoordinates_coordinates m e).symm
  rw [exp,owningSlice_coeff]
  change (prefixRestoredArray (next := owningTailStart j) T (Fin.snoc 0 a) sign).coeff (exponentOfCoordinates m ν) = _
  rw [prefixRestoredArray_coeff (next := owningTailStart j) T (Fin.snoc 0 a) sign ν,owningPrefixVector,exponentCoordinates_ofCoordinates]
  have prefixEq : (∀ i : Fin m, i.val < (owningTailStart j).val → ν i = 0) ↔
      ∀ i : Fin m, i.val ≤ j.val → ν i = 0 := by
    change (∀ i : Fin m, i.val < j.val+1 → ν i = 0) ↔ _
    simp only [Nat.lt_succ_iff]
  by_cases h : ∀ i : Fin m, i.val ≤ j.val → ν i = 0
  · rw [if_pos (prefixEq.mpr h),if_pos h]
    congr 1
    apply congrArg (exponentOfCoordinates m)
    funext l
    by_cases same : l = j
    · subst l
      simp [h j le_rfl]
    · simp [Pi.single_apply,Function.update_of_ne same,same]
  · rw [if_neg (mt prefixEq.mp h),if_neg h]

/-- An absent syntactic child has exactly the zero full later slice,
including every terminal ordinary germ. -/
theorem owningSliceArray_absent (T : PacketTree m n b) (sign : Bool) (j : Fin m) (a : ℝ)
    (absent : a ∉ T.children sign j 0) : owningSliceArray T sign j a = 0 := by
  apply Retest.CoefficientArray.toHahnSeries_injective
  rw [owningSliceArray_series,Retest.CoefficientArray.toHahnSeries_zero]
  apply HahnSeries.ext
  funext ν
  rw [owningSlice_coeff,HahnSeries.coeff_zero]
  split_ifs with h
  · let γ := Function.update (exponentCoordinates m ν) j a
    have read : γ j ∉ T.children sign j (PacketLabel.takePrefix γ j) := by
      have before : PacketLabel.takePrefix γ j = 0 := by
        funext l
        have ne : (⟨l.val,l.isLt.trans j.isLt⟩ : Fin m) ≠ j := by
          intro eq
          exact (Nat.ne_of_lt l.isLt) (congrArg Fin.val eq)
        change Function.update (exponentCoordinates m ν) j a ⟨l.val,l.isLt.trans j.isLt⟩ = 0
        rw [Function.update_of_ne ne]
        exact h _ l.isLt.le
      rw [before,show γ j = a from Function.update_self _ _ _]
      exact absent
    exact T.absent_leaf sign γ j read
  · rfl

theorem owningSliceArray_zero (T : PacketTree m n b) (sign : Bool) (j : Fin m) (a : ℝ)
    (zero : T.array sign = 0) : owningSliceArray T sign j a = 0 := by
  apply Retest.CoefficientArray.toHahnSeries_injective
  rw [owningSliceArray_series,zero,Retest.CoefficientArray.toHahnSeries_zero]
  apply HahnSeries.ext
  funext ν
  rw [owningSlice_coeff,HahnSeries.coeff_zero]
  split_ifs <;> rfl

end Prefixes

section Unknowns

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

/-- The real or imaginary independent slot of an original unknown. -/
def unknownDerivativeSlot (n k : ℕ) {q : ℕ} (i : Fin q) (imaginary : Bool) :
    ComplexDerivativeSlot ((n+q)+k) := (Fin.castAdd k (Fin.natAdd n i),imaginary)

/-- The original ambient independent derivative, including the actual
owning logarithmic-rate symbols at every scale. -/
def unknownSlotArrayDerivative {C : PacketCore Tag F (n+q) (Fin.append b u)}
    (S : OwningDerivativeSymbols C) (i : Fin q) (imaginary sign : Bool)
    (X : Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u))) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u)) :=
  slotDerivativeArray (unknownDerivativeSlot n k i imaginary) X +
    ∑ j, exponentWeightArray j X * ((S j (unknownDerivativeSlot n k i imaginary)).atlas.tree.array sign)

/-- The unknown Taylor derivatives are Wirtinger derivatives before any
ordinary graph is substituted; the two real independent directions retain
all actual owning symbols. -/
def unknownWirtingerArrayDerivative {C : PacketCore Tag F (n+q) (Fin.append b u)}
    (S : OwningDerivativeSymbols C) (i : Fin q) (sign : Bool)
    (X : Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u))) :
    Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u)) :=
  Retest.CoefficientArray.constantHom m _ (tailScalarGerm _ (1/2)) *
    (unknownSlotArrayDerivative S i false sign X - Retest.CoefficientArray.constantHom m _ (tailScalarGerm _ Complex.I) *
      unknownSlotArrayDerivative S i true sign X)

/-- Iterate the actual independent formal derivative in the original
unknown coordinate block. -/
def unknownArrayJet {C : PacketCore Tag F (n+q) (Fin.append b u)}
    (S : OwningDerivativeSymbols C) (sign : Bool) : List (Fin q) →
      Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u)) →
      Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u))
  | [], X => X
  | i::word, X => unknownWirtingerArrayDerivative S i sign (unknownArrayJet S sign word X)

theorem unknownSlotArrayDerivative_zero {C : PacketCore Tag F (n+q) (Fin.append b u)}
    (S : OwningDerivativeSymbols C) (i : Fin q) (imaginary sign : Bool) :
    unknownSlotArrayDerivative S i imaginary sign 0 = 0 := by
  have coeff : slotDerivativeArray (unknownDerivativeSlot n k i imaginary) (0 : Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u))) = 0 := by
    apply Retest.CoefficientArray.ext
    funext ν
    change coefficientSlotDerivative (unknownDerivativeSlot n k i imaginary) 0 = 0
    exact coefficientSlotDerivative_zero _
  have weight (j : Fin m) : exponentWeightArray j (0 : Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u))) = 0 := by
    apply Retest.CoefficientArray.ext
    funext ν
    change _ * (0 : ComplexOrdinaryGerm (Fin.append b u)) = 0
    exact mul_zero _
  simp [unknownSlotArrayDerivative,coeff,weight]

theorem unknownArrayJet_zero {C : PacketCore Tag F (n+q) (Fin.append b u)}
    (S : OwningDerivativeSymbols C) (sign : Bool) (word : List (Fin q)) :
    unknownArrayJet S sign word 0 = 0 := by
  induction word with
  | nil => rfl
  | cons i w ih => simp [unknownArrayJet,ih,unknownWirtingerArrayDerivative,unknownSlotArrayDerivative_zero]

end Unknowns

end Hilbert16.Blueprint

namespace Hilbert16.Retest
open Set Classical Hilbert16.Blueprint Hilbert16.OwningSymbols

section ZeroPrefixes

variable {m : ℕ} (depth : ℕ)

/-- Exponents whose earlier coordinates have been erased form an
additive submonoid of the full lexicographic exponent group. -/
def zeroBeforeExponents : AddSubmonoid (FlagExponent m) where
  carrier := {g | ∀ l : Fin m, l.val < depth → exponentCoordinates m g l = 0}
  zero_mem' := by
    have coords : exponentCoordinates m (0 : FlagExponent m) = 0 := by
      simpa only [exponentOfCoordinates_zero] using exponentCoordinates_ofCoordinates m (0 : Space m)
    intro l hl
    rw [coords]
    rfl
  add_mem' {x y} hx hy := by
    intro l hl
    rw [exponentCoordinates_add_exact]
    change exponentCoordinates m x l + exponentCoordinates m y l = 0
    rw [hx l hl,hy l hl,zero_add]

variable (m) (R : Type*) [CommRing R]

/-- Formal series supported on exponents with erased earlier
coordinates are closed under every finite ring operation. -/
def zeroBeforeHahnSubring : Subring (HahnSeries (FlagExponent m) R) where
  carrier := {X | X.support ⊆ zeroBeforeExponents (m := m) depth}
  zero_mem' := by simp
  one_mem' := by
    intro g hg
    have single := HahnSeries.support_single_subset (a := (0 : FlagExponent m)) (r := (1 : R))
    have eq : g ∈ ({0} : Set (FlagExponent m)) := single (by
      simpa only [HahnSeries.single_zero_one] using hg)
    rcases Set.mem_singleton_iff.mp eq with rfl
    exact (zeroBeforeExponents depth).zero_mem
  add_mem' {X Y} hx hy := by
    intro g hg
    exact (HahnSeries.support_add_subset X Y hg).elim (fun h => hx h) (fun h => hy h)
  neg_mem' {X} hx := fun g hg => hx (HahnSeries.support_neg_subset X hg)
  mul_mem' {X Y} hx hy := by
    intro g hg
    obtain ⟨a,ha,b,hb,rfl⟩ := HahnSeries.support_mul_subset hg
    exact (zeroBeforeExponents depth).add_mem (hx ha) (hy hb)

/-- The same zero-prefix condition in the genuine successive-prefix
finite coefficient array ring. -/
def zeroBeforeArraySubring : Subring (CoefficientArray m R) :=
  (zeroBeforeHahnSubring m depth R).comap CoefficientArray.toHahnSeriesHom

variable {m R}

theorem zeroBeforeArray_iff (X : CoefficientArray m R) : X ∈ zeroBeforeArraySubring m depth R ↔
    ∀ g, X.coeff g ≠ 0 → ∀ l : Fin m, l.val < depth → exponentCoordinates m g l = 0 := Iff.rfl

/-- The support-constrained subring contains every ordinary constant
coefficient array. -/
theorem constantHom_mem_zeroBeforeArray (c : R) : CoefficientArray.constantHom m R c ∈ zeroBeforeArraySubring m depth R := by
  rw [zeroBeforeArray_iff]
  intro g hg
  have eq : g = 0 := by
    by_contra ne
    apply hg
    rw [CoefficientArray.coeff_constantHom,if_neg ne]
  subst g
  exact (zeroBeforeExponents depth).zero_mem

end ZeroPrefixes

section Grafts

open private prefixLeftFinite_family from Hilbert16.OwningSymbols.Pending.BandAtlas

variable {m : ℕ} {R : Type*} [Ring R] (j : Fin m)

/-- Restore one extracted owning exponent while keeping all other
coordinates of the normalized later array unchanged. -/
def owningGraftExponent (a : ℝ) : FlagExponent m := exponentOfCoordinates m (Function.update (0 : Space m) j a)

theorem owningGraftExponent_coords (a : ℝ) : exponentCoordinates m (owningGraftExponent j a) = Function.update (0 : Space m) j a :=
  exponentCoordinates_ofCoordinates _ _

variable (children : Set ℝ) (finite : ∀ M, (children ∩ Iic M).Finite)
  (child : ℝ → CoefficientArray m R)
  (zero : ∀ a ∉ children, child a = 0)
  (prefixZero : ∀ a ν, (child a).coeff ν ≠ 0 → ∀ l : Fin m, l.val ≤ j.val → exponentCoordinates m ν l = 0)

/-- The selected normalized child arrays have a genuine prefix-left-finite
formal graft. The owning child support is the original left-finite
syntactic set, and every child's full array is preserved. -/
def laterGraftArray : CoefficientArray m R where
  coeff := fun ν => ((child (exponentCoordinates m ν j)).shift (owningGraftExponent j (exponentCoordinates m ν j))).coeff ν
  prefixLeftFinite := by
    let T (a : ℝ) := Function.support ((child a).shift (owningGraftExponent j a)).coeff
    have each (a : ℝ) (_ : a ∈ children) : PrefixLeftFinite (T a) := ((child a).shift _).prefixLeftFinite
    have empty (a : ℝ) (ha : a ∉ children) : T a = ∅ := by
      simp [T,zero a ha]
    have coordinates (a : ℝ) (ν : FlagExponent m) (hν : ν ∈ T a) (l : Fin m) (hl : l.val ≤ j.val) :
        exponentCoordinates m ν l = Function.update (0 : Space m) j a l := by
      change ((child a).shift (owningGraftExponent j a)).coeff ν ≠ 0 at hν
      rw [CoefficientArray.coeff_shift] at hν
      have old := prefixZero a (ν-owningGraftExponent j a) hν l hl
      have add := congrFun (exponentCoordinates_add_exact (ν-owningGraftExponent j a) (owningGraftExponent j a)) l
      rw [sub_add_cancel,Pi.add_apply,old,zero_add,owningGraftExponent_coords] at add
      exact add
    have earlier (a : ℝ) (ν : FlagExponent m) (hν : ν ∈ T a) (l : Fin m) (hl : l.val < j.val) :
        exponentCoordinates m ν l = (0 : Space j.val) ⟨l.val,hl⟩ := by
      rw [coordinates a ν hν l hl.le,Function.update_of_ne (fun eq => (Nat.ne_of_lt hl) (congrArg Fin.val eq))]
      rfl
    have current (a : ℝ) (ν : FlagExponent m) (hν : ν ∈ T a) : exponentCoordinates m ν j = a := by
      rw [coordinates a ν hν j le_rfl,Function.update_self]
    have all := prefixLeftFinite_family m j (0 : Space j.val) children finite T each empty earlier current
    apply PrefixLeftFinite.mono all
    intro ν hν
    exact mem_iUnion.mpr ⟨exponentCoordinates m ν j,hν⟩

/-- At every exponent in the selected owning child the full normalized
later coefficient is read with just that owning exponent reset to zero. -/
theorem laterGraftArray_coeff (ν : Space m) :
    (laterGraftArray j children finite child zero prefixZero).coeff (exponentOfCoordinates m ν) =
      (child (ν j)).coeff (exponentOfCoordinates m (Function.update ν j 0)) := by
  change ((child (exponentCoordinates m (exponentOfCoordinates m ν) j)).shift
    (owningGraftExponent j (exponentCoordinates m (exponentOfCoordinates m ν) j))).coeff (exponentOfCoordinates m ν) = _
  rw [exponentCoordinates_ofCoordinates,CoefficientArray.coeff_shift]
  congr 1
  apply_fun exponentCoordinates m using (fun a b eq => by rw [← exponentOfCoordinates_coordinates m a,← exponentOfCoordinates_coordinates m b,eq])
  have sum := exponentCoordinates_add_exact (exponentOfCoordinates m ν-owningGraftExponent j (ν j)) (owningGraftExponent j (ν j))
  rw [sub_add_cancel,exponentCoordinates_ofCoordinates,owningGraftExponent_coords] at sum
  rw [exponentCoordinates_ofCoordinates]
  funext l
  have h := congrFun sum l
  by_cases eq : l = j
  · subst l
    rw [Pi.add_apply,Function.update_self] at h
    rw [Function.update_self]
    linarith
  · rw [Pi.add_apply,Function.update_of_ne eq,Pi.zero_apply,add_zero] at h
    rw [Function.update_of_ne eq]
    exact h.symm

/-- A nonzero graft leaf has its earlier prefix zero and belongs to
its true original owning child set. -/
theorem laterGraftArray_support (ν : Space m)
    (nonzero : (laterGraftArray j children finite child zero prefixZero).coeff (exponentOfCoordinates m ν) ≠ 0) :
    (∀ l : Fin m, l.val < j.val → ν l = 0) ∧ ν j ∈ children := by
  rw [laterGraftArray_coeff] at nonzero
  constructor
  · intro l earlier
    have read := prefixZero (ν j) (exponentOfCoordinates m (Function.update ν j 0)) nonzero l earlier.le
    rw [exponentCoordinates_ofCoordinates,Function.update_of_ne (fun eq => (Nat.ne_of_lt earlier) (congrArg Fin.val eq))] at read
    exact read
  · by_contra absent
    rw [zero _ absent] at nonzero
    exact nonzero rfl

end Grafts

end Hilbert16.Retest

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.Retest

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {C : PacketCore Tag F (n+q) (Fin.append b u)} (S : OwningDerivativeSymbols C) (depth : ℕ)

local notation "Array" => Hilbert16.Retest.CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u))
local notation "Ring" => zeroBeforeArraySubring m depth (ComplexOrdinaryGerm (Fin.append b u))

/-- Every original independent unknown differentiation keeps a zero
extracted prefix: the earlier Euler weights are zero, and every later
owning symbol has zero earlier coordinates. -/
theorem unknownSlotArrayDerivative_zeroBefore (i : Fin q) (imaginary sign : Bool) (X : Array)
    (support : X ∈ Ring) : unknownSlotArrayDerivative S i imaginary sign X ∈ Ring := by
  have coefficient : slotDerivativeArray (unknownDerivativeSlot n k i imaginary) X ∈ Ring := by
    rw [zeroBeforeArray_iff] at support ⊢
    intro g hg
    apply support g
    intro zero
    exact hg (by change coefficientSlotDerivative (unknownDerivativeSlot n k i imaginary) (X.coeff g) = 0; rw [zero,coefficientSlotDerivative_zero])
  have weight (j : Fin m) : exponentWeightArray j X ∈ Ring := by
    rw [zeroBeforeArray_iff] at support ⊢
    intro g hg
    apply support g
    intro zero
    exact hg (by change _ * X.coeff g = 0; rw [zero,mul_zero])
  have term (j : Fin m) : exponentWeightArray j X * ((S j (unknownDerivativeSlot n k i imaginary)).atlas.tree.array sign) ∈ Ring := by
    by_cases earlier : j.val < depth
    · have zero : exponentWeightArray j X = 0 := by
        apply Hilbert16.Retest.CoefficientArray.ext
        funext g
        by_cases nonzero : X.coeff g ≠ 0
        · have coord := (zeroBeforeArray_iff depth X).mp support g nonzero j earlier
          change ComplexOrdinaryGerm.ofFun (fun _ => (exponentCoordinates m g j : ℂ)) analyticAt_const * X.coeff g = 0
          have c : ComplexOrdinaryGerm.ofFun (x := Fin.append b u) (fun _ : Space (n+q) => (exponentCoordinates m g j : ℂ)) analyticAt_const = 0 := by
            apply Subtype.ext
            simp [coord] <;> rfl
          rw [c,zero_mul]
        · change _ * X.coeff g = 0
          rw [not_ne_iff.mp nonzero,mul_zero]
      rw [zero,zero_mul]
      exact (Ring).zero_mem
    · apply (Ring).mul_mem (weight j)
      rw [zeroBeforeArray_iff]
      intro g hg l hl
      apply ((S j (unknownDerivativeSlot n k i imaginary)).support sign g hg).1 l
      change l.val < j.val
      omega
  exact (Ring).add_mem coefficient ((Ring).sum_mem fun j _ => term j)

/-- The complete finite original unknown Taylor jet preserves the
entire erased earlier prefix. -/
theorem unknownArrayJet_zeroBefore (sign : Bool) (word : List (Fin q)) (X : Array)
    (support : X ∈ Ring) : unknownArrayJet S sign word X ∈ Ring := by
  induction word with
  | nil => exact support
  | cons i w ih =>
    unfold unknownArrayJet unknownWirtingerArrayDerivative
    exact (Ring).mul_mem (constantHom_mem_zeroBeforeArray depth _) ((Ring).sub_mem
      (unknownSlotArrayDerivative_zeroBefore S depth i false sign _ ih)
      ((Ring).mul_mem (constantHom_mem_zeroBeforeArray depth _) (unknownSlotArrayDerivative_zeroBefore S depth i true sign _ ih)))

#print axioms owningSliceArray_series
#print axioms unknownArrayJet_zeroBefore

end Hilbert16.Blueprint
