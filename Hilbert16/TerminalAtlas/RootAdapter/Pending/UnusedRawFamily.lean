import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.VerticalPhase
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductCoefficients
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Raw families which do not use a node

At an unused node the raw function of a label is the raw function of its zero
child, and every other child has the raw function zero. At the last node the
raw function of a label is one ordinary function on a fixed ordinary set, with
the germ of the zero child's coefficient. These clauses pass through the finite
sums and products of the packet calculus.
Source: `04-calculus.tex:95–109,245–313,1109–1113,1133–1136`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.PacketCalculus

open Set Hilbert16.Blueprint Hilbert16.Retest Hilbert16.ExponentialMonomial
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The terminal exponent of the zero child of a label at the last node. -/
def zeroExtension (j : Fin m) (α : Space j.val) : Space m :=
  fun i => if h : i.val < j.val then α ⟨i.val,h⟩ else 0

theorem zeroExtension_at (j : Fin m) (α : Space j.val) : zeroExtension j α j = 0 := by
  simp [zeroExtension]

theorem takePrefix_zeroExtension (j : Fin m) (α : Space j.val) :
    PacketLabel.takePrefix (zeroExtension j α) j = α := by
  funext i
  simp [PacketLabel.takePrefix,zeroExtension]

theorem zeroExtension_takePrefix {j : Fin m} (last : j.val + 1 = m) {ν : Space m} (zero : ν j = 0) :
    zeroExtension j (PacketLabel.takePrefix ν j) = ν := by
  funext i
  by_cases h : i.val < j.val
  · simp [zeroExtension,PacketLabel.takePrefix,h]
  · have eq : i = j := Fin.ext (by have := i.isLt; omega)
    subst eq
    simp [zeroExtension,zero]

/-- The raw functions of a family at an unused node, for ordinary points in a
fixed set. Source: `04-calculus.tex:95–109,1109–1113,1133–1136`. -/
structure UnusedFamily (A : RawCoefficientFamily Tag m n k b) (O : Set (ComplexSpace n)) (j : Fin m) : Prop where
  absent : ∀ sign (β : Space (j.val + 1)), β (Fin.last j.val) ∉ A.tree.children sign j (Fin.init β) →
    ∀ s x, x ∈ (A.raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩).domain s →
      (A.raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩).value s x = 0
  missing : ∀ sign (α : Space j.val), (0 : ℝ) ∉ A.tree.children sign j α →
    ∀ r x, x ∈ (A.raw sign ⟨j.castSucc,α⟩).domain r → ordinaryProjection x ∈ O →
      (A.raw sign ⟨j.castSucc,α⟩).value r x = 0
  child : j.val + 1 < m → ∀ sign (β : Space (j.val + 1)) r s x,
    x ∈ (A.raw sign ⟨j.castSucc,Fin.init β⟩).domain r → x ∈ (A.raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩).domain s →
      ordinaryProjection x ∈ O → (A.raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩).value s x =
        if β (Fin.last j.val) = 0 then (A.raw sign ⟨j.castSucc,Fin.init β⟩).value r x else 0
  last : j.val + 1 = m → ∀ sign (α : Space j.val),
    ∃ Λ : OrdinaryCoefficient n b ((A.tree.array sign).coeff (exponentOfCoordinates m (zeroExtension j α))),
      O ⊆ Λ.domain ∧ ∀ r x, x ∈ (A.raw sign ⟨j.castSucc,α⟩).domain r → ordinaryProjection x ∈ O →
        (A.raw sign ⟨j.castSucc,α⟩).value r x = Λ.value (ordinaryProjection x)
  shifted : j.val + 1 = m → ∀ sign (ν : Space m), ν j ≠ 0 →
    (A.tree.array sign).coeff (exponentOfCoordinates m ν) = 0

section Product

variable {A B : RawCoefficientFamily Tag m n k b} {O : Set (ComplexSpace n)} {j : Fin m}

/-- The product family of two raw families. -/
def productFamily (A B : RawCoefficientFamily Tag m n k b) : RawCoefficientFamily Tag m n k b :=
  ⟨rawProductTree A.tree B.tree, fun sign α => liftedRawProduct A B sign α.1 α.2⟩

private theorem index_mem {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val} {p : Space d.val × Space d.val} :
    p ∈ rawProductFiberFinset A B sign d μ ↔
      p ∈ rawPrefixProductFiber A.tree B.tree sign (Nat.le_of_lt_succ d.isLt) μ :=
  (finite_rawPrefixProductFiber A.tree B.tree sign (Nat.le_of_lt_succ d.isLt) μ).mem_toFinset

private theorem reachable_snoc {T : PacketTree m n b} {sign : Bool} {α : Space j.val}
    (reach : reachableRawPrefix T sign (Nat.le_of_lt j.isLt) α) {c : ℝ} (step : c ∈ T.children sign j α) :
    reachableRawPrefix T sign (show j.val + 1 ≤ m by omega) (Fin.snoc α c : Space (j.val + 1)) := by
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have prefixEq : (fun l : Fin j.val => (Fin.snoc α c : Space (j.val + 1)) ⟨l.val,by omega⟩) = α :=
      funext fun l => Fin.snoc_castSucc (α := fun _ => ℝ) c α l
    change (Fin.snoc α c : Space (j.val + 1)) (Fin.last j.val) ∈ T.children sign j
      (fun l : Fin j.val => (Fin.snoc α c : Space (j.val + 1)) ⟨l.val,by omega⟩)
    rw [prefixEq,Fin.snoc_last]
    exact step
  · have prefixEq : (fun l : Fin i.val => (Fin.snoc α c : Space (j.val + 1)) ⟨l.val,by omega⟩) =
        fun l : Fin i.val => α ⟨l.val,by omega⟩ :=
      funext fun l => Fin.snoc_castSucc (α := fun _ => ℝ) c α ⟨l.val,by omega⟩
    change (Fin.snoc α c : Space (j.val + 1)) i.castSucc ∈ T.children sign ⟨i.val,by omega⟩
      (fun l : Fin i.val => (Fin.snoc α c : Space (j.val + 1)) ⟨l.val,by omega⟩)
    rw [prefixEq,Fin.snoc_castSucc]
    exact reach i

/-- The pair of parent prefixes of a pair in the fibre of a child. -/
private def parentIndex {sign : Bool} {β : Space (j.val + 1)}
    (p : RawProductIndex A B sign ⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩ β) :
    RawProductIndex A B sign j.castSucc (Fin.init β) :=
  ⟨(Fin.init p.val.1,Fin.init p.val.2),index_mem.mpr (by
    have h := index_mem.mp p.property
    exact ⟨reachableRawPrefix_init A.tree sign h.1,reachableRawPrefix_init B.tree sign h.2.1,
      funext fun i => congrFun h.2.2 i.castSucc⟩)⟩

private theorem index_last {sign : Bool} {β : Space (j.val + 1)}
    (p : RawProductIndex A B sign ⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩ β) :
    p.val.1 (Fin.last j.val) + p.val.2 (Fin.last j.val) = β (Fin.last j.val) :=
  congrFun (index_mem.mp p.property).2.2 (Fin.last j.val)

private theorem zero_child_of_factors {sign : Bool} {α : Space j.val}
    (q : RawProductIndex A B sign j.castSucc α) (left : (0 : ℝ) ∈ A.tree.children sign j q.val.1)
    (right : (0 : ℝ) ∈ B.tree.children sign j q.val.2) :
    (0 : ℝ) ∈ rawProductChildren A.tree B.tree sign j α :=
  mem_iUnion₂.mpr ⟨q.val,index_mem.mp q.property,⟨0,left,0,right,add_zero 0⟩⟩

private theorem zeroExtension_add (α β : Space j.val) :
    zeroExtension j α + zeroExtension j β = zeroExtension j (α + β) := by
  funext i
  by_cases h : i.val < j.val <;> simp [zeroExtension,h]

/-- The clauses pass through a finite raw product.
Source: `04-calculus.tex:245–268,280–313,1109–1113`. -/
theorem UnusedFamily.mul (left : UnusedFamily A O j) (right : UnusedFamily B O j) :
    UnusedFamily (productFamily A B) O j := by
  classical
  have zeroFactors {sign : Bool} {α : Space j.val} (q : RawProductIndex A B sign j.castSucc α)
      (r : RawProductRepresentative A B sign j.castSucc α) {x : ComplexSpace (n + k)} (hx : x ∈ r.domain)
      (inside : ordinaryProjection x ∈ O)
      (nonzero : (A.raw sign ⟨j.castSucc,q.val.1⟩).value (r.left q) x *
        (B.raw sign ⟨j.castSucc,q.val.2⟩).value (r.right q) x ≠ 0) :
      (0 : ℝ) ∈ A.tree.children sign j q.val.1 ∧ (0 : ℝ) ∈ B.tree.children sign j q.val.2 := by
    have at_x := (r.mem_domain x).mp hx q
    constructor
    · by_contra gone
      exact nonzero (by rw [left.missing sign _ gone _ x at_x.1 inside,zero_mul])
    · by_contra gone
      exact nonzero (by rw [right.missing sign _ gone _ x at_x.2 inside,mul_zero])
  constructor
  · intro sign β gone s x _
    refine Finset.sum_eq_zero fun p _ => (gone ?_).elim
    change β (Fin.last j.val) ∈ rawProductChildren A.tree B.tree sign j (Fin.init β)
    apply rawProductChild_of_prefixFiber A.tree B.tree sign j (Fin.init β) (β (Fin.last j.val)) (p := p.val)
    rw [Fin.snoc_init_self]
    exact index_mem.mp p.property
  · intro sign α gone r x hx inside
    refine Finset.sum_eq_zero fun q _ => ?_
    by_contra nonzero
    obtain ⟨first,second⟩ := zeroFactors q r hx inside nonzero
    exact gone (zero_child_of_factors q first second)
  · intro later sign β r s x hr hs inside
    let f (q : RawProductIndex A B sign j.castSucc (Fin.init β)) : ℂ :=
      (A.raw sign ⟨j.castSucc,q.val.1⟩).value (r.left q) x
    let g (q : RawProductIndex A B sign j.castSucc (Fin.init β)) : ℂ :=
      (B.raw sign ⟨j.castSucc,q.val.2⟩).value (r.right q) x
    have terms (p : RawProductIndex A B sign ⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩ β) :
        (A.raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,p.val.1⟩).value (s.left p) x *
          (B.raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,p.val.2⟩).value (s.right p) x =
        (if p.val.1 (Fin.last j.val) = 0 then f (parentIndex p) else 0) *
          (if p.val.2 (Fin.last j.val) = 0 then g (parentIndex p) else 0) := by
      have old := (RawProductRepresentative.mem_domain r x).mp hr (parentIndex p)
      have new := (RawProductRepresentative.mem_domain s x).mp hs p
      exact congrArg₂ (· * ·) (left.child later sign p.val.1 _ _ x old.1 new.1 inside)
        (right.child later sign p.val.2 _ _ x old.2 new.2 inside)
    change (∑ p : RawProductIndex A B sign ⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩ β, _) =
      if β (Fin.last j.val) = 0 then ∑ q : RawProductIndex A B sign j.castSucc (Fin.init β), f q * g q else 0
    rw [Finset.sum_congr rfl fun p _ => terms p]
    split_ifs with zero
    · refine Finset.sum_bij_ne_zero (fun p _ _ => parentIndex p) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p _ hp p' _ hp' same
        have ends (p : RawProductIndex A B sign ⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩ β)
            (hp : (if p.val.1 (Fin.last j.val) = 0 then f (parentIndex p) else 0) *
              (if p.val.2 (Fin.last j.val) = 0 then g (parentIndex p) else 0) ≠ 0) :
            p.val.1 (Fin.last j.val) = 0 ∧ p.val.2 (Fin.last j.val) = 0 := by
          constructor
          · by_contra h; exact hp (by rw [ite_eq_right h,zero_mul])
          · by_contra h; exact hp (by rw [ite_eq_right h,mul_zero])
        have pairs := congrArg Subtype.val same
        have one : Fin.init p.val.1 = Fin.init p'.val.1 := congrArg Prod.fst pairs
        have two : Fin.init p.val.2 = Fin.init p'.val.2 := congrArg Prod.snd pairs
        apply Subtype.ext
        refine Prod.ext ?_ ?_
        · rw [← Fin.snoc_init_self p.val.1,← Fin.snoc_init_self p'.val.1,one,(ends p hp).1,(ends p' hp').1]
        · rw [← Fin.snoc_init_self p.val.2,← Fin.snoc_init_self p'.val.2,two,(ends p hp).2,(ends p' hp').2]
      · intro q _ nonzero
        obtain ⟨first,second⟩ := zeroFactors q r hr inside nonzero
        have reach := index_mem.mp q.property
        have member : ((Fin.snoc q.val.1 0 : Space (j.val + 1)),(Fin.snoc q.val.2 0 : Space (j.val + 1))) ∈
            rawProductFiberFinset A B sign ⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩ β := by
          refine index_mem.mpr ⟨reachable_snoc reach.1 first,reachable_snoc reach.2.1 second,?_⟩
          funext i
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simp only [Pi.add_apply,Fin.snoc_last,add_zero]
            exact zero.symm
          · simp only [Pi.add_apply,Fin.snoc_castSucc]
            exact congrFun reach.2.2 i
        let p : RawProductIndex A B sign ⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩ β := ⟨_,member⟩
        have back : parentIndex p = q := Subtype.ext (Prod.ext
          (Fin.init_snoc (α := fun _ => ℝ) (0 : ℝ) q.val.1) (Fin.init_snoc (α := fun _ => ℝ) (0 : ℝ) q.val.2))
        have endLeft : p.val.1 (Fin.last j.val) = 0 := Fin.snoc_last (α := fun _ => ℝ) (0 : ℝ) q.val.1
        have endRight : p.val.2 (Fin.last j.val) = 0 := Fin.snoc_last (α := fun _ => ℝ) (0 : ℝ) q.val.2
        refine ⟨p,Finset.mem_univ _,?_,back⟩
        rw [ite_eq_left endLeft,ite_eq_left endRight,back]
        exact nonzero
      · intro p _ hp
        have endLeft : p.val.1 (Fin.last j.val) = 0 := by
          by_contra h; exact hp (by rw [ite_eq_right h,zero_mul])
        have endRight : p.val.2 (Fin.last j.val) = 0 := by
          by_contra h; exact hp (by rw [ite_eq_right h,mul_zero])
        rw [ite_eq_left endLeft,ite_eq_left endRight]
    · refine Finset.sum_eq_zero fun p _ => ?_
      by_cases endLeft : p.val.1 (Fin.last j.val) = 0
      · have endRight : p.val.2 (Fin.last j.val) ≠ 0 := by
          intro h
          exact zero (by rw [← index_last p,endLeft,h,add_zero])
        rw [ite_eq_right endRight,mul_zero]
      · rw [ite_eq_right endLeft,zero_mul]
  · intro final sign α
    choose Λ insideL readL using fun q : RawProductIndex A B sign j.castSucc α => left.last final sign q.val.1
    choose M insideM readM using fun q : RawProductIndex A B sign j.castSucc α => right.last final sign q.val.2
    have germs : (∑ q : RawProductIndex A B sign j.castSucc α,
        (A.tree.array sign).coeff (exponentOfCoordinates m (zeroExtension j q.val.1)) *
          (B.tree.array sign).coeff (exponentOfCoordinates m (zeroExtension j q.val.2))) =
        ((productFamily A B).tree.array sign).coeff (exponentOfCoordinates m (zeroExtension j α)) := by
      refine Eq.trans ?_ (rawProduct_leaf_coefficient A B sign (zeroExtension j α)).symm
      have reach {T : PacketTree m n b} {ν : Space m}
          (nonzero : (T.array sign).coeff (exponentOfCoordinates m ν) ≠ 0) :
          reachableRawPrefix T sign le_rfl ν := by
        have h := nonzero_leaf_reachable T sign _ nonzero
        rwa [exponentCoordinates_ofCoordinates] at h
      have factors {x y : ComplexOrdinaryGerm b} (h : x * y ≠ 0) : x ≠ 0 ∧ y ≠ 0 :=
        ⟨fun zero => h (by rw [zero,zero_mul]),fun zero => h (by rw [zero,mul_zero])⟩
      refine Finset.sum_bij_ne_zero (fun q _ nonzero => ⟨(zeroExtension j q.val.1,zeroExtension j q.val.2),
        index_mem.mpr ⟨reach (factors nonzero).1,reach (factors nonzero).2,?_⟩⟩)
        (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ _ => rfl)
      · exact (zeroExtension_add _ _).trans (congrArg _ (index_mem.mp q.property).2.2)
      · intro q _ _ q' _ _ same
        have pairs := congrArg Subtype.val same
        apply Subtype.ext
        refine Prod.ext ?_ ?_
        · have h := congrArg (fun ν => PacketLabel.takePrefix ν j) (congrArg Prod.fst pairs)
          simpa only [takePrefix_zeroExtension] using h
        · have h := congrArg (fun ν => PacketLabel.takePrefix ν j) (congrArg Prod.snd pairs)
          simpa only [takePrefix_zeroExtension] using h
      · intro p _ nonzero
        obtain ⟨one,two⟩ := factors nonzero
        have zeroLeft : p.val.1 j = 0 := by_contra fun h => one (left.shifted final sign _ h)
        have zeroRight : p.val.2 j = 0 := by_contra fun h => two (right.shifted final sign _ h)
        have fibre := index_mem.mp p.property
        have total : p.val.1 + p.val.2 = zeroExtension j α := fibre.2.2
        have member : (PacketLabel.takePrefix p.val.1 j,PacketLabel.takePrefix p.val.2 j) ∈
            rawProductFiberFinset A B sign j.castSucc α := by
          refine index_mem.mpr ⟨reachableRawPrefix_take A.tree sign fibre.1 j,
            reachableRawPrefix_take B.tree sign fibre.2.1 j,?_⟩
          have h := congrArg (fun ν => PacketLabel.takePrefix ν j) total
          exact h.trans (takePrefix_zeroExtension j α)
        have pairEq : (zeroExtension j (PacketLabel.takePrefix p.val.1 j),
            zeroExtension j (PacketLabel.takePrefix p.val.2 j)) = p.val :=
          Prod.ext (zeroExtension_takePrefix final zeroLeft) (zeroExtension_takePrefix final zeroRight)
        refine ⟨⟨_,member⟩,Finset.mem_univ _,?_,Subtype.ext pairEq⟩
        rw [zeroExtension_takePrefix final zeroLeft,zeroExtension_takePrefix final zeroRight]
        exact nonzero
    refine ⟨ordinaryCoefficientRewrite germs
      (ordinaryCoefficientSum fun q => ordinaryCoefficientMul (Λ q) (M q)),
      fun w hw => mem_iInter.mpr fun q => ⟨insideL q hw,insideM q hw⟩,fun r x hx inside => ?_⟩
    refine Finset.sum_congr rfl fun q _ => ?_
    have at_x := (RawProductRepresentative.mem_domain r x).mp hx q
    exact congrArg₂ (· * ·) (readL q _ x at_x.1 inside) (readM q _ x at_x.2 inside)
  · intro final sign ν nonzero
    refine (rawProduct_leaf_coefficient A B sign ν).trans (Finset.sum_eq_zero fun p _ => ?_)
    have total : p.val.1 j + p.val.2 j = ν j := congrFun (index_mem.mp p.property).2.2 j
    by_cases endLeft : p.val.1 j = 0
    · rw [right.shifted final sign p.val.2 (fun h => nonzero (by rw [← total,endLeft,h,add_zero])),mul_zero]
    · rw [left.shifted final sign p.val.1 endLeft,zero_mul]

end Product

variable {C : PacketCore Tag F n b} {s : ℕ} {O : Set (ComplexSpace n)} {j : Fin m}

/-- Every finite polynomial in unused families is unused.
Source: `04-calculus.tex:245–313,1109–1113`. -/
theorem polyRawFamily_unused (A : PacketTuple C s)
    (operands : ∀ i, UnusedFamily (A.core i).coefficientFamily O j) (p : PacketPolynomial s) :
    UnusedFamily (polyRawFamily A p) O j := by
  classical
  induction p with
  | constant z =>
    have labels (β : Space (j.val + 1)) : β = 0 ↔ β (Fin.last j.val) = 0 ∧ Fin.init β = 0 := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨zero,rest⟩
        rw [← Fin.snoc_init_self β,zero,rest]
        funext i
        refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp
    constructor
    · intro sign β gone s x _
      refine ite_eq_right fun zero => gone ?_
      change β (Fin.last j.val) ∈ ({0} : Set ℝ)
      exact congrFun zero (Fin.last j.val)
    · exact fun _ _ gone => (gone (mem_singleton (0 : ℝ))).elim
    · intro _ sign β r s x _ _ _
      change (if β = 0 then z else 0) = if β (Fin.last j.val) = 0 then (if Fin.init β = 0 then z else 0) else 0
      by_cases zero : β (Fin.last j.val) = 0 <;> by_cases rest : Fin.init β = 0 <;> simp [labels,zero,rest]
    · intro final sign α
      refine ⟨constOrdinaryCoefficient z (zeroExtension j α),subset_univ _,fun r x _ _ => ?_⟩
      change (if α = 0 then z else 0) = if zeroExtension j α = 0 then z else 0
      have same : zeroExtension j α = 0 ↔ α = 0 := by
        constructor
        · intro h
          rw [← takePrefix_zeroExtension j α,h]
          rfl
        · rintro rfl
          funext i
          simp [zeroExtension]
      simp only [same]
    · exact fun _ sign ν nonzero => (constPacketTree z).absent_leaf sign ν j nonzero
  | input i =>
    have h := operands i
    refine ⟨fun sign β gone s x hx => ?_,fun sign α gone r x hx => ?_,fun later sign β r s x hr hs => ?_,
      fun final sign α => ?_,h.shifted⟩
    · exact h.absent sign β gone (s.rep i) x (mem_iInter.mp hx i)
    · exact h.missing sign α gone (r.rep i) x (mem_iInter.mp hx i)
    · exact h.child later sign β (r.rep i) (s.rep i) x (mem_iInter.mp hr i) (mem_iInter.mp hs i)
    · obtain ⟨Λ,inside,read⟩ := h.last final sign α
      exact ⟨Λ,inside,fun r x hx => read (r.rep i) x (mem_iInter.mp hx i)⟩
  | add f g left right =>
    constructor
    · intro sign β gone s x hx
      exact (congrArg₂ (· + ·) (left.absent sign β (fun h => gone (.inl h)) s.repF x hx.1)
        (right.absent sign β (fun h => gone (.inr h)) s.repG x hx.2)).trans (add_zero 0)
    · intro sign α gone r x hx inside
      exact (congrArg₂ (· + ·) (left.missing sign α (fun h => gone (.inl h)) r.repF x hx.1 inside)
        (right.missing sign α (fun h => gone (.inr h)) r.repG x hx.2 inside)).trans (add_zero 0)
    · intro later sign β r s x hr hs inside
      refine (congrArg₂ (· + ·) (left.child later sign β r.repF s.repF x hr.1 hs.1 inside)
        (right.child later sign β r.repG s.repG x hr.2 hs.2 inside)).trans ?_
      by_cases zero : β (Fin.last j.val) = 0
      · simp only [ite_eq_left zero]
        rfl
      · simp only [ite_eq_right zero,add_zero]
    · intro final sign α
      obtain ⟨Λ,insideL,readL⟩ := left.last final sign α
      obtain ⟨M,insideM,readM⟩ := right.last final sign α
      exact ⟨ordinaryCoefficientAdd Λ M,fun w hw => ⟨insideL hw,insideM hw⟩,fun r x hx inside =>
        congrArg₂ (· + ·) (readL r.repF x hx.1 inside) (readM r.repG x hx.2 inside)⟩
    · intro final sign ν nonzero
      exact (congrArg₂ (· + ·) (left.shifted final sign ν nonzero) (right.shifted final sign ν nonzero)).trans
        (add_zero 0)
  | mul f g left right => exact left.mul right

/-- The polynomial packet with ordinary terminal functions is unused where its
operands are. Source: `04-calculus.tex:95–109,245–313,1109–1113`. -/
theorem polyOrdinaryTerminalCore_unused (A : PacketTuple C s)
    (operands : ∀ i, UnusedFamily (A.core i).coefficientFamily O j) (p : PacketPolynomial s) :
    UnusedFamily (polyOrdinaryTerminalCore A p).coefficientFamily O j := by
  have family := polyRawFamily_unused A operands p
  have parent (sign : Bool) (α : Space j.val) :
      (polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc,α⟩ = (polyRawFamily A p).raw sign ⟨j.castSucc,α⟩ :=
    polyOrdinaryTerminalRaw_nonterminal A p sign _ j.isLt.ne
  refine ⟨fun sign β gone s x hx => ?_,fun sign α => ?_,fun later sign β => ?_,fun final sign α => ?_,family.shifted⟩
  · have label : (⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩ : PacketLabel m) =
        PacketLabel.child j (Fin.init β) (β (Fin.last j.val)) := by
      rw [PacketLabel.child,Fin.snoc_init_self]
    revert s
    change ∀ s, x ∈ ((polyOrdinaryTerminalCore A p).raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩).domain s →
      ((polyOrdinaryTerminalCore A p).raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩).value s x = 0
    rw [label]
    exact fun s hx => (polyOrdinaryTerminalCore A p).absent_raw sign j _ _ gone s x hx
  · change (0 : ℝ) ∉ (polyRawFamily A p).tree.children sign j α →
      ∀ r x, x ∈ ((polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc,α⟩).domain r →
        ordinaryProjection x ∈ O → ((polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc,α⟩).value r x = 0
    rw [parent]
    exact family.missing sign α
  · have child : (polyOrdinaryTerminalCore A p).raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩ =
        (polyRawFamily A p).raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩ :=
      polyOrdinaryTerminalRaw_nonterminal A p sign _ (Nat.ne_of_lt later)
    change ∀ r s x, x ∈ ((polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc,Fin.init β⟩).domain r →
      x ∈ ((polyOrdinaryTerminalCore A p).raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩).domain s →
        ordinaryProjection x ∈ O → ((polyOrdinaryTerminalCore A p).raw sign ⟨⟨j.val + 1,Nat.succ_lt_succ j.isLt⟩,β⟩).value s x =
          if β (Fin.last j.val) = 0 then
            ((polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc,Fin.init β⟩).value r x else 0
    rw [parent,child]
    exact family.child later sign β
  · obtain ⟨Λ,inside,read⟩ := family.last final sign α
    refine ⟨Λ,inside,?_⟩
    change ∀ r x, x ∈ ((polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc,α⟩).domain r →
      ordinaryProjection x ∈ O → ((polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc,α⟩).value r x =
        Λ.value (ordinaryProjection x)
    rw [parent]
    exact read

#print axioms polyRawFamily_unused
#print axioms polyOrdinaryTerminalCore_unused

end Hilbert16.PacketCalculus
