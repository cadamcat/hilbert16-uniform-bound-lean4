import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductCoefficients
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-!
# The product of two normal tail atlases

Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:245–268.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
open scoped BigOperators Pointwise
open Classical

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A product of raw functions that ignore discarded free coordinates still ignores them. -/
private theorem liftedMul_independent
    {f g : LiftedFunction Tag (n + k)} {depth : ℕ}
    (hf : f.IndependentBefore (fun l => (F.freeNode l).val) depth)
    (hg : g.IndependentBefore (fun l => (F.freeNode l).val) depth) :
    (liftedMul f g).IndependentBefore (fun l => (F.freeNode l).val) depth := by
  intro r x y hx hy hord hfree
  have hx' : x ∈ f.domain r.repF ∧ x ∈ g.domain r.repG := hx
  have hy' : y ∈ f.domain r.repF ∧ y ∈ g.domain r.repG := hy
  show f.value r.repF x * g.value r.repG x = f.value r.repF y * g.value r.repG y
  rw [hf r.repF x y hx'.1 hy'.1 hord hfree, hg r.repG x y hx'.2 hy'.2 hord hfree]

/-- The coordinate of a label, or zero past its length. -/
private def coordAt (γ : PacketLabel m) (t : ℕ) : ℝ :=
  if h : t < γ.1.val then γ.2 ⟨t, h⟩ else 0

private theorem coordAt_child (j : Fin m) (α : Space j.val) (a : ℝ) (i : Fin (j.val + 1)) :
    coordAt (PacketLabel.child j α a) i.val = (PacketLabel.child j α a).2 i := by
  have hlt : i.val < (PacketLabel.child j α a).1.val := by
    simpa [PacketLabel.child] using i.isLt
  rw [coordAt, dite_eq_left hlt]
  exact congrArg (PacketLabel.child j α a).2 (Fin.ext rfl)

private theorem coordAt_label (p : Fin m) (μ : Space p.val) (t : ℕ) (ht : t < p.val) :
    coordAt (⟨p.castSucc, μ⟩ : PacketLabel m) t = μ ⟨t, ht⟩ := by
  have ht' : t < (⟨p.castSucc, μ⟩ : PacketLabel m).1.val := by
    simpa [Fin.val_castSucc] using ht
  rw [coordAt, dite_eq_left ht']

/-- Reading the child label along the product root recovers the product prefix. -/
private theorem child_coord_eq {p : Fin m} {μ : Space p.val} {j : Fin m} {α : Space j.val}
    {a : ℝ} (h : PacketLabel.child j α a = (⟨p.castSucc, μ⟩ : PacketLabel m))
    (hlen : j.val + 1 = p.val) (i : Fin (j.val + 1)) :
    (PacketLabel.child j α a).2 i = μ (Fin.cast hlen i) := by
  have h1 := coordAt_child j α a i
  have h2 := congrArg (fun γ => coordAt γ i.val) h
  have hi : i.val < p.val := by simpa [hlen] using i.isLt
  have h3 := coordAt_label p μ i.val hi
  have h4 : μ ⟨i.val, hi⟩ = μ (Fin.cast hlen i) :=
    congrArg μ (Fin.ext rfl)
  exact h1.symm.trans (h2.trans (h3.trans h4))

/-- The overridden product root is a child of the product tree. -/
private theorem special_child_mem {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (h : PacketLabel.child j α a = (⟨p.castSucc, π + π'⟩ : PacketLabel m)) :
    a ∈ rawProductChildren V₁.tree V₂.tree sign j α := by
  have hlen : j.val + 1 = p.val := by
    have hv := congrArg (fun γ : PacketLabel m => γ.1.val) h
    simpa [PacketLabel.child, Fin.val_castSucc] using hv
  have i0lt : j.val < p.val := by omega
  let i0 : Fin p.val := ⟨j.val, i0lt⟩
  let β1 : Space j.val := fun l => π ⟨l.val, lt_trans l.isLt i0.isLt⟩
  let β2 : Space j.val := fun l => π' ⟨l.val, lt_trans l.isLt i0.isLt⟩
  have hsnoc : (PacketLabel.child j α a).2 = (Fin.snoc α a : Space (j.val + 1)) := rfl
  have hparent : β1 + β2 = α := by
    funext l
    have hco := child_coord_eq h hlen l.castSucc
    rw [hsnoc, Fin.snoc_castSucc] at hco
    have hidx : Fin.cast hlen l.castSucc = ⟨l.val, lt_trans l.isLt i0.isLt⟩ := Fin.ext rfl
    rw [hidx, Pi.add_apply] at hco
    simpa [β1, β2, Pi.add_apply] using hco.symm
  have hlast : π i0 + π' i0 = a := by
    have hco := child_coord_eq h hlen (Fin.last j.val)
    rw [hsnoc, Fin.snoc_last] at hco
    have hidx : Fin.cast hlen (Fin.last j.val) = i0 := Fin.ext rfl
    rw [hidx, Pi.add_apply] at hco
    exact hco.symm
  have hreach1 : reachableRawPrefix V₁.tree sign (Nat.le_of_lt j.isLt) β1 := by
    intro l
    have hmem := hN₁.2 sign ⟨l.val, lt_of_lt_of_le l.isLt (Nat.le_of_lt j.isLt)⟩
      (lt_trans l.isLt i0.isLt)
      (fun t : Fin l.val => π ⟨t.val, lt_trans t.isLt (lt_trans l.isLt i0.isLt)⟩)
      (by intro t ht; exact congrArg π (Fin.ext rfl))
    have hpre :
        (fun t : Fin l.val => β1 ⟨t.val, lt_trans t.isLt l.isLt⟩) =
        (fun t : Fin l.val => π ⟨t.val, lt_trans t.isLt (lt_trans l.isLt i0.isLt)⟩) := by
      funext t
      exact congrArg π (Fin.ext rfl)
    rw [hpre]
    exact hmem
  have hreach2 : reachableRawPrefix V₂.tree sign (Nat.le_of_lt j.isLt) β2 := by
    intro l
    have hmem := hN₂.2 sign ⟨l.val, lt_of_lt_of_le l.isLt (Nat.le_of_lt j.isLt)⟩
      (lt_trans l.isLt i0.isLt)
      (fun t : Fin l.val => π' ⟨t.val, lt_trans t.isLt (lt_trans l.isLt i0.isLt)⟩)
      (by intro t ht; exact congrArg π' (Fin.ext rfl))
    have hpre :
        (fun t : Fin l.val => β2 ⟨t.val, lt_trans t.isLt l.isLt⟩) =
        (fun t : Fin l.val => π' ⟨t.val, lt_trans t.isLt (lt_trans l.isLt i0.isLt)⟩) := by
      funext t
      exact congrArg π' (Fin.ext rfl)
    rw [hpre]
    exact hmem
  have hc1 : π i0 ∈ V₁.tree.children sign j β1 :=
    hN₁.2 sign j i0.isLt β1 (by intro l hl; exact congrArg π (Fin.ext rfl))
  have hc2 : π' i0 ∈ V₂.tree.children sign j β2 :=
    hN₂.2 sign j i0.isLt β2 (by intro l hl; exact congrArg π' (Fin.ext rfl))
  change a ∈ ⋃ p ∈ rawPrefixProductFiber V₁.tree V₂.tree sign (Nat.le_of_lt j.isLt) α,
    V₁.tree.children sign j p.1 + V₂.tree.children sign j p.2
  apply Set.mem_iUnion₂.mpr
  exact ⟨(β1, β2), ⟨hreach1, hreach2, hparent⟩, ⟨π i0, hc1, π' i0, hc2, hlast⟩⟩

/-- A label of length zero is the packet root. -/
private theorem zero_label_eq_root (j : Fin m) (μ : Space j.val) (hj : j.val = 0) :
    (⟨j.castSucc, μ⟩ : PacketLabel m) = PacketLabel.root m := by
  rcases j with ⟨j, hjm⟩
  dsimp only [Fin.val_mk] at hj
  subst j
  unfold PacketLabel.root
  apply Sigma.ext (by rfl)
  apply heq_of_eq
  funext i
  exact Fin.elim0 i

private theorem root_ne_product (p : Fin m) (μ : Space p.val) (hp : p.val ≠ 0) :
    PacketLabel.root m ≠ (⟨p.castSucc, μ⟩ : PacketLabel m) := by
  intro h
  have hv := congrArg (fun γ : PacketLabel m => γ.1.val) h
  simp only [PacketLabel.root, Fin.val_zero, Fin.val_castSucc] at hv
  exact hp hv.symm

/-- The single empty pair in the raw fiber at the packet root. -/
private def rawProductRootIndex (A B : RawCoefficientFamily Tag m n k b) (sign : Bool) :
    RawProductIndex A B sign (PacketLabel.root m).1 (PacketLabel.root m).2 :=
  ⟨((PacketLabel.root m).2, (PacketLabel.root m).2),
    (finite_rawPrefixProductFiber A.tree B.tree sign
      (Nat.le_of_lt_succ (PacketLabel.root m).1.isLt) (PacketLabel.root m).2).mem_toFinset.mpr
      ⟨reachableRawPrefix_zero _ _ _, reachableRawPrefix_zero _ _ _,
        by funext i; exact Fin.elim0 i⟩⟩

private theorem rawProductRootIndex_unique (A B : RawCoefficientFamily Tag m n k b)
    (sign : Bool)
    (q : RawProductIndex A B sign (PacketLabel.root m).1 (PacketLabel.root m).2) :
    q = rawProductRootIndex A B sign := by
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact Fin.elim0 i
  · funext i
    exact Fin.elim0 i

/-- At the root the raw fiber has one term, so the value is the product of the roots. -/
private theorem productRoot_value (V₁ V₂ : PacketAtlas Tag F n b) (sign : Bool)
    (R : (liftedRawProduct V₁.coefficientFamily V₂.coefficientFamily sign
      (PacketLabel.root m).1 (PacketLabel.root m).2).Representative)
    (x : ComplexSpace (n + k)) :
    (liftedRawProduct V₁.coefficientFamily V₂.coefficientFamily sign
      (PacketLabel.root m).1 (PacketLabel.root m).2).value R x =
      (V₁.raw sign (PacketLabel.root m)).value
        (R.left (rawProductRootIndex V₁.coefficientFamily V₂.coefficientFamily sign)) x *
      (V₂.raw sign (PacketLabel.root m)).value
        (R.right (rawProductRootIndex V₁.coefficientFamily V₂.coefficientFamily sign)) x := by
  classical
  let p0 := rawProductRootIndex V₁.coefficientFamily V₂.coefficientFamily sign
  change (∑ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign
      (PacketLabel.root m).1 (PacketLabel.root m).2,
    (V₁.raw sign ⟨(PacketLabel.root m).1, q.val.1⟩).value (R.left q) x *
      (V₂.raw sign ⟨(PacketLabel.root m).1, q.val.2⟩).value (R.right q) x) = _
  apply Finset.sum_eq_single p0
  · intro q _ hq
    exact False.elim (hq (rawProductRootIndex_unique
      V₁.coefficientFamily V₂.coefficientFamily sign q))
  · intro hq
    exact False.elim (hq (Finset.mem_univ _))

/-- Raw data of the product: the normal root is the product of the two roots, and every
other label sums the reachable raw fiber. -/
private def productAtlasRaw {p : Fin m} (π π' : Space p.val)
    (V₁ V₂ : PacketAtlas Tag F n b) (sign : Bool) (α : PacketLabel m) :
    LiftedFunction Tag (n + k) :=
  if α = (⟨p.castSucc, π + π'⟩ : PacketLabel m) then
    liftedMul (V₁.raw sign ⟨p.castSucc, π⟩) (V₂.raw sign ⟨p.castSucc, π'⟩)
  else
    liftedRawProduct V₁.coefficientFamily V₂.coefficientFamily sign α.1 α.2

/- Proof sketch. Tree `rawProductTree V₁.tree V₂.tree` (`rawProductTree_array`); raws
`liftedRawProduct` of the coefficient families, except `liftedMul` of the two roots at
`⟨p, π + π'⟩` (by `NormalAtlas` the fiber there is the single pair `(π, π')`, both
reachable). Central: `liftedMul` of the two centrals (holomorphic), covering the product
root (the fiber of the empty prefix is the single empty pair; when `p = 0` the root is
`⟨p, π + π'⟩`). Coefficients: `rawProduct_leaf_coefficient`. `terminal_identity` from the
factors' (leaf fibers). `absent_raw`: a child outside `rawProductChildren` has an empty fiber
(`rawProductChild_of_prefixFiber`), so the raw is the empty sum; the overridden root is a
reachable child. `raw_independent` from the factors' at the same level.
Model: `PacketCalculus/TailProductAtlas.lean`. -/
/-- The product atlas of two normal tail atlases. Source: 04-calculus.tex:245–268. -/
theorem productAtlas_exists {p : Fin m} {π π' : Space p.val} {V₁ V₂ : PacketAtlas Tag F n b}
    (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂) :
    ∃ V : PacketAtlas Tag F n b, V.tree = rawProductTree V₁.tree V₂.tree ∧
      (∀ sign, V.raw sign ⟨p.castSucc, π + π'⟩ =
        liftedMul (V₁.raw sign ⟨p.castSucc, π⟩) (V₂.raw sign ⟨p.castSucc, π'⟩)) ∧
      ∀ sign (d : Fin (m + 1)) (μ : Space d.val),
        (⟨d, μ⟩ : PacketLabel m) ≠ ⟨p.castSucc, π + π'⟩ →
          V.raw sign ⟨d, μ⟩ = liftedRawProduct V₁.coefficientFamily V₂.coefficientFamily sign d μ := by
  refine ⟨{
    tree := rawProductTree V₁.tree V₂.tree
    raw := productAtlasRaw π π' V₁ V₂
    raw_independent := by
      intro sign α
      by_cases hspec : α = (⟨p.castSucc, π + π'⟩ : PacketLabel m)
      · rw [hspec, productAtlasRaw, ite_eq_left rfl]
        exact liftedMul_independent
          (V₁.raw_independent sign ⟨p.castSucc, π⟩)
          (V₂.raw_independent sign ⟨p.castSucc, π'⟩)
      · rw [productAtlasRaw, ite_eq_right hspec]
        apply liftedRawProduct_independent
        · intro q
          exact V₁.raw_independent sign ⟨α.1, q.val.1⟩
        · intro q
          exact V₂.raw_independent sign ⟨α.1, q.val.2⟩
    central := liftedMul V₁.central V₂.central
    central_holomorphic := fun r =>
      ((V₁.central_holomorphic r.repF).mono Set.inter_subset_left).mul
        ((V₂.central_holomorphic r.repG).mono Set.inter_subset_right)
    root_coverage := by
      intro sign r x hx
      by_cases hp : p.val = 0
      · have hspec := zero_label_eq_root p (π + π') hp
        have hL := zero_label_eq_root p π hp
        have hR := zero_label_eq_root p π' hp
        revert r hx
        rw [productAtlasRaw, ite_eq_left hspec.symm, hL, hR]
        intro r hx
        have hx' : x ∈ (V₁.raw sign (PacketLabel.root m)).domain r.repF ∧
            x ∈ (V₂.raw sign (PacketLabel.root m)).domain r.repG := hx
        obtain ⟨s1⟩ := V₁.root_coverage sign r.repF x hx'.1
        obtain ⟨s2⟩ := V₂.root_coverage sign r.repG x hx'.2
        exact ⟨{
          representative := {
            lift := r.lift
            repF := s1.representative
            repG := s2.representative
            coherentF := s1.same_lift.trans r.coherentF
            coherentG := s2.same_lift.trans r.coherentG }
          contains := ⟨s1.contains, s2.contains⟩
          same_lift := rfl }⟩
      · have hne := root_ne_product p (π + π') hp
        revert r hx
        rw [productAtlasRaw, ite_eq_right hne]
        intro r hx
        let p0 := rawProductRootIndex V₁.coefficientFamily V₂.coefficientFamily sign
        have hxP := (r.mem_domain x).mp hx p0
        obtain ⟨s1⟩ := V₁.root_coverage sign (r.left p0) x hxP.1
        obtain ⟨s2⟩ := V₂.root_coverage sign (r.right p0) x hxP.2
        exact ⟨{
          representative := {
            lift := r.lift
            repF := s1.representative
            repG := s2.representative
            coherentF := s1.same_lift.trans (r.left_lift p0)
            coherentG := s2.same_lift.trans (r.right_lift p0) }
          contains := ⟨s1.contains, s2.contains⟩
          same_lift := rfl }⟩
    root_identity := by
      intro sign lift x r s
      by_cases hp : p.val = 0
      · have hspec := zero_label_eq_root p (π + π') hp
        have hL := zero_label_eq_root p π hp
        have hR := zero_label_eq_root p π' hp
        revert r s
        rw [productAtlasRaw, ite_eq_left hspec.symm, hL, hR]
        intro r s
        have hx : x ∈ (V₁.raw sign (PacketLabel.root m)).domain r.representative.repF ∧
            x ∈ (V₂.raw sign (PacketLabel.root m)).domain r.representative.repG := r.contains
        have h1 := V₁.root_identity sign lift x
          { representative := r.representative.repF
            contains := hx.1
            same_lift := r.representative.coherentF.trans r.same_lift }
          { representative := s.representative.repF
            contains := s.contains.1
            same_lift := s.representative.coherentF.trans s.same_lift }
        have h2 := V₂.root_identity sign lift x
          { representative := r.representative.repG
            contains := hx.2
            same_lift := r.representative.coherentG.trans r.same_lift }
          { representative := s.representative.repG
            contains := s.contains.2
            same_lift := s.representative.coherentG.trans s.same_lift }
        dsimp only [RepresentativeAt.value, liftedMul] at h1 h2 ⊢
        rw [h1, h2]
      · have hne := root_ne_product p (π + π') hp
        revert r s
        rw [productAtlasRaw, ite_eq_right hne]
        intro r s
        let p0 := rawProductRootIndex V₁.coefficientFamily V₂.coefficientFamily sign
        have hxP := (r.representative.mem_domain x).mp r.contains p0
        have h1 := V₁.root_identity sign lift x
          { representative := r.representative.left p0
            contains := hxP.1
            same_lift := (r.representative.left_lift p0).trans r.same_lift }
          { representative := s.representative.repF
            contains := s.contains.1
            same_lift := s.representative.coherentF.trans s.same_lift }
        have h2 := V₂.root_identity sign lift x
          { representative := r.representative.right p0
            contains := hxP.2
            same_lift := (r.representative.right_lift p0).trans r.same_lift }
          { representative := s.representative.repG
            contains := s.contains.2
            same_lift := s.representative.coherentG.trans s.same_lift }
        have hval := productRoot_value V₁ V₂ sign r.representative x
        dsimp only [RepresentativeAt.value, liftedMul] at h1 h2 ⊢
        rw [hval, h1, h2]
    coefficient := fun sign ν =>
      ordinaryCoefficientRewrite
        (rawProduct_leaf_coefficient V₁.coefficientFamily V₂.coefficientFamily sign ν).symm
        (ordinaryCoefficientSum fun q :
            RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign (Fin.last m) ν =>
          ordinaryCoefficientMul (V₁.coefficient sign q.val.1) (V₂.coefficient sign q.val.2))
    terminal_identity := by
      intro sign ν r x hx hord
      have hne : PacketLabel.leaf m ν ≠ (⟨p.castSucc, π + π'⟩ : PacketLabel m) := by
        intro h
        have hv := congrArg (fun γ : PacketLabel m => γ.1.val) h
        simp only [PacketLabel.leaf, Fin.val_last, Fin.val_castSucc] at hv
        exact absurd hv.symm (Nat.ne_of_lt p.isLt)
      revert r hx
      rw [productAtlasRaw, ite_eq_right hne]
      intro r hx
      have hdom := (r.mem_domain x).mp hx
      change (fun j => x (Fin.castAdd k j)) ∈
        ⋂ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign (Fin.last m) ν,
          (V₁.coefficient sign q.val.1).domain ∩ (V₂.coefficient sign q.val.2).domain at hord
      change (∑ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign (Fin.last m) ν,
        (V₁.raw sign (PacketLabel.leaf m q.val.1)).value (r.left q) x *
          (V₂.raw sign (PacketLabel.leaf m q.val.2)).value (r.right q) x) =
        ∑ q : RawProductIndex V₁.coefficientFamily V₂.coefficientFamily sign (Fin.last m) ν,
          (V₁.coefficient sign q.val.1).value (fun j => x (Fin.castAdd k j)) *
            (V₂.coefficient sign q.val.2).value (fun j => x (Fin.castAdd k j))
      apply Finset.sum_congr rfl
      intro q _
      have ho := mem_iInter.mp hord q
      exact congrArg₂ (· * ·)
        (V₁.terminal_identity sign q.val.1 (r.left q) x (hdom q).1 ho.1)
        (V₂.terminal_identity sign q.val.2 (r.right q) x (hdom q).2 ho.2)
    absent_raw := by
      intro sign j α a ha r x hx
      by_cases hspec : PacketLabel.child j α a = (⟨p.castSucc, π + π'⟩ : PacketLabel m)
      · exact False.elim (ha (special_child_mem hN₁ hN₂ sign j α a hspec))
      · revert r hx
        rw [productAtlasRaw, ite_eq_right hspec]
        intro r hx
        exact liftedRawProduct_absent V₁.coefficientFamily V₂.coefficientFamily
          sign j α a ha r x
  }, ?_, ?_, ?_⟩
  · rfl
  · intro sign
    show productAtlasRaw π π' V₁ V₂ sign ⟨p.castSucc, π + π'⟩ =
      liftedMul (V₁.raw sign ⟨p.castSucc, π⟩) (V₂.raw sign ⟨p.castSucc, π'⟩)
    rw [productAtlasRaw, ite_eq_left rfl]
  · intro sign d μ hne
    show productAtlasRaw π π' V₁ V₂ sign ⟨d, μ⟩ =
      liftedRawProduct V₁.coefficientFamily V₂.coefficientFamily sign d μ
    rw [productAtlasRaw, ite_eq_right hne]

end Hilbert16.OwningSymbols
