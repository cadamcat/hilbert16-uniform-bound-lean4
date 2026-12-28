import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.SymbolJets
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
/-! # Jets of derivative raws at one lifted point

The jet of a lifted function at a lifted point does not depend on the representative read there. Sums, products,
constants, independent derivatives and raw products of lifted functions have the jets of their parts at that point. A
derivative raw is the slot derivative of the raw plus, beyond the owning band, the exponent-weighted raw products with
the owning symbols; so its jet at a lifted point is the jet of the raw at the extended word plus the Leibniz sums of
the weighted raws with the symbols over the finite fibers. Read backwards, this gives the derivative of a raw from the
raw of the derivative and products with fewer derivatives on the raws.
Source: `04-calculus.tex:245–313,356–402,513–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
open scoped BigOperators

section Germs

variable {Tag : Type} {d : ℕ}

open Classical in
/-- The jet of a lifted function at a lifted point, read on any representative there, and zero when there is none. -/
def germJet (g : LiftedFunction Tag d) (t : Tag) (x : ComplexSpace d) (w : List (ComplexDerivativeSlot d)) : ℂ :=
  if h : Nonempty (RepresentativeAt g t x) then complexIndependentJet w (g.value h.some.representative) x else 0

theorem germJet_eq {g : LiftedFunction Tag d} {t : Tag} {x : ComplexSpace d} (r : RepresentativeAt g t x)
    (w : List (ComplexDerivativeSlot d)) : germJet g t x w = complexIndependentJet w (g.value r.representative) x := by
  unfold germJet
  rw [dif_pos ⟨r⟩]
  exact representative_jet_eq g _ r w

/-- The jets of a sum at a lifted point are the sums of the jets. -/
theorem germJet_liftedAdd {F G : LiftedFunction Tag d} {t : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt (liftedAdd F G) t x) (w : List (ComplexDerivativeSlot d)) :
    germJet (liftedAdd F G) t x w = germJet F t x w + germJet G t x w := by
  let rF : RepresentativeAt F t x :=
    ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩
  let rG : RepresentativeAt G t x :=
    ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩
  rw [germJet_eq r, germJet_eq rF, germJet_eq rG]
  exact complexIndependentJet_add_all w (F.value rF.representative) (G.value rG.representative) _
    ((liftedAdd F G).domain_open r.representative)
    (fun u y hy => smooth_jets_differentiable _ _ (F.domain_open _) (F.smooth _) u y hy.1)
    (fun u y hy => smooth_jets_differentiable _ _ (G.domain_open _) (G.smooth _) u y hy.2) x r.contains

/-- The jets of a product at a lifted point are the Leibniz sums of the jets. -/
theorem germJet_liftedMul {f g : LiftedFunction Tag d} {t : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt (liftedMul f g) t x) (w : List (ComplexDerivativeSlot d)) :
    germJet (liftedMul f g) t x w =
      ((wordSplits w).map fun s => germJet f t x s.1 * germJet g t x s.2).sum := by
  let rf : RepresentativeAt f t x :=
    ⟨r.representative.repF, r.contains.1, r.representative.coherentF.trans r.same_lift⟩
  let rg : RepresentativeAt g t x :=
    ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩
  rw [germJet_eq r]
  simp only [germJet_eq rf, germJet_eq rg]
  exact complexIndependentJet_mul_all_explicit w (f.value rf.representative) (g.value rg.representative) _
    ((liftedMul f g).domain_open r.representative)
    (fun u y hy => smooth_jets_differentiable _ _ (f.domain_open _) (f.smooth _) u y hy.1)
    (fun u y hy => smooth_jets_differentiable _ _ (g.domain_open _) (g.smooth _) u y hy.2) x r.contains

/-- A constant has its value as jet at the empty word and no other jets. -/
theorem germJet_liftedConstant (c : ℂ) (t : Tag) (x : ComplexSpace d) (w : List (ComplexDerivativeSlot d)) :
    germJet (liftedConstant Tag d c) t x w = if w = [] then c else 0 := by
  rw [germJet_eq (⟨t, Set.mem_univ x, rfl⟩ : RepresentativeAt (liftedConstant Tag d c) t x)]
  split_ifs with hw
  · subst hw
    rfl
  · exact complexIndependentJet_const w c x hw

/-- A constant factor passes through the jets at a lifted point. -/
theorem germJet_constMul {g : LiftedFunction Tag d} (c : ℂ) {t : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt (liftedMul (liftedConstant Tag d c) g) t x) (w : List (ComplexDerivativeSlot d)) :
    germJet (liftedMul (liftedConstant Tag d c) g) t x w = c * germJet g t x w := by
  let rg : RepresentativeAt g t x :=
    ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩
  rw [germJet_eq r, germJet_eq rg]
  exact complexIndependentJet_const_mul w c (g.value rg.representative) _
    ((liftedMul (liftedConstant Tag d c) g).domain_open r.representative)
    (fun u y hy => smooth_jets_differentiable (fun y => c * g.value rg.representative y) _
      (g.domain_open rg.representative) ((contDiffOn_const (c := c)).mul (g.smooth _)) u y hy.2)
    (fun u y hy => smooth_jets_differentiable _ _ (g.domain_open _) (g.smooth _) u y hy.2) x r.contains

/-- An independent derivative of a lifted function has the jets of the function at the extended words. -/
theorem germJet_liftedIndependentJet {g : LiftedFunction Tag d} (inner : List (ComplexDerivativeSlot d))
    {t : Tag} {x : ComplexSpace d} (r : RepresentativeAt (liftedIndependentJet g inner) t x)
    (w : List (ComplexDerivativeSlot d)) :
    germJet (liftedIndependentJet g inner) t x w = germJet g t x (w ++ inner) := by
  let rg : RepresentativeAt g t x := ⟨r.representative, r.contains, r.same_lift⟩
  rw [germJet_eq r, germJet_eq rg]
  exact complexIndependentJet_append' w inner (g.value rg.representative) x

/-- The jets of a right fold of sums ending in zero are the sums of the jets. -/
theorem germJet_foldr_add {ι : Type} (P : ι → LiftedFunction Tag d) (qs : List ι) {t : Tag} {x : ComplexSpace d}
    (r : RepresentativeAt (qs.foldr (fun q acc => liftedAdd (P q) acc) (liftedConstant Tag d 0)) t x)
    (w : List (ComplexDerivativeSlot d)) :
    germJet (qs.foldr (fun q acc => liftedAdd (P q) acc) (liftedConstant Tag d 0)) t x w =
      (qs.map fun q => germJet (P q) t x w).sum := by
  induction qs with
  | nil =>
    simp only [List.foldr_nil, List.map_nil, List.sum_nil]
    rw [germJet_liftedConstant]
    split_ifs <;> rfl
  | cons q qs ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons] at r ⊢
    rw [germJet_liftedAdd r]
    let rest : RepresentativeAt (qs.foldr (fun q acc => liftedAdd (P q) acc) (liftedConstant Tag d 0)) t x :=
      ⟨r.representative.repG, r.contains.2, r.representative.coherentG.trans r.same_lift⟩
    rw [ih rest]

end Germs

section RawProducts

variable {Tag : Type} {m n k : ℕ} {b : Space n}

/-- The jets of a raw product at a lifted point are the Leibniz sums over its finite fiber. -/
theorem germJet_liftedRawProduct (A B : RawCoefficientFamily Tag m n k b) (sign : Bool) (e : Fin (m + 1))
    (μ : Space e.val) {t : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt (liftedRawProduct A B sign e μ) t x) (w : List (ComplexDerivativeSlot (n + k))) :
    germJet (liftedRawProduct A B sign e μ) t x w =
      ∑ p : RawProductIndex A B sign e μ,
        ((wordSplits w).map fun s =>
          germJet (A.raw sign ⟨e, p.val.1⟩) t x s.1 * germJet (B.raw sign ⟨e, p.val.2⟩) t x s.2).sum := by
  classical
  set R := r.representative with hR
  have hmem := (R.mem_domain x).mp r.contains
  let rl (p : RawProductIndex A B sign e μ) : RepresentativeAt (A.raw sign ⟨e, p.val.1⟩) t x :=
    ⟨R.left p, (hmem p).1, (R.left_lift p).trans r.same_lift⟩
  let rr (p : RawProductIndex A B sign e μ) : RepresentativeAt (B.raw sign ⟨e, p.val.2⟩) t x :=
    ⟨R.right p, (hmem p).2, (R.right_lift p).trans r.same_lift⟩
  set Fp : RawProductIndex A B sign e μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (A.raw sign ⟨e, p.val.1⟩).value (R.left p) y
  set Gp : RawProductIndex A B sign e μ → ComplexSpace (n + k) → ℂ :=
    fun p y => (B.raw sign ⟨e, p.val.2⟩).value (R.right p) y
  have hD : IsOpen R.domain := R.domain_open
  have hFdiff (p : RawProductIndex A B sign e μ) (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k))
      (hy : y ∈ R.domain) : DifferentiableAt ℝ (complexIndependentJet u (Fp p)) y :=
    smooth_jets_differentiable _ _ ((A.raw sign ⟨e, p.val.1⟩).domain_open (R.left p))
      ((A.raw sign ⟨e, p.val.1⟩).smooth (R.left p)) u y (((R.mem_domain y).mp hy p).1)
  have hGdiff (p : RawProductIndex A B sign e μ) (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k))
      (hy : y ∈ R.domain) : DifferentiableAt ℝ (complexIndependentJet u (Gp p)) y :=
    smooth_jets_differentiable _ _ ((B.raw sign ⟨e, p.val.2⟩).domain_open (R.right p))
      ((B.raw sign ⟨e, p.val.2⟩).smooth (R.right p)) u y (((R.mem_domain y).mp hy p).2)
  have hprod : ∀ p ∈ (Finset.univ : Finset (RawProductIndex A B sign e μ)),
      ∀ (u : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)), y ∈ R.domain →
        DifferentiableAt ℝ (complexIndependentJet u (fun z => Fp p z * Gp p z)) y := by
    intro p _ u y hy
    exact smooth_jets_differentiable (fun z => Fp p z * Gp p z) R.domain hD
      ((((A.raw sign ⟨e, p.val.1⟩).smooth (R.left p)).mono
          (fun s hs => ((R.mem_domain s).mp hs p).1)).mul
        (((B.raw sign ⟨e, p.val.2⟩).smooth (R.right p)).mono
          (fun s hs => ((R.mem_domain s).mp hs p).2))) u y hy
  rw [germJet_eq r]
  have hval : (liftedRawProduct A B sign e μ).value R = fun y => ∑ p : RawProductIndex A B sign e μ, Fp p y * Gp p y :=
    rfl
  rw [hval, complexIndependentJet_finsum Finset.univ (fun p y => Fp p y * Gp p y) R.domain hD hprod w x r.contains]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [complexIndependentJet_mul_all_explicit w (Fp p) (Gp p) R.domain hD (hFdiff p) (hGdiff p) x r.contains]
  simp only [germJet_eq (rl p), germJet_eq (rr p)]
  try rfl

end RawProducts

section Derivative

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Classical in
/-- At a lifted point, the exponent-weighted raw has the weight times the jets of the raw on the live labels and no
jets elsewhere. -/
theorem germJet_weightFamily (V : PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) (q : Fin m) (sign : Bool)
    (α : PacketLabel m) {t : Tag} {x : ComplexSpace (n + k)}
    (r : RepresentativeAt ((weightFamily V p π q).raw sign α) t x) (w : List (ComplexDerivativeSlot (n + k))) :
    germJet ((weightFamily V p π q).raw sign α) t x w =
      if h : q.val < α.1.val ∧ UnderPrefix p π α then ((α.2 ⟨q.val, h.1⟩ : ℝ) : ℂ) * germJet (V.raw sign α) t x w
      else 0 := by
  classical
  have hraw : (weightFamily V p π q).raw sign α =
      if h : q.val < α.1.val ∧ UnderPrefix p π α then
        liftedMul (liftedConstant Tag (n + k) ((α.2 ⟨q.val, h.1⟩ : ℝ) : ℂ)) (V.raw sign α)
      else liftedConstant Tag (n + k) 0 := rfl
  by_cases h : q.val < α.1.val ∧ UnderPrefix p π α
  · rw [dif_pos h]
    have heq : (weightFamily V p π q).raw sign α =
        liftedMul (liftedConstant Tag (n + k) ((α.2 ⟨q.val, h.1⟩ : ℝ) : ℂ)) (V.raw sign α) := by
      rw [hraw, dif_pos h]
    rw [← germJet_constMul _ (heq ▸ r) w, heq]
  · rw [dif_neg h]
    have heq : (weightFamily V p π q).raw sign α = liftedConstant Tag (n + k) 0 := by
      rw [hraw, dif_neg h]
    rw [heq, germJet_liftedConstant]
    split_ifs <;> rfl

open Classical in
/-- At a lifted point, a symbol raw under the zero prefix of its band has its jets, and no jets elsewhere. -/
theorem germJet_prefixFamily (V : PacketAtlas Tag F n b) (q : Fin m) (sign : Bool) (α : PacketLabel m) {t : Tag}
    {x : ComplexSpace (n + k)} (w : List (ComplexDerivativeSlot (n + k))) :
    germJet ((prefixFamily V q 0).raw sign α) t x w = if UnderPrefix q 0 α then germJet (V.raw sign α) t x w else 0 := by
  classical
  have hraw : (prefixFamily V q 0).raw sign α =
      if UnderPrefix q 0 α then V.raw sign α else liftedConstant Tag (n + k) 0 := rfl
  by_cases h : UnderPrefix q 0 α
  · rw [if_pos h, hraw, if_pos h]
  · rw [if_neg h, hraw, if_neg h, germJet_liftedConstant]
    split_ifs <;> rfl

open Classical in
/-- At a lifted point of a derivative raw, its jet is the jet of the raw at the extended word on a reachable prefix,
plus, beyond the owning band, the jets of the weighted raw products with the owning symbols.
Source: `04-calculus.tex:245–313,387–402,513–520`. -/
theorem germJet_derivRaw (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b) (p : Fin m)
    (π : Space p.val) (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) (α : PacketLabel m) {t : Tag}
    {x : ComplexSpace (n + k)} (r : RepresentativeAt (derivRaw V S p π slot sign α) t x)
    (w : List (ComplexDerivativeSlot (n + k))) :
    germJet (derivRaw V S p π slot sign α) t x w =
      (if reachableRawPrefix V.tree sign (Nat.lt_succ_iff.mp α.1.isLt) α.2 then
          germJet (V.raw sign α) t x (w ++ [slot]) else 0) +
        if α.1.val ≤ p.val then 0 else
          (((bandsFrom p).toList.filter fun q => q.val < α.1.val).map fun q =>
            germJet (liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2) t x w).sum := by
  have slotTerm (rs : RepresentativeAt (derivSlotTerm V slot sign α) t x) :
      germJet (derivSlotTerm V slot sign α) t x w =
        if reachableRawPrefix V.tree sign (Nat.lt_succ_iff.mp α.1.isLt) α.2 then
          germJet (V.raw sign α) t x (w ++ [slot]) else 0 := by
    by_cases hr : reachableRawPrefix V.tree sign (Nat.lt_succ_iff.mp α.1.isLt) α.2
    · have heq : derivSlotTerm V slot sign α = liftedIndependentJet (V.raw sign α) [slot] := by
        rw [derivSlotTerm, if_pos hr]
      rw [if_pos hr, ← germJet_liftedIndependentJet [slot] (heq ▸ rs) w, heq]
    · have heq : derivSlotTerm V slot sign α = liftedConstant Tag (n + k) 0 := by
        rw [derivSlotTerm, if_neg hr]
      rw [if_neg hr, heq, germJet_liftedConstant]
      split_ifs <;> rfl
  by_cases hle : α.1.val ≤ p.val
  · have heq : derivRaw V S p π slot sign α = derivSlotTerm V slot sign α := by
      rw [derivRaw, if_pos hle]
    rw [if_pos hle, add_zero, heq]
    exact slotTerm (heq ▸ r)
  · have heq : derivRaw V S p π slot sign α =
        liftedAdd (derivSlotTerm V slot sign α) (mixedRaw V S p π sign α) := by
      rw [derivRaw, if_neg hle]
    rw [if_neg hle, heq]
    let r' := heq ▸ r
    rw [germJet_liftedAdd r' w]
    let rs : RepresentativeAt (derivSlotTerm V slot sign α) t x :=
      ⟨r'.representative.repF, r'.contains.1, r'.representative.coherentF.trans r'.same_lift⟩
    let rm : RepresentativeAt (mixedRaw V S p π sign α) t x :=
      ⟨r'.representative.repG, r'.contains.2, r'.representative.coherentG.trans r'.same_lift⟩
    rw [slotTerm rs]
    congr 1
    exact germJet_foldr_add (fun q => liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0) sign α.1 α.2)
      _ rm w

end Derivative

#print axioms germJet_eq
#print axioms germJet_liftedAdd
#print axioms germJet_liftedMul
#print axioms germJet_liftedConstant
#print axioms germJet_constMul
#print axioms germJet_liftedIndependentJet
#print axioms germJet_foldr_add
#print axioms germJet_liftedRawProduct
#print axioms germJet_weightFamily
#print axioms germJet_prefixFamily
#print axioms germJet_derivRaw

section Evaluations

variable {Tag : Type} {d : ℕ}

/-- An evaluation has a representative at its lift at every point of its domain. -/
theorem evaluation_rep {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D) : Nonempty (RepresentativeAt g E.lift (input z)) := by
  obtain ⟨W, s, _, hWz, htag, hlocal⟩ := E.locally_represented z hz
  exact ⟨⟨s, (hlocal z ⟨hWz, hz⟩).1, htag⟩⟩

/-- The jets of an evaluation at a point of its domain are the jets of the lifted function at its lift and input. -/
theorem evaluation_jet_eq_germJet {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D) (w : List (ComplexDerivativeSlot d)) :
    E.jet w z = germJet g E.lift (input z) w := by
  obtain ⟨r⟩ := evaluation_rep E hz
  rw [germJet_eq r]
  exact evaluation_jet_at_representative E hz r w

end Evaluations

#print axioms evaluation_rep
#print axioms evaluation_jet_eq_germJet

end Hilbert16.CleanRoom
