import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.Retest.FormalArray
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedLastExp
/-! # The finite coefficient arithmetic of a terminal background exponential -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols
open Set Classical Hilbert16.Blueprint
open private LeafCoef LeafCoef.germ LeafCoef.zero LeafCoef.const LeafCoef.add LeafCoef.mul LeafCoef.background
  LeafCoef.exp LeafCoef.listSum LeafSeries LeafSeries.support LeafSeries.coef LeafSeries.absent_germ
  LeafSeries.constant LeafSeries.scale LeafSeries.mulCoef LeafSeries.posPart LeafSeries.pairs
  LeafSeries.pairs_finite LeafSeries.mul LeafSeries.pow LeafSeries.Positive LeafSeries.exists_lower
  LeafSeries.pow_support_lower LeafSeries.locSum LeafSeries.exp LeafSeries.posPart_positive
  lastLeaf lastLeaf_self lastLeaf_ne lastBackgroundSeries lastExpSeries expGerm
  from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {i l : Fin m} {sign : Bool}

/-- The selected ordinary germ at an extracted terminal exponent. -/
def leafGermAt (X : LeafSeries C i l sign) (a : ℝ) : ComplexOrdinaryGerm b :=
  LeafCoef.germ (LeafSeries.coef X a)

theorem leafGermAt_absent (X : LeafSeries C i l sign) (a : ℝ) (absent : a ∉ LeafSeries.support X) :
    leafGermAt X a = 0 := LeafSeries.absent_germ X a absent

private theorem leafSum_germ (xs : List (LeafCoef C i l sign)) :
    LeafCoef.germ (LeafCoef.listSum C i l sign xs) = (xs.map LeafCoef.germ).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change LeafCoef.germ x + LeafCoef.germ (LeafCoef.listSum C i l sign xs) = _
    rw [ih,List.map_cons,List.sum_cons]

/-- The selected leaf product is the finite convolution of its actual
ordinary germs. -/
theorem leafMul_germ (X Y : LeafSeries C i l sign) (a : ℝ) :
    leafGermAt (LeafSeries.mul X Y) a = ∑ q ∈ (LeafSeries.pairs_finite X Y a).toFinset,
      leafGermAt X q.1 * leafGermAt Y q.2 := by
  change LeafCoef.germ (LeafCoef.listSum C i l sign _) = _
  rw [leafSum_germ,List.map_map]
  exact Finset.sum_map_toList _ _

/-- The actual local finite sum reads the selected finite range of germ
coefficients. -/
theorem leafLocSum_germ (X : ℕ → LeafSeries C i l sign) (δ : ℝ) (pos : 0 < δ)
    (bound : ∀ j a, a ∈ LeafSeries.support (X j) → (j : ℝ)*δ ≤ a) (a : ℝ) :
    leafGermAt (LeafSeries.locSum X δ pos bound) a =
      ∑ j ∈ Finset.range (⌊a/δ⌋₊+1), leafGermAt (X j) a := by
  change LeafCoef.germ (LeafCoef.listSum C i l sign _) = _
  rw [leafSum_germ,List.map_map]
  let f := fun j => leafGermAt (X j) a
  change ((List.range (⌊a/δ⌋₊+1)).map f).sum = ∑ j ∈ Finset.range (⌊a/δ⌋₊+1), f j
  generalize ⌊a/δ⌋₊+1 = N
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp

theorem leafConstant_germ (z : ℂ) (a : ℝ) :
    leafGermAt (LeafSeries.constant C i l sign z) a =
      if a = 0 then ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const else 0 := by
  classical
  change LeafCoef.germ (if a = 0 then LeafCoef.const C i l sign z else LeafCoef.zero C i l sign) = _
  by_cases h : a = 0
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem leafMulCoef_germ (X : LeafCoef C i l sign) (Y : LeafSeries C i l sign) (a : ℝ) :
    leafGermAt (LeafSeries.mulCoef X Y) a = LeafCoef.germ X * leafGermAt Y a := by
  classical
  change LeafCoef.germ (if a ∈ LeafSeries.support Y then LeafCoef.mul X (LeafSeries.coef Y a) else LeafCoef.zero C i l sign) = _
  by_cases ha : a ∈ LeafSeries.support Y
  · rw [if_pos ha]; rfl
  · rw [if_neg ha]
    have absent : leafGermAt Y a = 0 := LeafSeries.absent_germ Y a ha
    rw [absent,mul_zero]
    rfl

theorem leafScale_germ (z : ℂ) (Y : LeafSeries C i l sign) (a : ℝ) :
    leafGermAt (LeafSeries.scale z Y) a =
      ComplexOrdinaryGerm.ofFun (fun _ : Space n => z) analyticAt_const * leafGermAt Y a := by
  exact leafMulCoef_germ (LeafCoef.const C i l sign z) Y a

theorem leafPosPart_germ (X : LeafSeries C i l sign) (a : ℝ) :
    leafGermAt (LeafSeries.posPart X) a = if a = 0 then 0 else leafGermAt X a := by
  classical
  change LeafCoef.germ (if a = 0 then LeafCoef.zero C i l sign else LeafSeries.coef X a) = _
  by_cases h : a = 0
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

/-- The final-band background series retains the exact original terminal
coefficient at each exponent. An absent child has a zero array entry. -/
theorem lastBackground_germ (C : PacketCore Tag F n b) (i l : Fin m) (sign : Bool) (a : ℝ) :
    leafGermAt (lastBackgroundSeries C i l sign) a =
      ((C.backgroundAtlas l).tree.array sign).coeff (exponentOfCoordinates m (lastLeaf i a)) := by
  classical
  by_cases ha : a ∈ (C.backgroundAtlas l).tree.children sign i 0
  · change LeafCoef.germ (if a ∈ (C.backgroundAtlas l).tree.children sign i 0 then
        LeafCoef.background C i l sign a else LeafCoef.zero C i l sign) = _
    rw [if_pos ha]
    rfl
  · have absent : a ∉ LeafSeries.support (lastBackgroundSeries C i l sign) := ha
    change LeafCoef.germ (LeafSeries.coef (lastBackgroundSeries C i l sign) a) = _
    rw [LeafSeries.absent_germ _ _ absent]
    symm
    apply (C.backgroundAtlas l).tree.absent_leaf sign (lastLeaf i a) i
    rw [lastLeaf_self]
    have prefixEq : PacketLabel.takePrefix (lastLeaf i a) i = 0 := by
      funext j
      apply lastLeaf_ne
      intro h
      have := congrArg Fin.val h
      exact (Nat.ne_of_lt j.isLt) this
    rwa [prefixEq]

#print axioms leafMul_germ
#print axioms leafLocSum_germ
#print axioms lastBackground_germ

end Hilbert16.OwningSymbols
