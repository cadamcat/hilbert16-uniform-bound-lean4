import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RawTaylorFibers
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.CleanRoom.GraphArrays
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The formal graph array is the recursion over ordinary germs

Over the ring of ordinary germs, with the arrays of the equations and of the derivative symbols of the frame, the
recursion of the coefficient rules is the formal graph array: its coefficient at an exponent is the zero coefficient
after one step at each node, pulled back along the ordinary limit.
Source: `04-calculus.tex:1018–1049,1068–1076,1090–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

theorem headSlice_owning (T : PacketTree m (n + q) (Fin.append b u)) (sign : Bool) (j : Fin m) (a : ℝ) :
    owningSliceArray T sign j a = headSlice j a (T.array sign) := by
  refine CoefficientArray.toHahnSeries_injective (HahnSeries.ext (funext fun ν => ?_))
  rw [owningSliceArray_series, owningSlice_coeff]
  change _ = (headSlice j a (T.array sign)).coeff ν
  conv_rhs => rw [← exponentOfCoordinates_coordinates m ν]
  rw [headSlice_coeff]
  rfl

/-- The coefficient rules over the ring of ordinary germs.
Source: `04-calculus.tex:356–402,1018–1049`. -/
def formalRules (symbols : OwningDerivativeSymbols S.context) (sign : Bool) :
    ArrayRules m q (ComplexOrdinaryGerm (Fin.append b u)) where
  scalar := tailScalarGermHom _
  deriv i c := tailScalarGerm _ (1 / 2) * (coefficientSlotDerivative (unknownDerivativeSlot n k i false) c -
    tailScalarGerm _ Complex.I * coefficientSlotDerivative (unknownDerivativeSlot n k i true) c)
  deriv_zero i := by simp
  symbol j i := CoefficientArray.constantHom m _ (tailScalarGerm _ (1 / 2)) *
    ((symbols j (unknownDerivativeSlot n k i false)).atlas.tree.array sign -
      CoefficientArray.constantHom m _ (tailScalarGerm _ Complex.I) *
        (symbols j (unknownDerivativeSlot n k i true)).atlas.tree.array sign)
  equation i := (P.equation i).tree.array sign
  inverse j r l := (formalOwningInverseArray symbols sign j r l).val
  seeds j := fullOwningSeeds P sign j

variable (symbols : OwningDerivativeSymbols S.context) (sign : Bool)

theorem formalRules_D (i : Fin q) (X : CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u))) :
    (formalRules symbols sign).D i X = unknownWirtingerArrayDerivative symbols i sign X := by
  have weight (j : Fin m) : weightArray (tailScalarGermHom (Fin.append b u)) j X = exponentWeightArray j X := rfl
  have map : mapArray ((formalRules symbols sign).deriv i) ((formalRules symbols sign).deriv_zero i) X =
      CoefficientArray.constantHom m _ (tailScalarGerm _ (1 / 2)) *
        (slotDerivativeArray (unknownDerivativeSlot n k i false) X -
          CoefficientArray.constantHom m _ (tailScalarGerm _ Complex.I) *
            slotDerivativeArray (unknownDerivativeSlot n k i true) X) := by
    refine CoefficientArray.ext (funext fun ν => ?_)
    rw [coeff_const_mul, sub_eq_add_neg, CoefficientArray.coeff_add, CoefficientArray.coeff_neg]
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [coeff_const_mul, ← sub_eq_add_neg]
    rfl
  unfold ArrayRules.D unknownWirtingerArrayDerivative unknownSlotArrayDerivative
  rw [map]
  simp only [formalRules, mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [weight]
  have e1 : ∑ x, exponentWeightArray x X * (CoefficientArray.constantHom m _ (tailScalarGerm _ (1 / 2)) *
      (symbols x (unknownDerivativeSlot n k i false)).atlas.tree.array sign) =
        ∑ x, CoefficientArray.constantHom m _ (tailScalarGerm _ (1 / 2)) * (exponentWeightArray x X *
          (symbols x (unknownDerivativeSlot n k i false)).atlas.tree.array sign) :=
    Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x, exponentWeightArray x X * (CoefficientArray.constantHom m _ (tailScalarGerm _ (1 / 2)) *
      (CoefficientArray.constantHom m _ (tailScalarGerm _ Complex.I) *
        (symbols x (unknownDerivativeSlot n k i true)).atlas.tree.array sign)) =
        ∑ x, CoefficientArray.constantHom m _ (tailScalarGerm _ (1 / 2)) *
          (CoefficientArray.constantHom m _ (tailScalarGerm _ Complex.I) * (exponentWeightArray x X *
            (symbols x (unknownDerivativeSlot n k i true)).atlas.tree.array sign)) :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2]
  ring

theorem formalRules_jet (w : List (Fin q)) (X : CoefficientArray m (ComplexOrdinaryGerm (Fin.append b u))) :
    (formalRules symbols sign).jet w X = unknownArrayJet symbols sign w X := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [ArrayRules.jet, ih, formalRules_D, unknownArrayJet]

theorem formalRules_atom (j : Fin m) (t : OwningTaylorAtom q) :
    (formalRules symbols sign).atom j t = (formalOwningAtomArray symbols sign j t).val := by
  cases t with
  | inverse r l => rfl
  | tensor a h color r =>
    change _ = (formalOwningTensorArray symbols sign j a h color r).val
    unfold formalOwningTensorArray
    by_cases z : a = 0 ∧ h = 0
    · rw [ArrayRules.atom_constant _ j z, dite_eq_left z]
      rfl
    · rw [ArrayRules.atom_tensor _ j z, dite_eq_right z, formalRules_jet]
      change _ = CoefficientArray.constantHom m _ (tailScalarGerm _ (1 / (h.factorial : ℂ))) *
        unknownArrayJet symbols sign (List.ofFn color) (owningSliceArray (P.equation r).tree sign j a)
      rw [headSlice_owning]
      rfl

theorem formalRules_correction (j : Fin m) (g : ℝ) (r : Fin q) :
    (formalRules symbols sign).correction j g r = (formalOwningCorrectionArray symbols sign j g r).val := by
  have := MvPolynomial.hom_eval₂ (owningCoefficientPolynomial (fullOwningSeeds P sign j) (owningExponent g) r)
    (formalOwningScalarArrayHom (n := n) (q := q) (b := b) (u := u) j)
    (Retest.zeroBeforeArraySubring m (j.val + 1) (ComplexOrdinaryGerm (Fin.append b u))).subtype
    (formalOwningAtomArray symbols sign j)
  refine Eq.trans ?_ this.symm
  unfold ArrayRules.correction
  congr 1
  funext t
  exact formalRules_atom symbols sign j t

theorem formalRules_step (T : PacketTree m (n + q) (Fin.append b u)) (j : Fin m) (a : ℝ) :
    (formalRules symbols sign).step j a (T.array sign) = pureRawTaylorArray symbols T j sign a := by
  have fin (M : ℝ) := T.children_left_finite sign j 0 M
  have sub : heads j (T.array sign) ⊆ T.children sign j 0 := fun a ha => by
    by_contra out
    refine ha ?_
    rw [← headSlice_owning]
    exact owningSliceArray_absent T sign j a out
  rw [ArrayRules.step_eq _ j a _ fin sub]
  have same : collisions fin ((formalRules symbols sign).seeds j) a =
      rawOwningTaylorFiber T (fullOwningSeeds P sign j) sign j 0 a := by
    ext p
    rw [mem_collisions, mem_rawOwningTaylorFiber, Collision.total_eq]
    rfl
  rw [same]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun color _ => ?_
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) (Finset.prod_congr rfl fun t _ => ?_)
  · rw [formalRules_jet, headSlice_owning]
  · exact formalRules_correction symbols sign j _ _

variable (limit : OrdinaryImplicitLimit P)

/-- The coefficients of the formal graph array are the zero coefficients after one step at each node, pulled back
along the ordinary limit. Source: `04-calculus.tex:1086–1105`. -/
theorem pureGraphArray_run (T : PacketTree m (n + q) (Fin.append b u)) (ν : Space m) :
    ((pureGraphArray symbols limit T 0).array sign).coeff (exponentOfCoordinates m ν) =
      limit.pullback (((formalRules symbols sign).run ν 0 m (T.array sign)).coeff 0) := by
  have general (r : ℕ) : ∀ (T : PacketTree m (n + q) (Fin.append b u)) (s : ℕ) (hs : s + r = m) (ν : Space m),
      (∀ l : Fin m, l.val < s → ν l = 0) →
      ((pureGraphArray symbols limit T ⟨s, by omega⟩).array sign).coeff (exponentOfCoordinates m ν) =
        limit.pullback (((formalRules symbols sign).run ν s r (T.array sign)).coeff 0) := by
    induction r with
    | zero =>
      intro T s hs ν before
      obtain rfl : s = m := hs
      have zero : ν = 0 := funext fun l => before l l.isLt
      subst zero
      change ((pureGraphArray symbols limit T (Fin.last s)).array sign).coeff _ = _
      rw [pureGraphArray_terminal, exponentOfCoordinates_zero, CoefficientArray.coeff_constantHom]
      simp [ArrayRules.run]
    | succ r ih =>
      intro T s hs ν before
      have lt : s < m := by omega
      change ((pureGraphArray symbols limit T (Fin.castSucc ⟨s, lt⟩)).array sign).coeff _ = _
      rw [pureGraphArray_graft]
      have next := ih (pureRawTaylorTree symbols T ⟨s, lt⟩ (ν ⟨s, lt⟩)) (s + 1) (by omega)
        (Function.update ν ⟨s, lt⟩ 0) fun l hl => by
          by_cases e : l = ⟨s, lt⟩
          · rw [e, Function.update_self]
          · rw [Function.update_of_ne e]
            exact before l (by
              have : l.val ≠ s := fun h => e (Fin.ext h)
              omega)
      refine next.trans ?_
      congr 2
      change _ = (formalRules symbols sign).run ν (s + 1) r _
      rw [dite_eq_left lt, formalRules_step]
      exact (formalRules symbols sign).run_congr (s + 1) r _ fun l h1 _ =>
        Function.update_of_ne (fun e => by rw [e] at h1; simp at h1) _ _
  exact general m T 0 (by omega) ν fun l hl => (Nat.not_lt_zero _ hl).elim

#print axioms pureGraphArray_run

end Hilbert16.CleanRoom.Series
