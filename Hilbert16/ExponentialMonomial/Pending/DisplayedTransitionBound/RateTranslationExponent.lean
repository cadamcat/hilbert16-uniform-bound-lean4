import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.BackgroundIncrementValue
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveExponentialTaylor
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.PositiveRoomExponent
import Hilbert16.ExponentialMonomial.Pending.TaylorRoomSeriesValue
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Actual triangular brackets as positive transition exponents -/

noncomputable section

open Classical
open scoped BigOperators

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- The triangular bracket is the positive exponent of a factor-free term. -/
def rateTranslationTerm {m k d : ℕ} (F : FlagSignature m k) (l : Fin m) : TaylorTerm m d :=
  ⟨1, [], Pi.single l 1, fun q => if l < q then -F.coefficient l q else 0⟩

/-- A later triangular bracket agrees with the actual exponent in both rooms. -/
theorem positiveRoomExponent_rateTranslationTerm
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m} (hnext : j.val + 1 < m)
    (l : Fin m) (hjl : j < l) (s : CurrentRoom C sign j)
    (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩) (x : ComplexSpace (n + k)) :
    positiveRoomExponent hnext (rateTranslationTerm F l) s S x =
      s.translationExponent S l x := by
  have hbg : (∑ q, ((rateTranslationTerm F l : TaylorTerm m j.val).background q : ℂ) *
      backgroundRoomIncrement hnext q s S x) = backgroundRoomIncrement hnext l s S x := by
    simp [rateTranslationTerm, Pi.single_apply]
  have hrate : (∑ q ∈ Finset.univ.filter (j < ·),
      ((rateTranslationTerm F l : TaylorTerm m j.val).rate q : ℂ) *
        (s.scaleValue q x - S.scaleValue q x)) =
      -(∑ q ∈ Finset.univ.filter (l < ·),
        (F.coefficient l q : ℂ) * (s.scaleValue q x - S.scaleValue q x)) := by
    rw [← Finset.sum_neg_distrib]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hlq : l < q
    · simp [rateTranslationTerm, hlq, lt_trans hjl hlq]
    · simp [rateTranslationTerm, hlq]
  unfold positiveRoomExponent
  rw [hbg, hrate]
  simp only [CurrentRoom.translationExponent, backgroundRoomIncrement]
  ring

/-- The actual next-band dependent scale is the legal outer base term used
by the formal descending expansion. -/
theorem dependentScale_value_eq_room
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m} (hnext : j.val + 1 < m)
    {terms : List (TaylorTerm m (j.val + 1))}
    (S : TaylorRoom C sign ⟨j.val + 1, hnext⟩ terms)
    (l : Fin m) (hjl : j < l) (hl : l ∉ Set.range F.freeNode)
    (x : ComplexSpace (n + k)) (hx : x ∈ S.domain) :
    (BandExpansion.dependentScale F l : TaylorTerm m (j.val + 1)).value (S.valuation x) =
      S.room.scaleValue l x := by
  have hsum : (∑ q ∈ Finset.univ.filter (fun q : Fin m => j.val + 1 ≤ q.val),
      (F.coefficient l q : ℂ) * S.room.scaleValue q x) =
      ∑ q, (F.coefficient l q : ℂ) * S.room.scaleValue q x := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro q _ hq
    have hqj : q ≤ l := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq
      rw [Fin.le_def]
      omega
    rw [F.triangular l q hqj]
    simp
  have hroom : x ∈ S.room.domain := ((S.mem_domain x).mp hx).1
  have hflag := (S.room.flag_equations x hroom).2 l hl
  simp only [BandExpansion.dependentScale, TaylorTerm.value, List.map_nil, List.prod_nil,
    _root_.mul_one, one_mul, Pi.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Complex.ofReal_neg,
    neg_mul, Finset.sum_neg_distrib, neg_neg, TaylorRoom.valuation]
  change Complex.exp ((C.background sign ⟨j.val + 1, hnext⟩ l).value
      (S.room.background l) x) * Complex.exp
      (∑ q ∈ Finset.univ.filter (fun q : Fin m => j.val + 1 ≤ q.val),
        (F.coefficient l q : ℂ) * S.room.scaleValue q x) = _
  rw [hsum, ← Complex.exp_add]
  change _ = Complex.exp ((C.logarithm sign ⟨j.val + 1, hnext⟩ l).value (S.room.logarithm l) x)
  rw [hflag]
  simp only [CurrentRoom.scaleValue]
  congr 1
  ring

end Hilbert16.ExponentialMonomial
