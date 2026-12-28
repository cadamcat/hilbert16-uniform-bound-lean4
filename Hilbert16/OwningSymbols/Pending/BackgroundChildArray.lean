import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Background child trees at absent children

Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:141–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `funext sign`, then coefficientwise (`Retest.CoefficientArray` ext).
Rewrite with `hA`; in the `else` branch the coefficient is `0`. In the `then`
branch set `ν' := exponentCoordinates m ν`: the prefix condition gives `ν' j = 0`
for `j < i` and `ν' i = a` (`childPrefix`, `Fin.snoc`, `Fin.lastCases`), so
`PacketLabel.takePrefix ν' i = 0` and `ν' i ∉ children sign i 0` by `ha`. Then
`(C.backgroundAtlas l).tree.absent_leaf sign ν' i` and
`exponentOfCoordinates_coordinates` give the zero coefficient. -/
private theorem childPrefix_last (i : Fin m) (a : ℝ) :
    childPrefix i a (Fin.last i.val) = a := by
  simp [childPrefix]

private theorem childPrefix_castSucc (i : Fin m) (a : ℝ) (k : Fin i.val) :
    childPrefix i a (Fin.castSucc k) = 0 := by
  simp [childPrefix]

/-- Under an absent child, the restricted background tree vanishes.
Source: 03-separation.tex:62–76,238–253. -/
theorem backgroundChild_array_zero (C : PacketCore Tag F n b) (l i : Fin m)
    (hi : i.val + 1 < m) (a : ℝ)
    (ha : ∀ sign, a ∉ (C.backgroundAtlas l).tree.children sign i 0)
    (A : PairedArray m n b)
    (hA : ∀ sign ν, (A sign).coeff ν =
      if ∀ (j : Fin m) (hj : j.val < (⟨i.val + 1, hi⟩ : Fin m).val),
          exponentCoordinates m ν j = childPrefix i a ⟨j.val, hj⟩ then
        ((C.backgroundAtlas l).tree.array sign).coeff ν
      else 0) :
    A = 0 := by
  funext sign
  apply Retest.CoefficientArray.ext
  funext ν
  rw [hA]
  split_ifs with hcond
  · have hi_lt : i.val < (⟨i.val + 1, hi⟩ : Fin m).val := Nat.lt_succ_self i.val
    have h_coord_i : exponentCoordinates m ν i = a := by
      have h1 := hcond i hi_lt
      have h_last : (⟨i.val, hi_lt⟩ : Fin (i.val + 1)) = Fin.last i.val := rfl
      rw [h_last] at h1
      rw [childPrefix_last] at h1
      exact h1
    have h_takePrefix : PacketLabel.takePrefix (exponentCoordinates m ν) i = 0 := by
      funext k
      have hj_lt : k.val < (⟨i.val + 1, hi⟩ : Fin m).val :=
        lt_trans k.isLt (Nat.lt_succ_self i.val)
      have h1 := hcond ⟨k.val, lt_trans k.isLt i.isLt⟩ hj_lt
      have h_cast : (⟨k.val, hj_lt⟩ : Fin (i.val + 1)) = Fin.castSucc k := rfl
      rw [h_cast] at h1
      rw [childPrefix_castSucc] at h1
      exact h1
    have hnot : exponentCoordinates m ν i ∉
        (C.backgroundAtlas l).tree.children sign i
          (PacketLabel.takePrefix (exponentCoordinates m ν) i) := by
      rw [h_coord_i, h_takePrefix]
      exact ha sign
    have h_absent := (C.backgroundAtlas l).tree.absent_leaf sign (exponentCoordinates m ν) i hnot
    rw [exponentOfCoordinates_coordinates] at h_absent
    exact h_absent
  · rfl

end Hilbert16.OwningSymbols
