import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorGrowth
import Hilbert16.ExponentialMonomial.TaylorTerms
/-!
# Growth constants of the displayed labels

Every displayed label at a band is a finite list of Taylor terms: the
monomial at the root, the tail monomial on the exponent path, and the
off-path Taylor terms. Its jet growth constant at a word length is the
constant of the exponentially linear bound of these terms; it depends only on
the label and the word length.
Source: 04-calculus.tex:101–109,288–354.
-/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The Taylor terms of a displayed label at its band: the monomial at the
root, the tail monomial on the exponent path, the off-path Taylor terms. -/
def displayedTerms (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (j : Fin m)
    (α : Space j.val) : List (TaylorTerm m j.val) :=
  if j.val = 0 then [TaylorTerm.monomial γ]
  else if labelAgrees γ ⟨j.castSucc, α⟩ then [TaylorTerm.monomial (tailExponent γ j)]
  else labelTerms C γ sign j.val (Nat.le_of_lt_succ j.castSucc.isLt) α

variable (F) (C : PacketCore Tag F n b) (γ : Space m)

/-- The growth constant of a displayed label at a word length. -/
def displayedTermConst (sign : Bool) (j : Fin m) (α : Space j.val) (N : ℕ) : ℝ :=
  Classical.choose (taylorGrowthBound_expLin F (displayedTerms C γ sign j α) N)

theorem displayedTermConst_nonneg (sign : Bool) (j : Fin m) (α : Space j.val) (N : ℕ) :
    0 ≤ displayedTermConst F C γ sign j α N :=
  (Classical.choose_spec (taylorGrowthBound_expLin F (displayedTerms C γ sign j α) N)).1

theorem taylorGrowthBound_le_displayedTermConst (sign : Bool) (j : Fin m) (α : Space j.val)
    (N : ℕ) {G Y : ℝ} (hG : 0 ≤ G) (hY : 0 ≤ Y) :
    taylorGrowthBound F (displayedTerms C γ sign j α) N G Y ≤
      Real.exp (displayedTermConst F C γ sign j α N * (G + Y + 1)) :=
  (Classical.choose_spec (taylorGrowthBound_expLin F (displayedTerms C γ sign j α) N)).2 G Y hG hY

/-- The growth constant of a packet label (zero at the leaves). -/
def displayedLabelConst (p : Bool × PacketLabel m) (N : ℕ) : ℝ :=
  if h : p.2.1.val < m then displayedTermConst F C γ p.1 ⟨p.2.1.val, h⟩ p.2.2 N else 0

theorem displayedLabelConst_nonneg (p : Bool × PacketLabel m) (N : ℕ) :
    0 ≤ displayedLabelConst F C γ p N := by
  unfold displayedLabelConst
  split_ifs
  · exact displayedTermConst_nonneg F C γ _ _ _ N
  · exact le_rfl

theorem displayedLabelConst_band (sign : Bool) (j : Fin m) (α : Space j.val) (N : ℕ) :
    displayedLabelConst F C γ (sign, ⟨j.castSucc, α⟩) N = displayedTermConst F C γ sign j α N := by
  unfold displayedLabelConst
  exact dif_pos (show (j.castSucc : Fin (m + 1)).val < m from j.isLt)

/-- The sum of the label constants of a finite request over its words. -/
def displayedRequestConst (labels : Finset (Bool × PacketLabel m))
    (words : Finset (List (ComplexDerivativeSlot (n + k)))) : ℝ :=
  ∑ p ∈ labels, ∑ w ∈ words, displayedLabelConst F C γ p w.length

theorem displayedRequestConst_nonneg (labels : Finset (Bool × PacketLabel m))
    (words : Finset (List (ComplexDerivativeSlot (n + k)))) :
    0 ≤ displayedRequestConst (n := n) (k := k) F C γ labels words :=
  Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun w _ => displayedLabelConst_nonneg F C γ p _

theorem displayedTermConst_le_request {labels : Finset (Bool × PacketLabel m)}
    {words : Finset (List (ComplexDerivativeSlot (n + k)))} {sign : Bool} {j : Fin m}
    {α : Space j.val} (hp : (sign, ⟨j.castSucc, α⟩) ∈ labels) {w : List (ComplexDerivativeSlot (n + k))}
    (hw : w ∈ words) :
    displayedTermConst F C γ sign j α w.length ≤ displayedRequestConst F C γ labels words := by
  rw [← displayedLabelConst_band]
  unfold displayedRequestConst
  calc displayedLabelConst F C γ (sign, ⟨j.castSucc, α⟩) w.length
      ≤ ∑ w ∈ words, displayedLabelConst F C γ (sign, ⟨j.castSucc, α⟩) w.length :=
        Finset.single_le_sum (f := fun w => displayedLabelConst F C γ (sign, ⟨j.castSucc, α⟩) w.length)
          (fun w _ => displayedLabelConst_nonneg F C γ _ _) hw
    _ ≤ _ := Finset.single_le_sum (f := fun p => ∑ w ∈ words, displayedLabelConst F C γ p w.length)
          (fun p _ => Finset.sum_nonneg fun w _ => displayedLabelConst_nonneg F C γ p _) hp

end Hilbert16.ExponentialMonomial
