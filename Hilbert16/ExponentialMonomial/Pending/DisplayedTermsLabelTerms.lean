import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorTerms
/-! # The displayed term lists agree with their formal Taylor labels -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Agreement of a full label with `γ` fixes the prefix. -/
private theorem prefixOf_eq_of_labelAgrees {m : ℕ} {γ : Space m} {j : Fin m} {α : Space j.val}
    (h : labelAgrees γ ⟨j.castSucc, α⟩) : α = prefixOf γ j.val j.isLt.le := by
  funext i
  exact h i

/-- The tail monomial at a band is the formal main term at that depth: the
coordinates before the band are zero and the others are unchanged. -/
private theorem monomial_tailExponent_eq_mainTerm {m : ℕ} (γ : Space m) (j : Fin m) :
    (TaylorTerm.monomial (tailExponent γ j) : TaylorTerm m j.val) = mainTerm γ j.val := by
  have h : tailExponent γ j = fun l => if j.val ≤ l.val then γ l else 0 := by
    funext l
    by_cases hl : l.val < j.val
    · have hlt : l < j := hl
      have hle : ¬ j.val ≤ l.val := Nat.not_le.mpr hl
      simp [tailExponent, hlt, hle]
    · have hlt : ¬ l < j := hl
      have hle : j.val ≤ l.val := Nat.le_of_not_lt hl
      simp [tailExponent, hlt, hle]
  simp only [TaylorTerm.monomial, mainTerm]
  rw [h]

/-- The special root and on-path displayed monomials retain exactly the formal
Taylor terms. Split displayedTerms. At depth zero use labelTerms' defining
equation. On the path identify the prefix with prefixOf using labelAgrees,
then apply labelTerms_onPath. Its mainTerm is the monomial of tailExponent:
compare their rate fields by whether each index is below the band. The
off-path branch is the definition itself.
Source: 04-calculus.tex:245–277,337–346. -/
theorem displayedTerms_eq_labelTerms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (γ : Space m) (sign : Bool) (band : Fin m) (α : Space band.val) :
    displayedTerms C γ sign band α =
      labelTerms C γ sign band.val band.isLt.le α := by
  obtain ⟨d, hd⟩ := band
  by_cases h0 : d = 0
  · subst h0
    rfl
  · rw [displayedTerms, if_neg h0]
    by_cases hagree : labelAgrees γ (⟨(⟨d, hd⟩ : Fin m).castSucc, α⟩ : PacketLabel m)
    · rw [if_pos hagree]
      have hα : α = prefixOf γ d hd.le := prefixOf_eq_of_labelAgrees hagree
      rw [hα, labelTerms_onPath C γ sign d hd.le,
        monomial_tailExponent_eq_mainTerm γ ⟨d, hd⟩]
    · rw [if_neg hagree]

end Hilbert16.ExponentialMonomial
