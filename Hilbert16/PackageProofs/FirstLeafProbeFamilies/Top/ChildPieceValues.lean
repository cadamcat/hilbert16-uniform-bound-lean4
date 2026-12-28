import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.PieceValues
/-!
# The actual pieces on either side of a new child join

At the current band the new formula multiplies its original raw prefix
by the chosen current factor. At the next band it is exactly the actual
raw child. Their difference is the scalar isolation defect at the
unchanged current background.
Source: 03-separation.tex:1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- Changing the new coordinate preserves all earlier raw prefixes. -/
theorem probe_prefix_update_before (ell : Space m) (p : Fin m) (a : ℝ)
    (j : Fin m) (hj : j ≤ p) :
    prefixCoefficients (Function.update ell p a) j = prefixCoefficients ell j := by
  classical
  funext i
  have hne : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin m) ≠ p := by
    intro heq
    have hi : i.val < p.val := lt_of_lt_of_le i.isLt hj
    have he := congrArg Fin.val heq
    change i.val = p.val at he
    omega
  exact Function.update_of_ne hne _ _

/-- The updated next raw prefix is literally the chosen original child. -/
theorem probe_child_updated_label (ell : Space m) (p : Fin m) (hp : p.val + 1 < m)
    (a : ℝ) :
    (⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
      prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩ : PacketLabel m) =
      PacketLabel.child p (prefixCoefficients ell p) a := by
  classical
  change (⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc,
    prefixCoefficients (Function.update ell p a) ⟨p.val + 1, hp⟩⟩ : PacketLabel m) =
      ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, Fin.snoc (prefixCoefficients ell p) a⟩
  congr 1
  funext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]
    change Function.update ell p a p = a
    simp
  · intro l
    rw [Fin.snoc_castSucc]
    change Function.update ell p a ⟨l.val, by omega⟩ = ell ⟨l.val, by omega⟩
    apply Function.update_of_ne
    intro heq
    have he := congrArg Fin.val heq
    change l.val = p.val at he
    have := l.isLt
    omega

/-- The current piece extracts exactly the chosen current multiplier. -/
theorem probe_child_parent_piece_zeroth (E : PacketEvaluation C T)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (ell : Space m) (a : ℝ)
    (U : Set ℂ) (V : FormulaEvaluation E
      (coupledFormula sign p ⟨p.val + 1, hp⟩ (Function.update ell p a)) U)
    (z : ℂ) (hz : z ∈ U) (hroom : z ∈ (T.geometry.room sign p).domain) :
    V.jet [] z = Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) *
      (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
  classical
  rw [probe_coupled_piece_zeroth E sign p ⟨p.val + 1, hp⟩ _ U V z hz hroom,
    probe_prefix_update_before ell p a p le_rfl]
  have hsum : (∑ l : Fin m,
      ((if p ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then Function.update ell p a l else 0 : ℝ) : ℂ) *
        (T.geometry.determination sign p).scale l z) =
      (a : ℂ) * (T.geometry.determination sign p).scale p z := by
    calc
      _ = ∑ l : Fin m, if l = p then
          (a : ℂ) * (T.geometry.determination sign p).scale p z else 0 := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases heq : l = p
        · subst l
          simp [show p < (⟨p.val + 1, hp⟩ : Fin m) by change p.val < p.val + 1; omega]
        · have hnot : ¬(p ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m)) := by
            intro h
            have hne : l.val ≠ p.val := fun hval => heq (Fin.ext hval)
            change p.val ≤ l.val ∧ l.val < p.val + 1 at h
            omega
          simp [hnot, heq]
      _ = _ := by simp
  rw [hsum, mul_comm]

/-- The outer new piece has no remaining factor: it is the raw child. -/
theorem probe_child_outer_piece_zeroth (E : PacketEvaluation C T)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (ell : Space m) (a : ℝ)
    (U : Set ℂ) (V : FormulaEvaluation E
      (coupledFormula sign ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩ (Function.update ell p a)) U)
    (z : ℂ) (hz : z ∈ U)
    (hroom : z ∈ (T.geometry.room sign ⟨p.val + 1, hp⟩).domain) :
    V.jet [] z = (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
  rw [probe_coupled_piece_zeroth E sign ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩ _ U V z hz hroom,
    probe_child_updated_label ell p hp a]
  have hsum : (∑ l : Fin m,
      ((if (⟨p.val + 1, hp⟩ : Fin m) ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m)
        then Function.update ell p a l else 0 : ℝ) : ℂ) *
          (T.geometry.determination sign ⟨p.val + 1, hp⟩).scale l z) = 0 := by
    apply Finset.sum_eq_zero
    intro l _
    have hn : ¬((⟨p.val + 1, hp⟩ : Fin m) ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m)) :=
      fun h => (not_lt.mpr h.1) h.2
    simp [hn]
  rw [hsum, Complex.exp_zero, mul_one]

/-- The difference of the two actual new pieces is the same scalar
isolation defect, evaluated on the original current collar. -/
theorem probe_child_piece_join_identity (E : PacketEvaluation C T)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (ell : Space m) (a : ℝ)
    {U V : Set ℂ}
    (left : FormulaEvaluation E
      (coupledFormula sign p ⟨p.val + 1, hp⟩ (Function.update ell p a)) U)
    (right : FormulaEvaluation E
      (coupledFormula sign ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩ (Function.update ell p a)) V)
    (z : ℂ) (hz : z ∈ (T.geometry.room sign p).collar) (hmem : z ∈ U ∧ z ∈ V) :
    left.jet [] z - right.jet [] z =
      Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) *
        (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
        (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
  have hnext := T.geometry.fringe_overlap sign p hp (probe_collar_subset_fringe T.geometry sign p hz)
  rw [probe_child_parent_piece_zeroth E sign p hp ell a _ left z hmem.1 hz.1,
    probe_child_outer_piece_zeroth E sign p hp ell a _ right z hmem.2 hnext]

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
