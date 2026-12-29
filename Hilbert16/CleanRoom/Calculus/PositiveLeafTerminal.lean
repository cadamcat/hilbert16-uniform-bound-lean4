import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveTerminalAlong
import Hilbert16.CleanRoom.Calculus.PositiveZeroEarlierRooms
/-! # Terminal families along certified families at the nonpositive leaves of a positive packet

In a positive packet every leaf whose first nonzero coordinate is negative, or which is zero, has zero earlier subtrees:
an earlier child of a prefix of such a leaf extends a prefix whose first nonzero coordinate is negative, or is a negative
child of a zero prefix, so every exponent below it is lexicographically negative. A small closed ball about the germ is
then a terminal room of the leaf in the item domains of its chain, and the terminal families along certified families
exist at the leaf for every joinless request whose larger box lies in the ball, when the datum has the rebase with
nested rooms.
Source: `03-separation.tex:91–112,1094–1166,1211–1299,1335–1427`; `04-calculus.tex:494–537`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Topology Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {Lf Lc : ℝ}

/-- In a positive packet a leaf which is zero or whose first nonzero coordinate is negative has zero earlier
subtrees at every band. -/
theorem earlierZero_of_firstNegative (positive : C.tree.array.IsPositive) {ell : Space m}
    (hell : ell = 0 ∨ FirstNegative ell) (p : Fin m) (a : ℝ) (ha : a < ell p) :
    ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a) := by
  intro sign ν extension
  have hpre : ∀ i : Fin m, i < p → exponentCoordinates m ν i = ell i := by
    intro i hi
    have hi' : i.val < p.val := hi
    have member := extension (⟨i.val, Nat.lt_trans hi' (Nat.lt_succ_self _)⟩ : Fin (p.val + 1))
    change exponentCoordinates m ν i =
      (Fin.snoc (prefixCoefficients ell p) a : Space (p.val + 1)) ((⟨i.val, hi'⟩ : Fin p.val).castSucc) at member
    rw [Fin.snoc_castSucc] at member
    exact member
  have hp : exponentCoordinates m ν p = a := by
    have active := extension (Fin.last p.val)
    change exponentCoordinates m ν p = (Fin.snoc (prefixCoefficients ell p) a : Space (p.val + 1)) (Fin.last p.val)
      at active
    rw [Fin.snoc_last] at active
    exact active
  obtain ⟨j, hbefore, hneg⟩ : ∃ j : Fin m, (∀ i, i < j → exponentCoordinates m ν i = (0 : Space m) i) ∧
      exponentCoordinates m ν j < (0 : Space m) j := by
    rcases hell with rfl | ⟨r, hr0, hrneg⟩
    · exact ⟨p, fun i hi => hpre i hi, by rw [hp]; exact ha⟩
    · by_cases hrp : r < p
      · refine ⟨r, fun i hi => ?_, ?_⟩
        · rw [hpre i (hi.trans hrp)]
          exact hr0 i hi
        · rw [hpre r hrp]
          exact hrneg
      · have hpr : p ≤ r := not_lt.mp hrp
        refine ⟨p, fun i hi => ?_, ?_⟩
        · rw [hpre i hi]
          exact hr0 i (lt_of_lt_of_le hi hpr)
        · have hellp : ell p ≤ 0 := by
            rcases lt_or_eq_of_le hpr with h | h
            · exact (hr0 p h).le
            · rw [h]
              exact hrneg.le
          rw [hp]
          show a < 0
          linarith
  have lower := exponentOfCoordinates_lt_of_first_difference (exponentCoordinates m ν) 0 j hbefore hneg
  exact positive sign ν (by simpa only [exponentOfCoordinates_coordinates, exponentOfCoordinates_zero] using lower)

end Hilbert16.CleanRoom
