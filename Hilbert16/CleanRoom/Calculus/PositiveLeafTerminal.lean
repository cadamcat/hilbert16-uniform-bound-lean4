import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveTerminalAlong
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PositiveZeroEarlierRooms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.FirstLeafItemRoom
import Hilbert16.Separation.Pending.UniformTerminalFamily
/-! # Terminal families along certified families at the nonpositive leaves of a positive packet

In a positive packet every leaf whose first nonzero coordinate is negative, or which is zero, has zero earlier subtrees:
an earlier child of a prefix of such a leaf extends a prefix whose first nonzero coordinate is negative, or is a negative
child of a zero prefix, so every exponent below it is lexicographically negative. A small closed ball about the germ is
then a terminal room of the leaf in the item domains of its chain, and the terminal families along certified families
exist at the leaf for every joinless request whose larger box lies in the ball, when the datum has the rebase with
nested rooms.
Source: `03-separation.tex:91–112,1094–1166,1211–1299,1335–1427`; `04-calculus.tex:494–537`. -/

set_option autoImplicit false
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

/-- A vector whose prefix at a band has its first nonzero coordinate negative has its first nonzero coordinate
negative. -/
theorem firstNegative_of_prefix {ell : Space m} {j : Fin m} (h : FirstNegative (prefixCoefficients ell j)) :
    FirstNegative ell := by
  obtain ⟨r, hr0, hrneg⟩ := h
  refine ⟨⟨r.val, lt_trans r.isLt j.isLt⟩, fun i hi => ?_, hrneg⟩
  have hi' : i.val < r.val := hi
  exact hr0 ⟨i.val, lt_trans hi' r.isLt⟩ (Fin.mk_lt_mk.mpr hi')

/-- The prefixes at bands up to the last are kept by a change at the last band. -/
theorem prefixCoefficients_update_last {ell : Space m} {p j : Fin m} (hp : p.val + 1 = m) (hj : j ≤ p) (e : ℝ) :
    prefixCoefficients (Function.update ell p e) j = prefixCoefficients ell j := by
  funext i
  have hne : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin m) ≠ p := by
    intro h
    have h1 := congrArg Fin.val h
    have := i.isLt
    have : j.val ≤ p.val := hj
    simp only at h1
    omega
  exact Function.update_of_ne hne e ell

/-- At a leaf which is zero or whose first nonzero coordinate is negative, in a positive packet whose datum has the
capped terminal families at the distance `Lc` at the leaf, there is a small closed ball about the germ such that the
terminal families along certified families at the distance `Lc` exist at the leaf for every joinless request whose
larger box lies in the ball. -/
theorem terminalAlongCertifiedAt_of_firstNegativeUsing {mode : TerminalStripMode} (D : PacketData C) (positive : C.tree.array.IsPositive)
    {ell : Space m} (hell : ell = 0 ∨ FirstNegative ell)
    (capped : CappedTerminalAtDistanceUsing mode D (exponentOfCoordinates m ell) Lc) :
    ∃ r : ℝ, 0 < r ∧ ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ →
      R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAtUsing mode D R₀ (packetLastBand C) (packetLastBand_last C) ell (ell (packetLastBand C)) Lc := by
  have hν : exponentCoordinates m (exponentOfCoordinates m ell) = ell := exponentCoordinates_ofCoordinates m ell
  have ez : ∀ (p : Fin m) (a : ℝ), a < exponentCoordinates m (exponentOfCoordinates m ell) p →
      ZeroSubtree C.tree (PacketLabel.child p
        (prefixCoefficients (exponentCoordinates m (exponentOfCoordinates m ell)) p) a) := by
    rw [hν]
    exact earlierZero_of_firstNegative positive hell
  obtain ⟨r, hr, troom, iroom⟩ := exists_zero_earlier_rooms C (exponentOfCoordinates m ell)
    (fun c hc => ez _ c hc)
  refine ⟨r, hr, fun R₀ nj box => ?_⟩
  have h := terminalAlongCertifiedAt_of_chainUsing (mode := mode) D (exponentOfCoordinates m ell) ez capped R₀ nj _
    (isCompact_closedBall _ _) box troom iroom
  rw [hν] at h
  exact h

theorem terminalAlongCertifiedAt_of_firstNegative (D : PacketData C) (positive : C.tree.array.IsPositive)
    {ell : Space m} (hell : ell = 0 ∨ FirstNegative ell)
    (capped : CappedTerminalAtDistance D (exponentOfCoordinates m ell) Lc) :
    ∃ r : ℝ, 0 < r ∧ ∀ R₀ : PacketRequest m n k b, R₀.retainedJoins = ∅ →
      R₀.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
      TerminalAlongCertifiedAt D R₀ (packetLastBand C) (packetLastBand_last C) ell (ell (packetLastBand C)) Lc :=
  terminalAlongCertifiedAt_of_firstNegativeUsing (mode := .slow) D positive hell capped

#print axioms earlierZero_of_firstNegative
#print axioms firstNegative_of_prefix
#print axioms prefixCoefficients_update_last
#print axioms terminalAlongCertifiedAt_of_firstNegativeUsing
#print axioms terminalAlongCertifiedAt_of_firstNegative

end Hilbert16.CleanRoom
