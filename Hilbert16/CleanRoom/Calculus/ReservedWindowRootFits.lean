import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ReservedWindowRoot
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafRootRequest
/-! # The finite ordinary room fits at a first-negative exponent -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The room of `R₀` in the item domains of the root request at the exponent `ν` and its fits of the child requests
along `ν`, the hypotheses of the leaf chain at `ν` on the families at `R₀`. -/
def ChainRootFitsAt (C : PacketCore Tag F n b) (R₀ : PacketRequest m n k b) (ν : Retest.FlagExponent m) : Prop :=
  (∀ U, PacketRequest.NewItemDomain C R₀ (firstLeafRootRequest F R₀ (exponentCoordinates m ν)) U →
    closure R₀.ordinary.larger ⊆ U) ∧
  ∀ (p : Fin m), p.val + 1 < m → ∀ R' : PacketRequest m n k b,
    R'.ordinary.larger ⊆ R₀.ordinary.larger → ∀ c : ℝ, (c = exponentCoordinates m ν p ∨
      c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p)) →
      ∀ ε (hε : 0 < ε), OrdinaryRoomFits C R' (childRequestAt C R' p (exponentCoordinates m ν) c ε hε) ∧
        BackgroundRoomFits C R' (childRequestAt C R' p (exponentCoordinates m ν) c ε hε)

/-- **The earlier children along a first-negative vector have zero subtrees.** In a packet whose coefficients vanish at
the exponents below zero, every child of a prefix of a first-negative vector `x` below the coordinate of `x` there has
a zero subtree: every exponent of that subtree agrees with `x` before the band and is below `x` at the band, so its
first nonzero coordinate is negative. -/
theorem earlier_zeroSubtree_of_firstNegative (positive : C.tree.array.IsPositive) {x : Space m}
    (hx : ∃ j : Fin m, (∀ i < j, x i = 0) ∧ x j < 0) (p : Fin m) (a : ℝ) (ha : a < x p) :
    ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients x p) a) := by
  obtain ⟨j, hj0, hjneg⟩ := hx
  intro sign ν extension
  have ext : ∀ i : Fin m, i < p → exponentCoordinates m ν i = x i := by
    intro i hi
    have hi' : i.val < p.val := hi
    have member := extension (⟨i.val, Nat.lt_trans hi' (Nat.lt_succ_self _)⟩ : Fin (p.val + 1))
    change exponentCoordinates m ν i =
      (Fin.snoc (prefixCoefficients x p) a : Space (p.val + 1)) ((⟨i.val, hi'⟩ : Fin p.val).castSucc) at member
    rw [Fin.snoc_castSucc] at member
    exact member
  have active : exponentCoordinates m ν p = a := by
    have member := extension (Fin.last p.val)
    change exponentCoordinates m ν p =
      (Fin.snoc (prefixCoefficients x p) a : Space (p.val + 1)) (Fin.last p.val) at member
    rw [Fin.snoc_last] at member
    exact member
  have lower : exponentOfCoordinates m (exponentCoordinates m ν) < exponentOfCoordinates m 0 := by
    rcases le_or_gt p j with hpj | hjp
    · refine exponentOfCoordinates_lt_of_first_difference _ 0 p (fun i hi => ?_) ?_
      · rw [ext i hi, Pi.zero_apply]
        exact hj0 i (lt_of_lt_of_le hi hpj)
      · rw [active, Pi.zero_apply]
        rcases lt_or_eq_of_le hpj with hlt | heq
        · have := hj0 p hlt
          linarith
        · rw [heq] at ha
          linarith
    · refine exponentOfCoordinates_lt_of_first_difference _ 0 j (fun i hi => ?_) ?_
      · rw [ext i (lt_trans hi hjp), Pi.zero_apply]
        exact hj0 i hi
      · rw [ext j hjp, Pi.zero_apply]
        exact hjneg
  exact positive sign ν (by simpa only [exponentOfCoordinates_coordinates, exponentOfCoordinates_zero] using lower)

#print axioms earlier_zeroSubtree_of_firstNegative

end Hilbert16.CleanRoom.Cleanup
