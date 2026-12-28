import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.Retest.ArrayDerivation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.FreeSlotSymbols
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Zero subtrees of the derivative packets of free words

At an exponent which vanishes through the node of a free input, the formal derivative of a positive packet has no slot term in
the free slot of that input, since the coefficient germs are ordinary; the weighted terms of the bands up to the node vanish,
since a symbol vanishes before its band and is nonnegative there, so a nonzero weight would need a negative exponent of the
packet; and the symbols of the later bands vanish in this slot. So the derivative packet has a zero subtree under the zero prefix
through the node. A later derivative keeps such a zero subtree in every slot, and the derivative packet of a word whose earliest
free input is this one has it.
Source: `04-calculus.tex:315–402,494–537,588–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem coords_neg (ν : Retest.FlagExponent m) (j : Fin m) :
    exponentCoordinates m (-ν) j = -exponentCoordinates m ν j := by
  rw [← coordinateHom_eq_coordinates, map_neg, coordinateHom_eq_coordinates]

private theorem ofFun_const_zero {c : ℂ} (hc : c = 0) :
    ComplexOrdinaryGerm.ofFun (fun _ : Space n => c) (analyticAt_const (v := c)) = (0 : ComplexOrdinaryGerm b) := by
  apply Subtype.ext
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ => hc)

/-- At exponents which vanish through a band, the formal derivative of a positive array vanishes when its slot term does and
the later symbols meet only zero coefficients there. Source: `04-calculus.tex:356–402`. -/
theorem differentiated_zeroThrough {C : PacketCore Tag F n b} (S : OwningDerivativeSymbols C)
    (slot : ComplexDerivativeSlot (n + k)) (A : PairedArray m n b)
    (hA : ∀ sign, (A sign).toHahnSeries = differentiatedArraySeries S slot sign (C.tree.array sign))
    (hpos : C.tree.array.IsPositive) (N : Fin m)
    (hslot : ∀ sign κ, (∀ j : Fin m, j ≤ N → exponentCoordinates m κ j = 0) →
      coefficientSlotDerivative slot ((C.tree.array sign).coeff κ) = 0)
    (hlater : ∀ i, N < i → ∀ sign ν μ, ((S i slot).atlas.tree.array sign).coeff μ ≠ 0 →
      (∀ j : Fin m, j ≤ N → exponentCoordinates m ν j = 0) → (C.tree.array sign).coeff ν = 0) :
    ∀ sign κ, (∀ j : Fin m, j ≤ N → exponentCoordinates m κ j = 0) → (A sign).coeff κ = 0 := by
  classical
  intro sign κ hκ
  change (A sign).toHahnSeries.coeff κ = 0
  rw [hA sign]
  unfold differentiatedArraySeries
  rw [HahnSeries.coeff_add, HahnSeries.coeff_sum]
  have hs : (slotDerivativeArray slot (C.tree.array sign)).toHahnSeries.coeff κ = 0 := hslot sign κ hκ
  rw [hs, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  by_contra hne
  rw [HahnSeries.coeff_mul] at hne
  obtain ⟨uv, huv, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finset.mem_antidiagonal] at huv
  obtain ⟨hu, hv, hsum⟩ := huv
  have hW : (exponentWeightArray i (C.tree.array sign)).coeff uv.1 ≠ 0 := (HahnSeries.mem_support _ _).mp hu
  have hSym : ((S i slot).atlas.tree.array sign).coeff uv.2 ≠ 0 := (HahnSeries.mem_support _ _).mp hv
  have hAc : (C.tree.array sign).coeff uv.1 ≠ 0 := by
    intro hcon
    apply hW
    show ComplexOrdinaryGerm.ofFun _ _ * _ = 0
    rw [hcon, mul_zero]
  have hcoord : exponentCoordinates m uv.1 i ≠ 0 := by
    intro h0
    apply hW
    show ComplexOrdinaryGerm.ofFun _ _ * _ = 0
    rw [ofFun_const_zero (by rw [h0]; rfl), zero_mul]
  have hsupp := (S i slot).support sign uv.2 hSym
  have hsumj : ∀ j, exponentCoordinates m uv.1 j + exponentCoordinates m uv.2 j = exponentCoordinates m κ j := by
    intro j
    rw [← coordinates_add, hsum]
  by_cases hiN : N < i
  · apply hAc
    refine hlater i hiN sign uv.1 uv.2 hSym fun j hj => ?_
    have h := hsumj j
    rw [hsupp.1 j (lt_of_le_of_lt hj hiN), hκ j hj] at h
    linarith
  · have hiN' : i ≤ N := not_lt.mp hiN
    have hbefore : ∀ j, j < i → exponentCoordinates m uv.1 j = 0 := by
      intro j hj
      have h := hsumj j
      rw [hsupp.1 j hj, hκ j (le_trans hj.le hiN')] at h
      linarith
    have hi0 : exponentCoordinates m uv.1 i = -exponentCoordinates m uv.2 i := by
      have h := hsumj i
      rw [hκ i hiN'] at h
      linarith
    have hneg : exponentCoordinates m uv.1 i < 0 := by
      rcases lt_or_eq_of_le hsupp.2 with h | h
      · linarith
      · exact absurd (by rw [hi0, ← h, neg_zero]) hcoord
    have hP : PositiveAt i (-uv.1) :=
      ⟨fun j hj => by rw [coords_neg, hbefore j hj, neg_zero], by rw [coords_neg]; linarith⟩
    exact hAc (hpos sign uv.1 (neg_pos.mp hP.pos))

/-- A zero subtree under the zero prefix through a band is the vanishing of the exponents which vanish through the band. -/
theorem zeroSubtree_child_iff (T : PacketTree m n b) (N : Fin m) :
    ZeroSubtree T (PacketLabel.child N 0 0) ↔
      ∀ sign ν, (∀ j : Fin m, j ≤ N → exponentCoordinates m ν j = 0) → (T.array sign).coeff ν = 0 := by
  constructor
  · intro h sign ν hν
    apply h sign ν
    intro i
    have hi : i.val ≤ N.val := Nat.lt_succ_iff.mp i.isLt
    rw [hν ⟨i.val, by omega⟩ (Fin.le_iff_val_le_val.mpr hi)]
    simp only [PacketLabel.child, Fin.snoc]
    split <;> rfl
  · intro h sign ν hν
    apply h sign ν
    intro j hj
    have hj' : j.val < N.val + 1 := Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hj)
    have e := hν ⟨j.val, hj'⟩
    simp only [PacketLabel.child, Fin.snoc] at e
    rw [show (⟨j.val, _⟩ : Fin m) = j from rfl] at e
    rw [e]
    split <;> rfl

variable (hm : 0 < m)

/-- The derivative packet of a word whose earliest free input is `l` has a zero subtree under the zero prefix through the node
of `l`. Source: `04-calculus.tex:315–402,494–537,588–605`. -/
theorem retainedWordPacket_zeroSubtree (C : PacketCore Tag F n b) (D : PacketData C) (positive : C.tree.array.IsPositive) :
    ∀ (word : List (ComplexDerivativeSlot (n + k))) (l : Fin k), EarliestFreeDerivative (F := F) word l →
      ZeroSubtree (retainedWordPacket hm C D word).1.tree (PacketLabel.child (F.freeNode l) 0 0) := by
  intro word
  induction word with
  | nil =>
    intro l hl
    obtain ⟨⟨_, hmem⟩, _⟩ := hl
    simp at hmem
  | cons slot w ih =>
    intro l hl
    obtain ⟨⟨im, hmem⟩, hmin⟩ := hl
    have hposP := retainedWordPacket_positive hm C D positive w
    have hformal := (retainedKept hm (retainedWordPacket hm C D w).1 (retainedWordPacket hm C D w).2 slot).formal
    rw [zeroSubtree_child_iff]
    by_cases hcase : ∃ l' im', slot = (Fin.natAdd n l', im') ∧ F.freeNode l' = F.freeNode l
    · obtain ⟨l', im', rfl, hnode⟩ := hcase
      refine differentiated_zeroThrough _ _ _ hformal hposP (F.freeNode l) ?_ ?_
      · intro sign κ _
        unfold coefficientSlotDerivative
        rw [dif_neg (by simp)]
      · intro i hi sign ν μ hS _
        exact absurd (retainedSymbols_freeSlot_zero _ _ l' im' i (hnode ▸ hi) sign μ) hS
    · have hin : (Fin.natAdd n l, im) ∈ w := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd ⟨l, im, h.symm, rfl⟩ hcase
        · exact h
      have hw : EarliestFreeDerivative (F := F) w l :=
        ⟨⟨im, hin⟩, fun r im' h => hmin r im' (List.mem_cons_of_mem _ h)⟩
      have hz := (zeroSubtree_child_iff _ _).mp (ih l hw)
      refine differentiated_zeroThrough _ _ _ hformal hposP (F.freeNode l) ?_ ?_
      · intro sign κ hκ
        rw [hz sign κ hκ, coefficientSlotDerivative_zero]
      · intro i _ sign ν μ _ hν
        exact hz sign ν hν

#print axioms retainedWordPacket_zeroSubtree

end Hilbert16.CleanRoom.JointGrowth
