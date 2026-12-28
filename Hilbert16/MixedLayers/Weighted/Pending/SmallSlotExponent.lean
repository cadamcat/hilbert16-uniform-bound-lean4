import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotExponent
import Hilbert16.MixedLayers.Weighted.Pending.SmallOmegaPos
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. Every slot other than `charge` follows from
`fastSlot_exponent_pos` and positivity of the rational lattice unit. For `charge` the exponent is
`ν' a_d - P F_{lead} - σ ω a_o` (`ν' = fastChargeWeight ν > 0`, `a_c = g.clockRow c`, `lead = g.leadingNode d`,
`o = otherMixedClock d`). Use the first-index criterion of that file (`fastExponentOfCoordinates_pos_of_first`):
all three rows vanish before `lead` (`g.leading_before d`; the flag rows `F.coefficient l` vanish at every index
`≤ l`, the same fact the `shiftNode` case uses; `a_o` vanishes up to its own leading node, which is after `lead` by
`g.dominant_earlier`), and at `lead` the entry is `ν' · a_d lead > 0` (`g.leading_pos d`), the two other rows being
zero there. -/
private theorem smallSlot_exponentOfCoordinates_pos_of_first {m : ℕ} (x : Space m) (j : Fin m)
    (hzero : ∀ i : Fin m, i < j → x i = 0) (hpos : 0 < x j) :
    0 < exponentOfCoordinates m x := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex (0, exponentOfCoordinates m (Fin.tail (0 : Space (m + 1)))) <
      toLex (x 0, exponentOfCoordinates m (Fin.tail x))
    rw [show Fin.tail (0 : Space (m + 1)) = (0 : Space m) by
      ext i
      simp [Fin.tail]]
    rw [exponentOfCoordinates_zero, Prod.Lex.toLex_lt_toLex]
    by_cases hj : j = 0
    · exact Or.inl (by simpa [hj] using hpos)
    · refine Or.inr ⟨?_, ?_⟩
      · have h0j : (0 : Fin (m + 1)) < j := by
          have : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
          exact this
        exact (hzero 0 h0j).symm
      · have hv : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        let j' : Fin m := ⟨j.val - 1, by omega⟩
        have hj' : j'.succ = j := by
          apply Fin.ext
          rw [Fin.val_succ]
          show j'.val + 1 = j.val
          have : j'.val = j.val - 1 := rfl
          rw [this]
          exact Nat.sub_add_cancel (Nat.succ_le_of_lt hv)
        apply ih (Fin.tail x) j'
        · intro i hi
          have his : i.succ < j := by
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hi
          simpa [Fin.tail] using hzero i.succ his
        · simpa [Fin.tail, hj'] using hpos

private lemma smallSlotOmega_pos (S : MixedSpec) : 0 < (smallOmega S : ℝ) := by
  have hden : 0 < mixedRateDenominator S := by
    unfold mixedRateDenominator
    exact Nat.mul_pos
      (Finset.prod_pos fun j _ =>
        Nat.mul_pos (S.left.intercept j).den_pos (S.left.slope j).den_pos)
      (Finset.prod_pos fun j _ =>
        Nat.mul_pos (S.right.intercept j).den_pos (S.right.slope j).den_pos)
  have hdenQ : (0 : ℚ) < (mixedRateDenominator S : ℚ) := by exact_mod_cast hden
  have hω : (0 : ℚ) < 1 / (mixedRateDenominator S : ℚ) := one_div_pos.mpr hdenQ
  change 0 < ((1 / (mixedRateDenominator S : ℚ) : ℚ) : ℝ)
  exact_mod_cast hω

/-- Every used slot of the small-damping presentations has a positive shift exponent.
Source: `08-mixed.tex:105–127,529–538,691–705`. -/
theorem smallSlot_exponent_pos {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) {ν : ℝ} (hν : 0 ≤ ν) (s : FastSlotIndex g) :
    0 < exponentOfCoordinates m (smallSlotExponent g ν s.1) := by
  classical
  rcases s with ⟨slot, hslot⟩
  cases slot with
  | charge =>
      have hweight : 0 < fastChargeWeight ν := by
        by_cases hν0 : ν = 0
        · simp [fastChargeWeight, hν0]
        · have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
          simpa [fastChargeWeight, hν0] using hνpos
      let lead := g.leadingNode d
      have hleadOther : lead < g.leadingNode (otherMixedClock d) := by
        simpa [lead] using g.dominant_earlier
      refine smallSlot_exponentOfCoordinates_pos_of_first
        (smallSlotExponent g ν .charge) lead ?_ ?_
      · intro j hj
        have htri : F.coefficient lead j = 0 := F.triangular lead j hj.le
        have hother :
            (A.primary (g.primaryIndex (otherMixedClock d))).coefficient j = 0 :=
          g.leading_before (otherMixedClock d) j (lt_trans hj hleadOther)
        change fastChargeWeight ν * (A.primary (g.primaryIndex d)).coefficient j -
          (smallLeadPower S ν : ℝ) * F.coefficient lead j -
          ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) *
            (A.primary (g.primaryIndex (otherMixedClock d))).coefficient j = 0
        rw [g.leading_before d j hj, htri, hother]
        ring
      · have htri : F.coefficient lead lead = 0 := F.triangular lead lead le_rfl
        have hother :
            (A.primary (g.primaryIndex (otherMixedClock d))).coefficient lead = 0 :=
          g.leading_before (otherMixedClock d) lead hleadOther
        have hpos : 0 < fastChargeWeight ν *
            (A.primary (g.primaryIndex d)).coefficient lead :=
          mul_pos hweight (g.leading_pos d)
        change 0 < fastChargeWeight ν * (A.primary (g.primaryIndex d)).coefficient lead -
          (smallLeadPower S ν : ℝ) * F.coefficient lead lead -
          ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) *
            (A.primary (g.primaryIndex (otherMixedClock d))).coefficient lead
        rw [htri, hother]
        simpa using hpos
  | shift =>
      simpa [smallSlotExponent] using
        (fastSlot_exponent_pos g (smallSlotOmega_pos S) hν ⟨.shift, hslot⟩)
  | shiftNode l =>
      simpa [smallSlotExponent] using
        (fastSlot_exponent_pos g (smallSlotOmega_pos S) hν ⟨.shiftNode l, hslot⟩)
  | shiftOrdinary =>
      simpa [smallSlotExponent] using
        (fastSlot_exponent_pos g (smallSlotOmega_pos S) hν ⟨.shiftOrdinary, hslot⟩)
  | inverse =>
      simpa [smallSlotExponent] using
        (fastSlot_exponent_pos g (smallSlotOmega_pos S) hν ⟨.inverse, hslot⟩)
  | thetaNode c l =>
      simpa [smallSlotExponent] using
        (fastSlot_exponent_pos g (smallSlotOmega_pos S) hν ⟨.thetaNode c l, hslot⟩)
  | thetaOrdinary c =>
      simpa [smallSlotExponent] using
        (fastSlot_exponent_pos g (smallSlotOmega_pos S) hν ⟨.thetaOrdinary c, hslot⟩)
  | leadInverse c =>
      simpa [smallSlotExponent] using
        (fastSlot_exponent_pos g (smallSlotOmega_pos S) hν ⟨.leadInverse c, hslot⟩)

end Hilbert16.MixedLayers
