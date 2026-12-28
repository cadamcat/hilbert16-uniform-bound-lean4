import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.PacketDesign.ProductTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The unused zero child in a raw support tree

When every exponent of the raw support has zero at a coordinate,
extending a prefix by zero keeps its membership in the raw support
tree. The argument includes the presentation exponents, regardless
of which terminal coefficients vanish.
Source: `03-separation.tex:62–76`, `04-calculus.tex:245–268,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m n : ℕ} {b : Space n}

private theorem supportTree_prefix_present (A : PairedArray m n b)
    (S : Set (Retest.FlagExponent m)) (hS : Retest.PrefixLeftFinite S)
    (sign : Bool) (x : PacketLabel m) (positive : 0 < x.1.val) :
    ¬ labelAbsent (supportPacketTree A S hS) sign x ↔
      ∃ ν : Space m, exponentOfCoordinates m ν ∈ Function.support (A sign).coeff ∪ S ∧
        ∀ l : Fin x.1.val, ν ⟨l.val, l.isLt.trans_le (Nat.le_of_lt_succ x.1.isLt)⟩ = x.2 l := by
  classical
  constructor
  · intro present
    let j : Fin m := ⟨x.1.val - 1, by have h := x.1.isLt; omega⟩
    have depth : j.val + 1 = x.1.val := by dsimp [j]; omega
    have source : x.2 ⟨j.val, by omega⟩ ∈ PacketDesign.supportNext
        (Function.support (A sign).coeff ∪ S) j (fun i => x.2 ⟨i.val, by omega⟩) := by
      by_contra absent
      exact present ⟨j, depth, absent⟩
    obtain ⟨ν, hν, earlier, last⟩ := source
    refine ⟨ν, hν, fun l => ?_⟩
    by_cases before : l.val < j.val
    · exact congrFun earlier ⟨l.val, before⟩
    · have beforeDepth := l.isLt
      have lastIndex : j.val = l.val := by omega
      have index : (⟨j.val, by omega⟩ : Fin x.1.val) = l := Fin.ext lastIndex
      have scale : (⟨l.val, l.isLt.trans_le (Nat.le_of_lt_succ x.1.isLt)⟩ : Fin m) = j := Fin.ext lastIndex.symm
      simpa only [scale, index] using last
  · rintro ⟨ν, support, agrees⟩ ⟨j, depth, missing⟩
    exact missing ⟨ν, support, funext fun l => agrees ⟨l.val, by omega⟩, agrees ⟨j.val, by omega⟩⟩

/-- On an unused coordinate, the zero child of a positive-depth parent
is present in the raw tree exactly when its parent is present. -/
theorem supportTree_unused_zero_child (A : PairedArray m n b)
    (S : Set (Retest.FlagExponent m)) (hS : Retest.PrefixLeftFinite S)
    (sign : Bool) (j : Fin m) (positive : 0 < j.val) (a : Space j.val)
    (unused : ∀ ν : Space m, exponentOfCoordinates m ν ∈ Function.support (A sign).coeff ∪ S → ν j = 0) :
    labelAbsent (supportPacketTree A S hS) sign (PacketLabel.child j a 0) ↔
      labelAbsent (supportPacketTree A S hS) sign ⟨j.castSucc, a⟩ := by
  classical
  apply not_iff_not.mp
  rw [supportTree_prefix_present A S hS sign (PacketLabel.child j a 0) (by change 0 < j.val + 1; omega),
    supportTree_prefix_present A S hS sign ⟨j.castSucc, a⟩ positive]
  constructor
  · rintro ⟨ν, support, agrees⟩
    refine ⟨ν, support, fun l => ?_⟩
    simpa only [PacketLabel.child, Fin.snoc_castSucc, Fin.val_castSucc] using agrees l.castSucc
  · rintro ⟨ν, support, agrees⟩
    refine ⟨ν, support, fun l => ?_⟩
    induction l using Fin.lastCases with
    | last => simpa only [PacketLabel.child, Fin.snoc_last, Fin.val_last] using unused ν support
    | cast l => simpa only [PacketLabel.child, Fin.snoc_castSucc, Fin.val_castSucc] using agrees l

/-- Every child of an absent label of positive depth is absent. -/
theorem supportTree_absent_child (A : PairedArray m n b)
    (S : Set (Retest.FlagExponent m)) (hS : Retest.PrefixLeftFinite S)
    (sign : Bool) (j : Fin m) (positive : 0 < j.val) (a : Space j.val) (c : ℝ)
    (absent : labelAbsent (supportPacketTree A S hS) sign ⟨j.castSucc, a⟩) :
    labelAbsent (supportPacketTree A S hS) sign (PacketLabel.child j a c) := by
  classical
  by_contra present
  obtain ⟨ν, support, agrees⟩ := (supportTree_prefix_present A S hS sign (PacketLabel.child j a c)
    (by change 0 < j.val + 1; omega)).mp present
  refine (supportTree_prefix_present A S hS sign ⟨j.castSucc, a⟩ positive).mpr ⟨ν, support, fun l => ?_⟩ absent
  simpa only [PacketLabel.child, Fin.snoc_castSucc, Fin.val_castSucc] using agrees l.castSucc

#print axioms supportTree_unused_zero_child
#print axioms supportTree_absent_child

end Hilbert16.OneRateLayers
