import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafFamiliesPackage
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.Pending.UniformFirstLeafChain
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The deleted children along the uniform chain at the zero exponent

For a positive packet the exponent zero is the first paired exponent once its coefficient does not vanish on both
sides, and the earlier children of the zero leaf at a band are the children of the zero prefix with negative exponent:
the children deleted by the cleanup. So along a certified joinless family of selected histories anchored at its
working anchors, the uniform first-leaf chain at the zero exponent upgrades every deleted child of every band before the
last, with one constant and one precision for the family: on the selected collar of each member, past its far
threshold, the raw of the deleted child is at most the constant times `exp (-precision * joinCost)`. This is the zeroth
order of the zero-subtree decay of the deleted children (`04-calculus.tex:505–509`).
Source: `03-separation.tex:901–907,1065–1116,1240–1256,1336–1427`; `04-calculus.tex:494–509`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The coordinates of the zero exponent are zero. -/
theorem exponentCoordinates_zero_exponent (m : ℕ) : exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
  have h := exponentCoordinates_ofCoordinates m (0 : Space m)
  rwa [exponentOfCoordinates_zero] at h

/-- The zero exponent is the first paired exponent of a positive packet whose zero coefficient does not vanish on both
sides. -/
theorem firstPairedExponent_zero (positive : C.tree.array.IsPositive)
    (paired : ∃ sign, (C.tree.array sign).coeff 0 ≠ 0) : FirstPairedExponent C 0 :=
  ⟨paired, fun sign μ hμ => positive sign μ hμ⟩

/-- A child of the zero prefix with negative exponent is an earlier child of the zero leaf. -/
theorem mem_earlierChildSet_zero {p : Fin m} {sign : Bool} {c : ℝ} (hc : c ∈ C.tree.children sign p 0)
    (hneg : c < 0) :
    c ∈ earlierChildSet C p (exponentCoordinates m 0) (exponentCoordinates m 0 p) := by
  rw [exponentCoordinates_zero_exponent]
  have hpre : prefixCoefficients (0 : Space m) p = 0 := funext fun _ => rfl
  refine ⟨?_, Set.mem_Iio.mpr hneg⟩
  rw [hpre]
  cases sign
  · exact Or.inr hc
  · exact Or.inl hc

/-- **The deleted children along the uniform chain at the zero exponent.** Along a certified joinless family of
selected histories anchored at its working anchors, whose room lies in the item domains of the root request and fits the
child requests of the zero leaf, the uniform first-leaf chain at the zero exponent upgrades every child of a zero prefix
with negative exponent, at every band before the last. -/
theorem exists_zeroLeaf_chain (D : PacketData C) (positive : C.tree.array.IsPositive)
    (paired : ∃ sign, (C.tree.array sign).coeff 0 ≠ 0) (successors : PacketSuccessorFamilies D)
    (R : PacketRequest m n k b) (S : ControlledHistoryFamily D R) (hS : D.uniform_forward_anchors.certified R S)
    (no_joins : R.retainedJoins = ∅)
    (anchored : ∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor)
    (rootItems : ∀ U, PacketRequest.NewItemDomain C R
      (firstLeafRootRequest F R (exponentCoordinates m 0)) U → closure R.ordinary.larger ⊆ U)
    (fits : ∀ (p : Fin m), p.val + 1 < m → ∀ R' : PacketRequest m n k b,
      R'.ordinary.larger ⊆ R.ordinary.larger → ∀ c : ℝ, (c = exponentCoordinates m 0 p ∨
        c ∈ earlierChildSet C p (exponentCoordinates m 0) (exponentCoordinates m 0 p)) →
        ∀ ε (hε : 0 < ε),
        OrdinaryRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε) ∧
          BackgroundRoomFits C R' (childRequestAt C R' p (exponentCoordinates m 0) c ε hε)) :
    ∃ chain : UniformFirstLeafChain D 0 S, ∀ (p : Fin m) (hp : p.val + 1 < m) (sign : Bool) (c : ℝ),
      c ∈ C.tree.children sign p 0 → c < 0 → Nonempty (UniformChildUpgrade (chain.node p) c) := by
  obtain ⟨chain⟩ := exists_uniform_first_leaf_chain D 0 (firstPairedExponent_zero positive paired) successors R S hS
    no_joins anchored rootItems fits
  exact ⟨chain, fun p hp sign c hc hneg => ⟨chain.earlier p hp c (mem_earlierChildSet_zero hc hneg)⟩⟩

/-- **The common bound of an upgrade**: on the selected collar of a member, past its far threshold and where the join
cost is nonnegative, the raw of the upgraded child is at most the common constant times `exp (-precision * joinCost)`
at the common precision. -/
theorem UniformChildUpgrade.common_bound {D : PacketData C} {p : Fin m} {ell : Space m}
    {P : UniformPrefixFamily D p ell} {c : ℝ} (U : UniformChildUpgrade P c) (q : ℕ) (sign : Bool) (z : ℂ)
    (hz : z ∈ ((U.upgrade q).selected.geometry.room sign p).fringe)
    (hheight : ((U.upgrade q).selected.geometry.room sign p).good z.re +
      ((U.upgrade q).selected.geometry.room sign p).collarWidth z.re < signedHeight sign z)
    (hready : (U.upgrade q).far.threshold.Ready (P.member q).test.path z.re)
    (hcost : 0 ≤ (P.member q).test.path.joinCost p z.re) :
    ‖(((U.upgrade q).raw sign).jet [] z)‖ ≤
      U.constant * Real.exp (-U.precision * (P.member q).test.path.joinCost p z.re) := by
  have h := (U.upgrade q).bound sign z hz hheight hready
  have hconst : (U.upgrade q).constant ≤ U.constant := U.constant_bound q
  have hprec : U.precision ≤ (U.upgrade q).precision := U.precision_bound q
  have hexp : Real.exp (-(U.upgrade q).precision * (P.member q).test.path.joinCost p z.re) ≤
      Real.exp (-U.precision * (P.member q).test.path.joinCost p z.re) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hpos : 0 < (U.upgrade q).constant := (U.upgrade q).constant_positive
  calc ‖(((U.upgrade q).raw sign).jet [] z)‖
      ≤ (U.upgrade q).constant * Real.exp (-(U.upgrade q).precision * (P.member q).test.path.joinCost p z.re) := h
    _ ≤ U.constant * Real.exp (-(U.upgrade q).precision * (P.member q).test.path.joinCost p z.re) :=
        mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le
    _ ≤ U.constant * Real.exp (-U.precision * (P.member q).test.path.joinCost p z.re) :=
        mul_le_mul_of_nonneg_left hexp (hpos.le.trans hconst)

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.exponentCoordinates_zero_exponent
#print axioms Hilbert16.CleanRoom.Cleanup.firstPairedExponent_zero
#print axioms Hilbert16.CleanRoom.Cleanup.mem_earlierChildSet_zero
#print axioms Hilbert16.CleanRoom.Cleanup.exists_zeroLeaf_chain
#print axioms Hilbert16.CleanRoom.Cleanup.UniformChildUpgrade.common_bound
