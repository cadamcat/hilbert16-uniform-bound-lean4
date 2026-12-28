import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SelectedChildDemand
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.ControlledZeroUpgrade
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The angular upgrade for a selected negative child of the zero prefix -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A terminal leaf extending a negative child of the zero prefix has
its first negative coordinate at the child's owning band. This gives
zero for both signs throughout the whole subtree.
Source: `04-calculus.tex:494–537`. -/
theorem negativeChild_zeroSubtree (positive : C.tree.array.IsPositive)
    (band : Fin m) {a : ℝ} (negative : a < 0) :
    ZeroSubtree C.tree (PacketLabel.child band 0 a) := by
  intro sign ν extension
  have before (i : Fin m) (hi : i < band) : exponentCoordinates m ν i = (0 : Space m) i := by
    have hi' : i.val < band.val := hi
    have member := extension (⟨i.val, Nat.lt_trans hi' (Nat.lt_succ_self _)⟩ : Fin (band.val + 1))
    change exponentCoordinates m ν i =
      (Fin.snoc (0 : Space band.val) a : Space (band.val + 1))
        ((⟨i.val, hi'⟩ : Fin band.val).castSucc) at member
    simpa only [Fin.snoc_castSucc, Pi.zero_apply] using member
  have active := extension (Fin.last band.val)
  change exponentCoordinates m ν band =
    (Fin.snoc (0 : Space band.val) a : Space (band.val + 1)) (Fin.last band.val) at active
  rw [Fin.snoc_last] at active
  have lower := exponentOfCoordinates_lt_of_first_difference (exponentCoordinates m ν) 0 band before
    (show exponentCoordinates m ν band < (0 : Space m) band by rw [active, Pi.zero_apply]; exact negative)
  exact positive sign ν (by simpa only [exponentOfCoordinates_coordinates, exponentOfCoordinates_zero] using lower)

/-- Use the selected old coupled histories for this actual child. The
preceding upgrade then pays its owning-fringe value with one common
precision and starting allowance.
Source: `03-separation.tex:959–1058,1335–1407`; `04-calculus.tex:494–537,540–558`. -/
theorem selectedNegativeChild_precedingUpgrade {D : PacketData C} {R : PacketRequest m n k b}
    (positive : C.tree.array.IsPositive) (band : Fin m) (next : band.val + 1 < m)
    {a : ℝ} (negative : a < 0)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (G : CoupledFamily S.family S.evaluation (⟨band.val + 1, next⟩ : Fin m)
      (Function.update (0 : Space m) band a))
    (Q : CoupledQuantitativeControl G) (selection : SelectedCoupledFamily D.pathSupply G)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ i, (S.family.test i).workingAnchor ≤ (S.family.test i).path.anchor + offset) :
    ∃ (B : CoupledProxyFamily G) (_ : PrecedingTransitionUpgrade G B) (K : ℝ),
      0 ≤ K ∧ ∀ i, (B.narrowing i).geometry.commonStart ≤ (S.family.test i).workingAnchor + K := by
  have same := child_label_next_prefix band (0 : Space m) a next
  have zero := negativeChild_zeroSubtree positive band negative
  change ZeroSubtree C.tree (PacketLabel.child band (prefixCoefficients (0 : Space m) band) a) at zero
  rw [same] at zero
  exact controlled_zero_subtree_preceding_upgrade S G Q selection (Nat.zero_lt_succ _) zero clock offset anchor

#print axioms Hilbert16.InversePackets.DatumEstimates.controlled_zero_subtree_preceding_upgrade
#print axioms negativeChild_zeroSubtree
#print axioms selectedNegativeChild_precedingUpgrade

end Hilbert16.CleanRoom
