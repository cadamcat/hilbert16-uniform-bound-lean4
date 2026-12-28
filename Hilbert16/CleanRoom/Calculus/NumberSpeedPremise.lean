import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberZeroUpgrade
import Hilbert16.CleanRoom.Calculus.NumberZeroUpgradeBound
/-! # The speed number of the relative gaps

A record of the relative gap speed (`GapSpeedBelow`): on every member, past a level `L₀` of the next reference
logarithm and of the gap, the relative speed of the gap between two adjacent bands is at most `N` times the next rate.
For a datum it is asked of every selected history family at the datum's rate constant (`DatumGapSpeed`), a named premise
whose producer is the explicit rules of the paths. The upgrade of a selected zero subtree at a precision fixed by numbers
reads it in this form. Source: `02-flags.tex:280–502`; `03-separation.tex:617–760`. -/

set_option autoImplicit false

open Set Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The relative gap speed of the members is at most `N` times the next rate past the level `L₀` of the next reference
logarithm and of the gap. -/
def GapSpeedBelow {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) (N L₀ : ℝ) : Prop :=
  ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
    L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
    L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
    ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
        ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
      N * (A.test i).path.rate ⟨j.val + 1, hj⟩ u

/-- Every selected history family of the datum at its rate constant has relative gap speed at most `N` past some
level (named premise). -/
def DatumGapSpeed (D : PacketData C) (N : ℝ) : Prop :=
  ∀ R : PacketRequest m n k b,
    ∀ S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R,
      ∃ L₀ : ℝ, GapSpeedBelow S.family N L₀

/-- The upgrade of a selected zero subtree at a precision fixed by numbers, with the speed number of the datum. -/
theorem controlled_zero_subtree_preceding_upgrade_ge_of_speed {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (selection : SelectedCoupledFamily D.pathSupply G)
    (hp : 0 < p.val) (zero : CoupledSubtreeZero C p ell)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ)
    (anchor : ∀ i, (S.family.test i).workingAnchor ≤ (S.family.test i).path.anchor + offset)
    (B : CoupledProxyFamily G) (Kstart : ℝ)
    (starts : ∀ i, (B.narrowing i).geometry.commonStart ≤ (S.family.test i).workingAnchor + Kstart)
    (e : ℝ) (he : 0 < e) (heps : ∀ i j, e ≤ (S.family.test i).geometry.epsilon j)
    (N : ℝ) (hN : 0 ≤ N) (speed : DatumGapSpeed D N)
    (acoef : ℝ) (hacoefpos : 0 < acoef)
    (hacoeff : ∀ r child, 0 < F.coefficient r child → acoef ≤ F.coefficient r child)
    (σ₀ c₀ ε₀ : ℝ) (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ G.sourcePrecision) (hc : B.comparison ≤ c₀)
    (hε : ∑ j, Q.epsilon j ≤ ε₀) :
    ∃ (U : PrecedingTransitionUpgrade G B) (K : ℝ),
      0 ≤ K ∧ (∀ i, (B.narrowing i).geometry.commonStart ≤ (S.family.test i).workingAnchor + K) ∧
      zeroUpgradeRate m σ₀ e c₀ N acoef (∑ r, ∑ l, |F.coefficient r l|) ε₀ ≤ U.precision := by
  obtain ⟨L₀, hspeed⟩ := speed R S
  exact controlled_zero_subtree_preceding_upgrade_ge S G Q selection hp zero clock offset anchor B Kstart starts
    e he heps N L₀ hN hspeed acoef hacoefpos hacoeff σ₀ c₀ ε₀ hσ₀ hσ hc hε

#print axioms controlled_zero_subtree_preceding_upgrade_ge_of_speed

end Hilbert16.CleanRoom
