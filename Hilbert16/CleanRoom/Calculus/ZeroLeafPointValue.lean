import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.Separation.Pending.FirstLeafTargetPlanExists
import Hilbert16.CleanRoom.Calculus.InnerSidePlacement
import Hilbert16.Separation.Pending.FirstLeafProbeSupplyExists
import Hilbert16.Separation.Pending.PacketSuccessorClauses
/-! # The deleted children of a member at a point, from the zero-leaf chain

At a point of a member of a family, the value of a deleted child of the zero prefix is read from the zero-leaf chain
along a certified family through the point. A label which is not a child of the tree has the zero insertion as its raw
function, so its value vanishes wherever it is evaluated. A child upgraded along the chain is bounded at the point by
the common constant and precision of the upgrade, once the point lies on the selected fringe above its collar and the
far threshold of the upgrade is ready there: the chain's member has the input, the lift and the reference logarithms
of the certified test, and these are those of the member of the family at the point.
Source: `03-separation.tex:91–112,1065–1116,1336–1427`; `04-calculus.tex:494–509`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- Tests equal up to their requests have the same inputs. -/
theorem input_eq_of_heq {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (h : HEq T T') : T.input = T'.input := by
  subst hR
  rw [eq_of_heq h]

section Member

variable {D : PacketData C} {p : Fin m} {ell : Space m}

/-- Read the value of an earlier-child upgrade on another test at the
same input, lift and join cost. -/
theorem EarlierChildUpgrade.value_le_at {V : PacketPathSupply C D}
    {G : SelectedCoupledPrefix V p ell} {c : ℝ} (U : EarlierChildUpgrade G c)
    (hp : p.val + 1 < m) (sign : Bool) {R : PacketRequest m n k b} {O : PacketTest F n b R}
    (EO : PacketEvaluation C O) {z : ℂ}
    (input : G.test.input z = O.input z) (lift : (G.evaluation ()).lift = EO.lift)
    (refLog : G.test.path.referenceLog p z.re = O.path.referenceLog p z.re)
    (rate : G.test.path.rate p z.re = O.path.rate p z.re)
    (hzO : z ∈ EO.domain sign (PacketLabel.child p (prefixCoefficients ell p) c))
    (hz : z ∈ (U.selected.geometry.room sign p).fringe)
    (hheight : (U.selected.geometry.room sign p).good z.re +
      (U.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z)
    (hready : U.far.threshold.Ready G.test.path z.re) :
    ‖(EO.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).jet [] z‖ ≤
      U.constant * Real.exp (-U.precision * O.path.joinCost p z.re) := by
  have hcostEq : G.test.path.joinCost p z.re = O.path.joinCost p z.re := by
    unfold FreePath.joinCost FreePath.scale
    rw [refLog, rate]
  have hdom : z ∈ U.domain sign := U.covers_fringe sign z hz hheight hready
  have hliftM : ((G.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).lift =
      (G.evaluation ()).lift sign ⟨p.val + 1, hp⟩ :=
    (G.evaluation ()).raw_lift sign ⟨p.val + 1, hp⟩ (Fin.snoc (prefixCoefficients ell p) c)
  have hliftO : (EO.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).lift = EO.lift sign ⟨p.val + 1, hp⟩ :=
    EO.raw_lift sign ⟨p.val + 1, hp⟩ (Fin.snoc (prefixCoefficients ell p) c)
  have hl : (U.raw sign).lift = (EO.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)).lift := by
    rw [U.lift sign, hliftM, hliftO, lift]
  have hval := liftedEvaluation_value_eq (U.raw sign)
    (EO.raw sign (PacketLabel.child p (prefixCoefficients ell p) c)) hl hdom hzO input
  rw [← hval]
  simpa only [hcostEq] using U.bound sign z hz hheight hready

end Member

end Hilbert16.CleanRoom.Cleanup
