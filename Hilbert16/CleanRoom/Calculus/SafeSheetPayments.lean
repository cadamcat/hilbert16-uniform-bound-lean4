import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NormalizationGrowth
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
/-! # Improved old bounds at a safe sheet input

A safe column improves the sizes of the old raw jets at that column and
in its active entering windows. The old off-collar trials still provide
the defect bounds of the same germs.
Source: `03-separation.tex:149–205`; `04-calculus.tex:101–127,1077–1086`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open scoped Topology

/-- An evaluation of the same germ can replace the jet bound while the
original representative still pays all antiholomorphic derivatives. -/
theorem LiftedBound.with_jet_bound {Tag : Type} {d N : ℕ} {g : LiftedFunction Tag N} {L : Tag}
    {x : ComplexSpace N} {size size' mass : ℝ} (h : LiftedBound g L x d size mass)
    {D : Set ℂ} {input : ℂ → ComplexSpace N} (E : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D)
    (tag : E.lift = L) (atPoint : input z = x)
    (jets : ∀ w : List (ComplexDerivativeSlot N), w.length ≤ d → ‖E.jet w z‖ ≤ size') :
    LiftedBound g L x d size' mass := by
  obtain ⟨r, bounds⟩ := h
  obtain ⟨s⟩ := exists_representative E hz
  let observed : RepresentativeAt g L x := ⟨s.representative, atPoint ▸ s.contains, s.same_lift.trans tag⟩
  have agrees := representative_germ r observed
  refine ⟨r, fun w hw => ⟨?_, (bounds w hw).2⟩⟩
  rw [(jet_congr agrees w).eq_of_nhds]
  have atObserved := congrArg (complexIndependentJet w (g.value s.representative)) atPoint
  exact (le_of_eq (congrArg norm atObserved.symm)).trans
    ((le_of_eq (congrArg norm (evaluation_jet E hz s w).symm)).trans (jets w hw))

section Raw

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} (U : UniformPacketBounds A E)
  {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val} {z : ℂ} {L : Tag}
  {size mass : ℝ} {d : ℕ}
  (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ R.derivatives)
  (ready : (A.test i).InWindow U.threshold z.re)

include U words ready in
theorem raw_paid_at_safe_input
    (asked : (A.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z)
    (tag : (E i).lift sign j = L)
    (prior : LiftedBound (C.raw sign ⟨j.castSucc, α⟩) L ((A.test i).input z) d size mass)
    (growth : ∀ w ∈ R.derivatives, logPlusNorm (((E i).raw sign ⟨j.castSucc, α⟩).jet w z) ≤
      U.constant * (((A.test i).geometry.determination sign j).scale j z).re) :
    LiftedBound (C.raw sign ⟨j.castSucc, α⟩) L ((A.test i).input z) d
      (Real.exp (U.constant * (((A.test i).geometry.determination sign j).scale j z).re)) mass :=
  prior.with_jet_bound ((E i).raw sign ⟨j.castSucc, α⟩) ((U.coverage i z ready).1 _ _ asked)
    (((E i).raw_lift sign j α).trans tag) rfl (fun w hw => norm_le_of_logPlus (growth w (words w hw)))

include U words ready in
theorem background_paid_at_safe_input {l : Fin m}
    (asked : (A.test i).BackgroundDemandAt R l sign ⟨j.castSucc, α⟩ z)
    (tag : (E i).lift sign j = L)
    (prior : LiftedBound ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩) L ((A.test i).input z) d size mass)
    (growth : ∀ w ∈ R.derivatives, logPlusNorm (((E i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z) ≤
      U.constant * (((A.test i).geometry.determination sign j).scale j z).re) :
    LiftedBound ((C.backgroundAtlas l).raw sign ⟨j.castSucc, α⟩) L ((A.test i).input z) d
      (Real.exp (U.constant * (((A.test i).geometry.determination sign j).scale j z).re)) mass := by
  obtain ⟨a, ha, side, node, label, own, place⟩ := asked
  have domain := (U.coverage i z ready).2 a ha l node own place
  rw [side, label] at domain
  exact prior.with_jet_bound ((E i).backgroundRaw l sign ⟨j.castSucc, α⟩) domain
    (((E i).backgroundRaw_lift l sign j α).trans tag) rfl (fun w hw => norm_le_of_logPlus (growth w (words w hw)))

end Raw

#print axioms LiftedBound.with_jet_bound
#print axioms raw_paid_at_safe_input
#print axioms background_paid_at_safe_input

end Hilbert16.CleanRoom.Series
