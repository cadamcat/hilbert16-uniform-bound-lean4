import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveFringeSymbolGrowth
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.ExpLinear
/-! # Growth of a selected tail jet on its owning fringe -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q S : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {V : PacketAtlas Tag F n b} {B : DifferentiatedPacketBounds A E}
  {L : ∀ i, TailEvalOn S V (E i)}

/-- The selected tail label's side-growth estimate reads its actual germ
at the scale of its own band, on the owning fringe.
Source: `03-separation.tex:149–172`; `04-calculus.tex:95–109,288–309`. -/
theorem tail_germJet_bound_on_owning_fringe (X : TailBoundsOn S V A E B L)
    (backstep : S.backstep = R.backstep) (labels : Q.labels ⊆ S.labels)
    (rates : CommonFar A A.threshold) {K : ℝ} (growth : TailLabelGrowth Q S V A L K) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign (j : Fin m) (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Q.labels →
        ∀ w ∈ Q.derivatives, ∀ z, z ∈ ((A.test i).geometry.room sign j).fringe →
        (A.test i).InWindow H z.re →
        ‖germJet (V.raw sign ⟨j.castSucc, α⟩) ((E i).lift sign j) ((A.test i).input z) w‖ ≤
          Real.exp (K * (((A.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨Hg, names, _, grow⟩ := growth
  let H : RateThreshold m := ⟨X.threshold.comparisons ++ Hg.comparisons⟩
  have common {T : RateThreshold m}
      (named : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) : CommonFar A T := by
    intro e he
    obtain ⟨t, ht, same⟩ := named e he
    rw [same]
    exact rates t ht
  refine ⟨H, (common X.threshold_expressions).append (common names), ?_⟩
  intro i sign j α label w word z fringe target
  have starts : (A.test i).workingAnchor - S.backstep ≤ z.re := by
    rw [backstep]
    exact target.1
  have tailFringe : z ∈ (((A.test i).onTail S (L i).room).geometry.room sign j).fringe := by
    change z ∈ (((A.test i).geometry.restrictStart ((A.test i).workingAnchor - S.backstep)
      (L i).room.angles).room sign j).fringe
    rw [(A.test i).geometry.restrictStart_fringe]
    rw [backstep]
    exact ⟨fringe, (A.test i).cut_lt_re_of_mem_room fringe.1⟩
  have below := BandRoom.fringe_subset_belowSide _ fringe
  have demandQ : (A.test i).MainDemandAt Q sign ⟨j.castSucc, α⟩ z :=
    Or.inl ⟨j, α, rfl, label, below⟩
  have demandS : (A.test i).MainDemandAt S sign ⟨j.castSucc, α⟩ z :=
    Or.inl ⟨j, α, rfl, labels label, below⟩
  obtain ⟨readyX, readyG⟩ := (RateThreshold.ready_append X.threshold Hg).mp target.2
  have admitted := X.coverage i sign ⟨j.castSucc, α⟩ z ⟨starts, readyX⟩ demandS
  have estimate := grow i sign j α w word z ⟨tailFringe, starts, readyG⟩ demandQ
  have germ := evaluation_jet_eq_germJet ((L i).raw sign ⟨j.castSucc, α⟩) admitted w
  rw [(L i).lift sign j α] at germ
  rw [← germ]
  exact Hilbert16.ExponentialMonomial.norm_le_exp_of_logPlusNorm estimate

#print axioms tail_germJet_bound_on_owning_fringe

end Hilbert16.CleanRoom
