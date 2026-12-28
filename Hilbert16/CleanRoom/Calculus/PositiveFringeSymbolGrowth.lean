import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveChildren
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Growth of a tail jet on the preceding fringe

A requested tail atom is represented by its evaluation at the lift of its band.
On the preceding fringe it is already below the side of its own band. Its growth at that band,
including the entering exceptional term, is absorbed by the scale of the preceding band once
the side weight pays the growth coefficient.
Source: `03-separation.tex:142–172`; `04-calculus.tex:291–309,513–534`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q S : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {V : PacketAtlas Tag F n b} {B : DifferentiatedPacketBounds A E}
  {L : ∀ i, TailEvalOn S V (E i)}

/-- Growth of a requested tail jet, as a germ at the next lift, on a nonterminal fringe.
A side weight chosen for the finite demand pays any positive exponent. -/
theorem tail_germJet_bound_on_preceding_fringe_at_rate (X : TailBoundsOn S V A E B L)
    (backstep : S.backstep = R.backstep) (labels : Q.labels ⊆ S.labels) (rates : CommonFar A A.threshold)
    {K η : ℝ} (growth : TailLabelGrowth Q S V A L K) (hη : 0 < η) (side : 2 * (K + 1) / η ≤ R.minimumSideWeight) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (α : Space (j.val + 1)),
        (sign, (⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) ∈ Q.labels →
        ∀ w ∈ Q.derivatives, ∀ z, z ∈ ((A.test i).geometry.room sign j).fringe →
        (A.test i).InWindow H z.re →
        ‖germJet (V.raw sign ⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩)
          ((E i).lift sign ⟨j.val + 1, hj⟩) ((A.test i).input z) w‖ ≤
          Real.exp (max K 0) * Real.exp (η * (((A.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨Hg, names, grow, _⟩ := growth
  obtain ⟨Hn, commonNext, next⟩ :=
    next_phase_growth_max B.toUniformPacketBounds K hη side
  let H : RateThreshold m := ⟨Hn.comparisons ++ (X.threshold.comparisons ++ Hg.comparisons)⟩
  have ofNames {T : RateThreshold m}
      (named : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
      CommonFar A T := by
    intro e he
    obtain ⟨t, ht, same⟩ := named e he
    rw [same]
    exact rates t ht
  have common : CommonFar A H := commonNext.append
    ((ofNames X.threshold_expressions).append (ofNames names))
  refine ⟨H, common, ?_⟩
  intro i sign j hj α label w word z fringe target
  let j' : Fin m := ⟨j.val + 1, hj⟩
  have starts : (A.test i).workingAnchor - S.backstep ≤ z.re := by
    rw [backstep]
    exact target.1
  have below := (SourceAlgebra.fringe_subset_next_belowSide (A.test i).geometry hj fringe).1
  have band : z ∈ (((A.test i).onTail S (L i).room).geometry.room sign j').belowSide := by
    refine ⟨?_, below.2⟩
    change z ∈ (((A.test i).geometry.restrictStart ((A.test i).workingAnchor - S.backstep)
      (L i).room.angles).room sign j').domain
    rw [(A.test i).geometry.restrictStart_domain]
    refine ⟨below.1, ?_⟩
    rw [backstep]
    exact (A.test i).cut_lt_re_of_mem_room below.1
  have demandQ : ((A.test i).onTail S (L i).room).MainDemandAt Q sign ⟨j'.castSucc, α⟩ z :=
    Or.inl ⟨j', α, rfl, label, band⟩
  have labelS : (sign, (⟨j'.castSucc, α⟩ : PacketLabel m)) ∈ S.labels := labels label
  have demandS : (A.test i).MainDemandAt S sign ⟨j'.castSucc, α⟩ z :=
    Or.inl ⟨j', α, rfl, labelS, below⟩
  obtain ⟨readyN, readyTail⟩ :=
    (RateThreshold.ready_append Hn ⟨X.threshold.comparisons ++ Hg.comparisons⟩).mp target.2
  obtain ⟨readyX, readyG⟩ := (RateThreshold.ready_append X.threshold Hg).mp readyTail
  have readyB : B.threshold.Ready (A.test i).path z.re := fun e he =>
    readyX e (X.threshold_base e he)
  have admitted := X.coverage i sign ⟨j'.castSucc, α⟩ z ⟨starts, readyX⟩ demandS
  have hbound := grow i sign j' α w word z ⟨⟨band, starts, readyG⟩, demandQ⟩
  have hnext := next i sign j hj z fringe readyB readyN _ hbound
  have hgerm := evaluation_jet_eq_germJet ((L i).raw sign ⟨j'.castSucc, α⟩) admitted w
  rw [(L i).lift sign j' α] at hgerm
  change ‖germJet _ ((E i).lift sign j') ((A.test i).input z) w‖ ≤ _
  rw [← hgerm]
  have estimate := Hilbert16.ExponentialMonomial.norm_le_exp_of_logPlusNorm hnext
  simpa only [Real.exp_add, mul_comm] using estimate

/-- The unit exponent specializes the same fringe estimate. -/
theorem tail_germJet_bound_on_preceding_fringe (X : TailBoundsOn S V A E B L)
    (backstep : S.backstep = R.backstep) (labels : Q.labels ⊆ S.labels) (rates : CommonFar A A.threshold)
    {K : ℝ} (growth : TailLabelGrowth Q S V A L K) (side : 2 * (K + 1) ≤ R.minimumSideWeight) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (α : Space (j.val + 1)),
        (sign, (⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩ : PacketLabel m)) ∈ Q.labels →
        ∀ w ∈ Q.derivatives, ∀ z, z ∈ ((A.test i).geometry.room sign j).fringe →
        (A.test i).InWindow H z.re →
        ‖germJet (V.raw sign ⟨(⟨j.val + 1, hj⟩ : Fin m).castSucc, α⟩)
          ((E i).lift sign ⟨j.val + 1, hj⟩) ((A.test i).input z) w‖ ≤
          Real.exp (max K 0) * Real.exp ((((A.test i).geometry.determination sign j).scale j z).re) := by
  simpa only [one_mul] using
    tail_germJet_bound_on_preceding_fringe_at_rate X backstep labels rates growth one_pos
      (by simpa only [div_one] using side)

#print axioms tail_germJet_bound_on_preceding_fringe_at_rate
#print axioms tail_germJet_bound_on_preceding_fringe

end Hilbert16.CleanRoom
