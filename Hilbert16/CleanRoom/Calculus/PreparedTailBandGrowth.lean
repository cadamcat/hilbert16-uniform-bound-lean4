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
import Hilbert16.CleanRoom.Calculus.PositiveDecayAt
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PositiveFringeSymbolGrowth
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.ExpLinear
/-! # Growth of a selected tail jet below its side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q S : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {V : PacketAtlas Tag F n b} {B : DifferentiatedPacketBounds A E}
  {L : ∀ i, TailEvalOn S V (E i)}

/-- The selected tail label's band estimate reads its actual germ at the scale
of its own band with the entering exceptional term.
Source: `03-separation.tex:149–172`; `04-calculus.tex:95–109,288–309`. -/
theorem tail_germJet_bound_belowSide (X : TailBoundsOn S V A E B L)
    (backstep : S.backstep = R.backstep) (labels : Q.labels ⊆ S.labels)
    (rates : CommonFar A A.threshold) {K : ℝ} (growth : TailLabelGrowth Q S V A L K) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign (j : Fin m) (α : Space j.val), (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Q.labels →
        ∀ w ∈ Q.derivatives, ∀ z, z ∈ ((A.test i).geometry.room sign j).belowSide →
        (A.test i).InWindow H z.re →
        ‖germJet (V.raw sign ⟨j.castSucc, α⟩) ((E i).lift sign j) ((A.test i).input z) w‖ ≤
          Real.exp (K * (((A.test i).geometry.determination sign j).scale j z).re +
            K * (A.test i).path.enteringExceptional j) := by
  obtain ⟨Hg, names, grow, _⟩ := growth
  let H : RateThreshold m := ⟨X.threshold.comparisons ++ Hg.comparisons⟩
  have common {T : RateThreshold m}
      (named : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) : CommonFar A T := by
    intro e he
    obtain ⟨t, ht, same⟩ := named e he
    rw [same]
    exact rates t ht
  refine ⟨H, (common X.threshold_expressions).append (common names), ?_⟩
  intro i sign j α label w word z below target
  have starts : (A.test i).workingAnchor - S.backstep ≤ z.re := by
    rw [backstep]
    exact target.1
  have tailBelow : z ∈ (((A.test i).onTail S (L i).room).geometry.room sign j).belowSide := by
    refine ⟨?_, below.2⟩
    change z ∈ (((A.test i).geometry.restrictStart ((A.test i).workingAnchor - S.backstep)
      (L i).room.angles).room sign j).domain
    rw [(A.test i).geometry.restrictStart_domain, backstep]
    exact ⟨below.1, (A.test i).cut_lt_re_of_mem_room below.1⟩
  have demandQ : ((A.test i).onTail S (L i).room).MainDemandAt Q sign ⟨j.castSucc, α⟩ z :=
    Or.inl ⟨j, α, rfl, label, tailBelow⟩
  have demandS : (A.test i).MainDemandAt S sign ⟨j.castSucc, α⟩ z :=
    Or.inl ⟨j, α, rfl, labels label, below⟩
  obtain ⟨readyX, readyG⟩ := (RateThreshold.ready_append X.threshold Hg).mp target.2
  have admitted := X.coverage i sign ⟨j.castSucc, α⟩ z ⟨starts, readyX⟩ demandS
  have estimate := grow i sign j α w word z ⟨⟨tailBelow, starts, readyG⟩, demandQ⟩
  have germ := evaluation_jet_eq_germJet ((L i).raw sign ⟨j.castSucc, α⟩) admitted w
  rw [(L i).lift sign j α] at germ
  rw [← germ]
  exact Hilbert16.ExponentialMonomial.norm_le_exp_of_logPlusNorm estimate

/-- An affine estimate of the entering loss yields growth at the current
band scale along the selected sequence. A bounded entering loss contributes
only a prefactor. Source: `03-separation.tex:149–172`. -/
theorem tail_germJet_belowSide_growth_of_enteringEstimate (X : TailBoundsOn S V A E B L)
    (backstep : S.backstep = R.backstep) (labels : Q.labels ⊆ S.labels)
    (rates : CommonFar A A.threshold) {K : ℝ} (growth : TailLabelGrowth Q S V A L K)
    (sign : Bool) (j : Fin m) (α : Space j.val) (label : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Q.labels)
    (w : List (ComplexDerivativeSlot (n + k))) (word : w ∈ Q.derivatives) (i : ℕ → ι) (z : ℕ → ℂ)
    (below : ∀ q, z q ∈ ((A.test (i q)).geometry.room sign j).belowSide)
    (extra offset : ℝ)
    (entering : ∀ᶠ q in atTop, K * (A.test (i q)).path.enteringExceptional j ≤
      extra * (((A.test (i q)).geometry.determination sign j).scale j (z q)).re + offset) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ((∀ᶠ q in atTop, (A.test (i q)).InWindow H (z q).re) →
        ExpGrowthAt (K + extra)
          (fun q => germJet (V.raw sign ⟨j.castSucc, α⟩) ((E (i q)).lift sign j) ((A.test (i q)).input (z q)) w)
          (fun q => (((A.test (i q)).geometry.determination sign j).scale j (z q)).re)) := by
  obtain ⟨H, common, bound⟩ := tail_germJet_bound_belowSide X backstep labels rates growth
  refine ⟨H, common, fun window => ⟨Real.exp offset, ?_⟩⟩
  filter_upwards [window, entering] with q ready paid
  refine (bound (i q) sign j α label w word (z q) (below q) ready).trans ?_
  rw [← Real.exp_add, add_mul]
  apply Real.exp_le_exp.mpr
  linarith

#print axioms tail_germJet_bound_belowSide
#print axioms tail_germJet_belowSide_growth_of_enteringEstimate

end Hilbert16.CleanRoom
