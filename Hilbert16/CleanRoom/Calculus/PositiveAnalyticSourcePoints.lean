import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBackgrounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLossPoints
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLosses
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRawDecomposition
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSources
/-! # The factors at an output source point

At a nonzero point of an output source in its paid region, the source it comes from is active:
a member's source or a frame source. There the source's own losses bound its cost from below and
its cutoff rule and scales, and the cross losses bound the frame's and every member's factors: at a
cutoff by the source's cost, at a join of an earlier node by the join cost, with the common join
weight. At a frame source the frame's own losses give its factors, with its join weight raised to
the common one.
Source: `03-separation.tex:174–205`, `04-calculus.tex:407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Factors from a source's own losses -/

section Own

variable {C' : PacketCore Tag F n b} {O : PacketRequest m n k b} {ι : Type}
  {fam : ControlledPacketTests F b O ι} {E' : ∀ i, PacketEvaluation C' (fam.test i)}
  {U : UniformPacketBounds fam E'} {D : FixedSourceLossData fam E' U} {ε K : ℝ}
  {Hc : RateThreshold m}

/-- At an active cutoff point of a source, its own losses bound its factors. -/
theorem factorsAt_of_own (hown : NumericalSourceLossBounds fam E' U D ε K Hc)
    (t : PacketSourceIndex U) (hj : t.term.mechanism.joinIndex = none) {z : ℂ}
    (hz : z ∈ t.active) (hr : Hc.Ready (fam.test t.member).path z.re) :
    NumericalLossFactorsAt U D ε K t.member t.sign t.band z (t.term.cost z) :=
  ⟨fun sign' α hd word hw hloss => hown.cutoff_raw_loss t hj sign' α word hw z hz hr hd hloss,
    fun sign' j' α l hreq word hw hd hdom =>
      hown.cutoff_background_raw_loss t hj sign' j' α l hreq word hw z hz hr hd hdom,
    fun l word hw => hown.cutoff_background_loss t hj l word hw z hz hr,
    fun r hr' hband word hw => hown.cutoff_normalization_loss t hj r hr' hband word hw z hz hr⟩

/-- At an active join point of a source, its own losses bound its join factors. -/
theorem joinFactorsAt_of_own (hown : NumericalSourceLossBounds fam E' U D ε K Hc)
    (t : PacketSourceIndex U) {node : Fin m} (hj : t.term.mechanism.joinIndex = some node)
    {z : ℂ} (hz : z ∈ t.active) (hr : Hc.Ready (fam.test t.member).path z.re) :
    NumericalJoinLossFactorsAt U D ε K D.joinWeight t.member t.sign node z :=
  ⟨fun r hr' hband word hw hcol =>
      hown.join_normalization_loss t node hj r hr' hband word hw z hz hr hcol,
    fun r hr' hlt word hw hroom =>
      hown.later_join_normalization_loss t node hj r hr' hlt word hw z hz hr hroom,
    hown.join_factor_loss t node hj z hz hr⟩

/-- Join factors bounded with a join weight are bounded with every larger one. -/
theorem joinFactorsAt_mono_weight {w w' : ℝ} (hw : w ≤ w') {i : ι} {sign : Bool} {node : Fin m}
    {z : ℂ} (hf : NumericalJoinLossFactorsAt U D ε K w i sign node z) :
    NumericalJoinLossFactorsAt U D ε K w' i sign node z := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun r hr hband word hword hcol => (h1 r hr hband word hword hcol).trans ?_, h2, h3⟩
  have hs := (fam.test i).geometry.scale_re_positive (le_refl node) hcol.1
  have := mul_le_mul_of_nonneg_right hw hs.le
  linarith

end Own

/-! ## The factors at an output source point -/

section Point

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (htay : R.taylorOrder = O.taylorOrder)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  (J : AnalyticJointEstimates fam E Em) (cB lam : ℝ)
  {Hc : RateThreshold m} {ε K ε₁ K₁ : ℝ}
  (hownM : ∀ e, NumericalSourceLossBounds fam (fun i => Em i e) (J.member e).toUniformPacketBounds
    (J.member e).fixedSourceLossData ε K Hc)
  (hownC : NumericalSourceLossBounds fam E J.context.toUniformPacketBounds
    J.context.fixedSourceLossData ε K Hc)
  (hCM : ∀ e (t : PacketSourceIndex (J.member e).toUniformPacketBounds),
    NumericalCrossLossAt J.context.toUniformPacketBounds J.context.fixedSourceLossData t Hc ε K
      J.joinWeight)
  (hMM : ∀ e e' (t : PacketSourceIndex (J.member e).toUniformPacketBounds),
    NumericalCrossLossAt (J.member e').toUniformPacketBounds (J.member e').fixedSourceLossData t
      Hc ε₁ K₁ J.joinWeight)
  (hMC : ∀ e' (t : PacketSourceIndex J.context.toUniformPacketBounds),
    NumericalCrossLossAt (J.member e').toUniformPacketBounds (J.member e').fixedSourceLossData t
      Hc ε₁ K₁ J.joinWeight)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

include hownM hownC hCM hMM hMC in
/-- **The factors at an output source point.** At a nonzero point of an output source in its
paid region, ready at the threshold of the losses: the source's cost is large; at a cutoff, the
frame's factors are bounded by the loss level times the cost, every member's by the letter level
times the cost, and the scales by the loss level times the cost; at a join of an earlier node, the
frame's and every member's join factors are bounded with the common join weight; and the source's
cutoff rule is bounded by the loss level times the cost. -/
theorem outputSource_point {i : ι} {sign : Bool} {j : Fin m} {Hth : RateThreshold m}
    {a : PacketAtom (core H rm)} {src : PacketSource (Out i) sign j Hth}
    (hs : OutputSourceOf H rm h htay fam E Em window ready covers J J.context cB lam i sign j a src)
    {z : ℂ} (hz : z ∈ ((fam.weaken h htay).test i).sourceRegion Hth sign j a)
    (hv : src.value z ≠ 0) (hr : Hc.Ready (fam.test i).path z.re) :
    1 ≤ ε * src.cost z ∧
    (src.mechanism.joinIndex = none →
      NumericalLossFactorsAt J.context.toUniformPacketBounds J.context.fixedSourceLossData ε K i
          sign j z (src.cost z) ∧
        (∀ e', NumericalLossFactorsAt (J.member e').toUniformPacketBounds
          (J.member e').fixedSourceLossData ε₁ K₁ i sign j z (src.cost z)) ∧
        ∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((fam.test i).geometry.room sign' j').domain →
          |(((fam.test i).geometry.determination sign' j').scale l z).re| +
              logPlusNorm (((fam.test i).geometry.determination sign' j').scale l z) ≤
            ε * src.cost z + K) ∧
    (∀ node, src.mechanism.joinIndex = some node →
      NumericalJoinLossFactorsAt J.context.toUniformPacketBounds J.context.fixedSourceLossData ε K
          J.joinWeight i sign node z ∧
        ∀ e', NumericalJoinLossFactorsAt (J.member e').toUniformPacketBounds
          (J.member e').fixedSourceLossData ε₁ K₁ J.joinWeight i sign node z) ∧
    (∀ c rr hrr hd hl cos hc, src.mechanism = SourceMechanism.cutoff c rr hrr hd hl cos hc →
      ∀ word ∈ R.derivatives,
        logPlusNorm (((Out i).cutoff c).jet word z) ≤ ε * src.cost z + K) := by
  rcases hs with ⟨c₀, -, -, e, atom, hreq, w', hw', d', r, hmech, hcost, -, -, -, hact⟩ |
    ⟨atom, hreq, w', hw', d', r, hmech, hcost, -, -, -, hact⟩
  · let t : PacketSourceIndex (J.member e).toUniformPacketBounds :=
      ⟨i, sign, j, atom, hreq, w', hw', d', r⟩
    have hz' : z ∈ t.active := hact z hv
    rw [hcost]
    refine ⟨(hownM e).cost_large t z hz' hr, fun hj => ?_, fun node hj => ?_, ?_⟩
    · rw [hmech, memberMechanism_joinIndex] at hj
      exact ⟨(hCM e t).1 hj z hz' hr, fun e' => (hMM e e' t).1 hj z hz' hr,
        fun sign' j' l hjl hroom => (hownM e).cutoff_scale_loss t hj sign' j' l hjl z hz' hr hroom⟩
    · rw [hmech, memberMechanism_joinIndex] at hj
      exact ⟨(hCM e t).2 node hj z hz' hr, fun e' => (hMM e e' t).2 node hj z hz' hr⟩
    · intro c rr hrr hd hl cos hc hcut word hw
      rw [hmech] at hcut
      obtain ⟨c', rfl, hμ⟩ := memberMechanism_eq_cutoff H rm e hcut
      exact (hownM e).cutoff_rule_loss t c' rr hrr hd hl cos hc hμ word (h.2.2.1 hw) z hz' hr
  · let t : PacketSourceIndex J.context.toUniformPacketBounds :=
      ⟨i, sign, j, atom, hreq, w', hw', d', r⟩
    have hz' : z ∈ t.active := hact z hz hv
    rw [hcost]
    refine ⟨hownC.cost_large t z hz' hr, fun hj => ?_, fun node hj => ?_, ?_⟩
    · rw [hmech, frameMechanism_joinIndex] at hj
      exact ⟨factorsAt_of_own hownC t hj hz' hr, fun e' => (hMC e' t).1 hj z hz' hr,
        fun sign' j' l hjl hroom => hownC.cutoff_scale_loss t hj sign' j' l hjl z hz' hr hroom⟩
    · rw [hmech, frameMechanism_joinIndex] at hj
      exact ⟨joinFactorsAt_mono_weight J.context_weight (joinFactorsAt_of_own hownC t hj hz' hr),
        fun e' => (hMC e' t).2 node hj z hz' hr⟩
    · intro c rr hrr hd hl cos hc hcut word hw
      rw [hmech] at hcut
      obtain ⟨c', rfl, hμ⟩ := frameMechanism_eq_cutoff H rm hcut
      exact hownC.cutoff_rule_loss t c' rr hrr hd hl cos hc hμ word (h.2.2.1 hw) z hz' hr

end Point

#print axioms factorsAt_of_own
#print axioms joinFactorsAt_of_own
#print axioms joinFactorsAt_mono_weight
#print axioms outputSource_point

end Hilbert16.CleanRoom.PositiveAnalytic
