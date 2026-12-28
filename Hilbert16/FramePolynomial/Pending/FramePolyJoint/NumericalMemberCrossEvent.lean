import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FiniteNumericalEvents
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Numerical cross events from fixed source origins

Source: 03-separation.tex:149–204; 04-calculus.tex:407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι) {u : ℕ} (Z : Fin u → FrameAtom C)
  (seed : ∀ e i, PacketEvaluation (Z e).core
    ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i))
  (B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) u Z seed
    (fun _ _ _ _ => True))
  (c₀ : Fin u) (hc₀ : (Z c₀).core = C)
  (inp : Fin s → Fin u) (hinp : ∀ e, (Z (inp e)).core = A.core e)
  (hseed : ∀ x i sign j, (seed x i).lift sign j = (seed c₀ i).lift sign j)

local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T
  (frameJointContext B c₀ hc₀) (frameJointInputs A B inp hinp)
  (frameJointInputBands A B c₀ hc₀ inp hinp hseed)
local notation "OutTests" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl
local notation "Prep" => FrameJointPreparation A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed

local notation "Member" => FrameJointNumericalMemberData A p R X O hsrc hXO hRO T Z seed B
  c₀ hc₀ inp hinp hseed

private theorem scale_re_positive {P₀ : FreePath F} (G : AngularGeometry P₀)
    {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P₀.scale i z.re / (1 + P₀.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

private theorem numericalLossFactorsAt_mono_const
    {R₀ : PacketRequest m n k b} {A₀ : ControlledPacketTests F b R₀ ι}
    {C₀ : PacketCore Tag F n b} {E₀ : ∀ i, PacketEvaluation C₀ (A₀.test i)}
    (U : UniformPacketBounds A₀ E₀) (D : FixedSourceLossData A₀ E₀ U)
    {epsilon c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (cost : ℝ)
    (h : NumericalLossFactorsAt U D epsilon c₁ i sign j z cost) :
    NumericalLossFactorsAt U D epsilon c₂ i sign j z cost := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hadd : epsilon * cost + c₁ ≤ epsilon * cost + c₂ := by linarith
  exact ⟨fun sign' α hα word hw hz => (h1 sign' α hα word hw hz).trans hadd,
    fun sign' j' α l hl word hw use hz => (h2 sign' j' α l hl word hw use hz).trans hadd,
    fun l word hw => (h3 l word hw).trans hadd,
    fun r hr hb word hw => (h4 r hr hb word hw).trans hadd⟩

private theorem numericalJoinLossFactorsAt_mono_weight
    {R₀ : PacketRequest m n k b} {A₀ : ControlledPacketTests F b R₀ ι}
    {C₀ : PacketCore Tag F n b} {E₀ : ∀ i, PacketEvaluation C₀ (A₀.test i)}
    (U : UniformPacketBounds A₀ E₀) (D : FixedSourceLossData A₀ E₀ U) (epsilon c : ℝ)
    {w₀ w : ℝ} (hw : w₀ ≤ w) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (h : NumericalJoinLossFactorsAt U D epsilon c w₀ i sign j z) :
    NumericalJoinLossFactorsAt U D epsilon c w i sign j z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2, h3⟩
  intro r hr hrj word hword hz
  have hscale_nonneg : 0 ≤ (((A₀.test i).geometry.determination sign j).scale j z).re :=
    le_of_lt (scale_re_positive (A₀.test i).geometry le_rfl hz.1)
  have hmono : w₀ * (((A₀.test i).geometry.determination sign j).scale j z).re ≤
      w * (((A₀.test i).geometry.determination sign j).scale j z).re :=
    mul_le_mul_of_nonneg_right hw hscale_nonneg
  linarith [h1 r hr hrj word hword hz]

private theorem numericalJoinLossFactorsAt_mono_const
    {R₀ : PacketRequest m n k b} {A₀ : ControlledPacketTests F b R₀ ι}
    {C₀ : PacketCore Tag F n b} {E₀ : ∀ i, PacketEvaluation C₀ (A₀.test i)}
    (U : UniformPacketBounds A₀ E₀) (D : FixedSourceLossData A₀ E₀ U)
    {epsilon c₁ c₂ w : ℝ} (hc : c₁ ≤ c₂)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (h : NumericalJoinLossFactorsAt U D epsilon c₁ w i sign j z) :
    NumericalJoinLossFactorsAt U D epsilon c₂ w i sign j z := by
  obtain ⟨h1, h2, h3⟩ := h
  have hadd : epsilon * (A₀.test i).path.joinCost j z.re + c₁ ≤
      epsilon * (A₀.test i).path.joinCost j z.re + c₂ := by linarith
  refine ⟨?_, ?_, h3.mono hadd⟩
  · intro r hr hrj word hword hz
    linarith [h1 r hr hrj word hword hz]
  · intro r hr hjr word hword hz
    exact (h2 r hr hjr word hword hz).trans hadd

/-- Increasing the constant and adding comparisons preserves a loss bound
at the same active sources and the same join weight. -/
theorem _root_.Hilbert16.Blueprint.CrossLossAt.enlarge
    {Q₀ : PacketRequest m n k b} {T₀ : ControlledPacketTests F b Q₀ ι}
    {Cf Cs : PacketCore Tag F n b} {Ef : ∀ i, PacketEvaluation Cf (T₀.test i)}
    {Es : ∀ i, PacketEvaluation Cs (T₀.test i)}
    {Bf : DifferentiatedPacketBounds T₀ Ef} {Bs : UniformPacketBounds T₀ Es}
    {src : PacketSourceIndex Bs} {eta c K w : ℝ} {H H' : RateThreshold m}
    (loss : CrossLossAt Bf src H eta c w) (hc : c ≤ K)
    (sub : ∀ d ∈ H.comparisons, d ∈ H'.comparisons) : CrossLossAt Bf src H' eta K w := by
  refine ⟨?_, ?_⟩
  · intro hn z hz ready
    exact numericalLossFactorsAt_mono_const Bf.toUniformPacketBounds Bf.fixedSourceLossData hc
      src.member src.sign src.band z (src.term.cost z)
      (loss.1 hn z hz fun d hd => ready d (sub d hd))
  · intro j hj z hz ready
    exact numericalJoinLossFactorsAt_mono_const Bf.toUniformPacketBounds Bf.fixedSourceLossData hc
      src.member src.sign j z (loss.2 j hj z hz fun d hd => ready d (sub d hd))

private theorem eventuallyInFamilyThreshold_of_same_threshold
    {R₁ R₂ : PacketRequest m n k b}
    {A₁ : ControlledPacketTests F b R₁ ι} {A₂ : ControlledPacketTests F b R₂ ι}
    (hth : A₁.threshold = A₂.threshold) {Q : ℝ → RateThreshold m → Prop}
    (h : EventuallyInFamilyThreshold A₁ Q) :
    EventuallyInFamilyThreshold A₂ Q := by
  rcases h with ⟨K₀, H₀, h_in, hQ⟩
  exact ⟨K₀, H₀, fun cmp hcmp => hth ▸ h_in cmp hcmp, hQ⟩

/-- At fixed numerical cuts the polynomial's source origins transport the
cross losses of the actual old members. The output cut pays the preparation
and the old cut on the same path. The factor and shift precede both cuts.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–429. -/
theorem frameJointNumericalMember_crossLossAt (P : Prep) {y y' : FrameAtom C}
    (target : Member P y) (source : Member P y') :
    ∃ kappa offset : ℝ, 0 < kappa ∧ 0 ≤ offset ∧
      ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ HOld H : RateThreshold m,
        (∀ i v, H.Ready (T.test i).path v → P.threshold.Ready (T.test i).path v) →
        (∀ i v, H.Ready (T.test i).path v → HOld.Ready (T.test i).path v) →
        (∀ e e' (old : PacketSourceIndex (B.bounds e').toUniformPacketBounds),
          NumericalCrossLossAt (B.bounds e).toUniformPacketBounds
            (B.bounds e).fixedSourceLossData old HOld eta c (B.crossJoinWeight e e')) →
        ∀ src : PacketSourceIndex source.bounds.toUniformPacketBounds,
          NumericalCrossLossAt target.bounds.toUniformPacketBounds target.bounds.fixedSourceLossData
            src H (kappa * eta) (kappa * c + offset) P.w := by
  obtain ⟨kappa, offset, hkappa, hoffset, hcut_tr, hjoin_tr⟩ := target.factor_transport
  refine ⟨kappa, offset, by linarith, hoffset, ?_⟩
  intro eta c heta hc HOld H readyP readyOld hpair_at_c src
  obtain ⟨e', old, hmem, hsign, hband, hjoin, hcost, _hlower, _hprec, hact⟩ :=
    source.source_origin src
  refine ⟨?_, ?_⟩
  · intro hnone z hz hH_ready
    have hP_ready : P.threshold.Ready (T.test src.member).path z.re :=
      readyP src.member z.re hH_ready
    have hold_active : z ∈ old.active := hact z hz hP_ready
    have hold_none : old.term.mechanism.joinIndex = none := hjoin.symm.trans hnone
    have hold_ready : HOld.Ready
        (((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test old.member).path) z.re := by
      change HOld.Ready (T.test old.member).path z.re
      rw [hmem]
      exact readyOld src.member z.re hH_ready
    have hcost_nonneg : 0 ≤ src.term.cost z :=
      le_of_lt (src.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2)
    have hcost_z : old.term.cost z = src.term.cost z := congrFun hcost.symm z
    have hall_cut : ∀ e : Fin u,
        LossFactorsAt (B.bounds e) eta c src.member src.sign src.band z (src.term.cost z) := by
      intro e
      have he := (hpair_at_c e e' old).1 hold_none z hold_active hold_ready
      change LossFactorsAt (B.bounds e) eta c old.member old.sign old.band z (old.term.cost z) at he
      rwa [hcost_z, hmem, hsign, hband] at he
    have htr : NumericalLossFactorsAt target.bounds.toUniformPacketBounds
        target.bounds.fixedSourceLossData (kappa * eta) (kappa * c + offset)
        src.member src.sign src.band z (src.term.cost z) :=
      hcut_tr eta c heta hc src.member src.sign src.band z
        (src.term.cost z) hcost_nonneg
        ((T.test src.member).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hRO)
          (PacketSourceIndex.mem_room_of_mem_active hz)) hall_cut
    exact htr
  · intro j hsome z hz hH_ready
    have hP_ready : P.threshold.Ready (T.test src.member).path z.re :=
      readyP src.member z.re hH_ready
    have hold_active : z ∈ old.active := hact z hz hP_ready
    have hold_some : old.term.mechanism.joinIndex = some j := hjoin.symm.trans hsome
    have hold_ready : HOld.Ready
        (((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test old.member).path) z.re := by
      change HOld.Ready (T.test old.member).path z.re
      rw [hmem]
      exact readyOld src.member z.re hH_ready
    have hall_join : ∀ e : Fin u,
        JoinLossFactorsAt (B.bounds e) eta c P.w src.member src.sign j z := by
      intro e
      have he := (hpair_at_c e e' old).2 j hold_some z hold_active hold_ready
      change JoinLossFactorsAt (B.bounds e) eta c (B.crossJoinWeight e e') old.member old.sign j z at he
      rw [hmem, hsign] at he
      exact numericalJoinLossFactorsAt_mono_weight
        (B.bounds e).toUniformPacketBounds (B.bounds e).fixedSourceLossData eta c
        (P.weight_dominates e e') src.member src.sign j z he
    have htr : NumericalJoinLossFactorsAt target.bounds.toUniformPacketBounds
        target.bounds.fixedSourceLossData (kappa * eta) (kappa * c + offset) P.w
        src.member src.sign j z :=
      hjoin_tr eta c heta hc P.w src.member src.sign j z hall_join
    exact htr

/- Choose the target member's affine pair first. At epsilon use eta=epsilon/kappa
and combine every ordered original-pair event at eta on the SAME family.
Include P.threshold and every original bounds baseline with their actual provenance.
Fix one nonnegative inner constant above all input floors; later outer K only enlarges it.
Map every source through source_origin, retain its cost and join band, and enlarge only
its current join coefficient to P.w before applying target factor_transport. -/
/-- Every ordered pair of these fixed members has the numerical cross event
at the same payable join weight. Source: 03-separation.tex:174–204; 04-calculus.tex:407–429. -/
theorem frameJointNumericalMember_crossEvent (P : Prep) {y y' : FrameAtom C}
    (target : Member P y) (source : Member P y') :
    FixedCrossLossEvent target.bounds.toUniformPacketBounds target.bounds.fixedSourceLossData
      source.bounds.toUniformPacketBounds P.w := by
  obtain ⟨kappa, offset, hkappa_pos, hoffset, transport⟩ :=
    frameJointNumericalMember_crossLossAt A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P target source
  intro epsilon heps
  let eta : ℝ := epsilon / kappa
  have heta_pos : 0 < eta := div_pos heps hkappa_pos
  have heta_nonneg : 0 ≤ eta := le_of_lt heta_pos
  have hkappa_eta : kappa * eta = epsilon := mul_div_cancel₀ epsilon (ne_of_gt hkappa_pos)
  obtain ⟨K_in, H_in, hH_in_expr, h_in_tail⟩ :=
    frameEventuallyInFamilyThreshold_finite (A := OutTests) (σ := Fin u × Fin u)
      (fun q : Fin u × Fin u => fun K' H =>
        0 ≤ K' ∧
        ((∀ cmp ∈ (B.bounds q.1).threshold.comparisons, cmp ∈ H.comparisons) →
          (∀ cmp ∈ (B.bounds q.2).threshold.comparisons, cmp ∈ H.comparisons) →
          ∀ old : PacketSourceIndex (B.bounds q.2).toUniformPacketBounds,
            NumericalCrossLossAt (B.bounds q.1).toUniformPacketBounds
              (B.bounds q.1).fixedSourceLossData old H eta K' (B.crossJoinWeight q.1 q.2)))
      (fun q => eventuallyInFamilyThreshold_of_same_threshold rfl (B.cross_loss q.1 q.2 eta heta_pos))
  obtain ⟨K_orig, H_orig, hH_orig_expr, h_orig_tail⟩ :=
    frameEventuallyInFamilyThreshold_finite (A := OutTests) (σ := Fin u)
      (fun (e : Fin u) (_ : ℝ) (H : RateThreshold m) =>
        ∀ cmp ∈ (B.bounds e).threshold.comparisons, cmp ∈ H.comparisons)
      (fun e => ⟨0, (B.bounds e).threshold, (B.bounds e).threshold_expressions,
        fun _ _ _ hsub => hsub⟩)
  let c : ℝ := max 0 K_in
  have hc_nonneg : 0 ≤ c := le_max_left 0 K_in
  have hKin_le_c : K_in ≤ c := le_max_right 0 K_in
  let K₀ : ℝ := kappa * c + offset
  have hK₀_nonneg : 0 ≤ K₀ :=
    add_nonneg (mul_nonneg hkappa_pos.le hc_nonneg) hoffset
  let H₀ : RateThreshold m :=
    ⟨(H_in.comparisons ++ H_orig.comparisons) ++ P.threshold.comparisons⟩
  refine ⟨K₀, H₀, ?_, ?_⟩
  · intro cmp hcmp
    rcases List.mem_append.mp hcmp with hcmp₁ | hcmpP
    · rcases List.mem_append.mp hcmp₁ with hcmp_in | hcmp_orig
      · exact hH_in_expr cmp hcmp_in
      · exact hH_orig_expr cmp hcmp_orig
    · exact P.threshold_expressions cmp hcmpP
  · intro K H hK hH_sub
    have hK_nonneg : 0 ≤ K := hK₀_nonneg.trans hK
    have hH_in : ∀ cmp ∈ H_in.comparisons, cmp ∈ H.comparisons := fun cmp hcmp =>
      hH_sub cmp (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hcmp))))
    have hH_orig : ∀ cmp ∈ H_orig.comparisons, cmp ∈ H.comparisons := fun cmp hcmp =>
      hH_sub cmp (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hcmp))))
    have hH_P : ∀ cmp ∈ P.threshold.comparisons, cmp ∈ H.comparisons := fun cmp hcmp =>
      hH_sub cmp (List.mem_append.mpr (Or.inr hcmp))
    have hB_sub : ∀ e : Fin u, ∀ cmp ∈ (B.bounds e).threshold.comparisons, cmp ∈ H.comparisons :=
      h_orig_tail K_orig H le_rfl hH_orig
    have hpair_at_c : ∀ e e' : Fin u,
        ∀ old : PacketSourceIndex (B.bounds e').toUniformPacketBounds,
          NumericalCrossLossAt (B.bounds e).toUniformPacketBounds
            (B.bounds e).fixedSourceLossData old H eta c (B.crossJoinWeight e e') :=
      fun e e' old => (h_in_tail c H hKin_le_c hH_in (e, e')).2 (hB_sub e) (hB_sub e') old
    refine ⟨hK_nonneg, ?_⟩
    intro _ _ src
    have transported := transport eta c heta_nonneg hc_nonneg H H
      (fun i z hr cmp hcmp => hr cmp (hH_P cmp hcmp)) (fun _ _ h => h) hpair_at_c src
    rw [hkappa_eta] at transported
    refine ⟨?_, ?_⟩
    · intro hnone z hz hready
      exact numericalLossFactorsAt_mono_const target.bounds.toUniformPacketBounds
        target.bounds.fixedSourceLossData hK src.member src.sign src.band z (src.term.cost z)
        (transported.1 hnone z hz hready)
    · intro j hsome z hz hready
      exact numericalJoinLossFactorsAt_mono_const target.bounds.toUniformPacketBounds
        target.bounds.fixedSourceLossData hK src.member src.sign j z (transported.2 j hsome z hz hready)

#print axioms frameJointNumericalMember_crossLossAt
#print axioms frameJointNumericalMember_crossEvent

end Hilbert16.FramePolynomial
