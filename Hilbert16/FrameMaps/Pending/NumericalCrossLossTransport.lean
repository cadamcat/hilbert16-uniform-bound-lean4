import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Numerical cross losses along fixed source maps

Source: 03-separation.tex:174–204; 04-calculus.tex:305–310,407–429.
-/

noncomputable section

namespace Hilbert16.FrameMaps

open Hilbert16.Blueprint

/-- A larger loss level and additive constant keep cutoff factor bounds when the
cost is nonnegative. -/
private theorem numericalLossFactorsAt_mono
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {U : UniformPacketBounds A E} {D : FixedSourceLossData A E U}
    {epsilon epsilon' c c' cost : ℝ}
    (hε : epsilon ≤ epsilon') (hc : c ≤ c') (hcost : 0 ≤ cost)
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (h : NumericalLossFactorsAt U D epsilon c i sign j z cost) :
    NumericalLossFactorsAt U D epsilon' c' i sign j z cost := by
  have hbudget : epsilon * cost + c ≤ epsilon' * cost + c' :=
    add_le_add (mul_le_mul_of_nonneg_right hε hcost) hc
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun sign' α hα word hw hdom => (h1 sign' α hα word hw hdom).trans hbudget,
    fun sign' j' α l hl word hw hdem hdom => (h2 sign' j' α l hl word hw hdem hdom).trans hbudget,
    fun l word hw => (h3 l word hw).trans hbudget,
    fun r hr hb word hw => (h4 r hr hb word hw).trans hbudget⟩

/-- A larger loss level and additive constant keep join factor bounds when the
join cost is nonnegative. The join weight is unchanged. -/
private theorem numericalJoinLossFactorsAt_mono
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {U : UniformPacketBounds A E} {D : FixedSourceLossData A E U}
    {epsilon epsilon' c c' w : ℝ}
    (hε : epsilon ≤ epsilon') (hc : c ≤ c')
    {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (hjoin : 0 ≤ (A.test i).path.joinCost j z.re)
    (h : NumericalJoinLossFactorsAt U D epsilon c w i sign j z) :
    NumericalJoinLossFactorsAt U D epsilon' c' w i sign j z := by
  have hbudget : epsilon * (A.test i).path.joinCost j z.re + c ≤
      epsilon' * (A.test i).path.joinCost j z.re + c' :=
    add_le_add (mul_le_mul_of_nonneg_right hε hjoin) hc
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun r hr hb word hw hcol => by
      linarith [h1 r hr hb word hw hcol, hbudget],
    fun r hr hj word hw hdom => (h2 r hr hj word hw hdom).trans hbudget,
    JoinFactorsBoundedAt.mono h3 hbudget⟩

/-- On a room, every band's join cost is nonnegative: the rooms share a start,
and past that start every rate is positive. -/
private theorem path_joinCost_nonneg
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (sign : Bool) (band j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign band).domain) :
    0 ≤ T.path.joinCost j z.re := by
  have hstartBand : (T.geometry.room sign band).start < z.re := hz.1
  have hstart : (T.geometry.room sign j).start < z.re := by
    rw [T.geometry.common_start sign j]
    rw [← T.geometry.common_start sign band]
    exact hstartBand
  have hrate : 0 < T.path.rate j z.re := T.geometry.rates_positive sign j z.re hstart
  exact div_nonneg (Real.exp_pos _).le hrate.le

/-- Fixed factor transport and fixed source maps transport a numerical cross-loss event.
The same input and output bounds, source data and current join weight precede every
positive loss level. Source: 03-separation.tex:174–204; 04-calculus.tex:305–310,407–429.

Unpack the fixed coefficient pair kappa,c0. For epsilon>0 use
eta=epsilon/(2*max 1 kappa) in the input cross event and source event.
Keep their two constants fixed; combine their tail thresholds with both input
baselines, transferring comparison expressions by hfamily. The output tail starts
at max 0 (kappa*(cCross+cSource)+c0). At a cutoff use hcut, the source scale bound
and the factor transport; its source cost is positive on the active set. At a join
use hjoin and the join transport with the SAME w; joinCost is nonnegative on an
active room by common_start and rates_positive. Transfer readiness and joinCost
using hpaths. The two output baseline guards remain in the conclusion. -/
theorem numericalCrossLossEvent_transport
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {Cf Cs Cf' Cs' : PacketCore Tag F n b} {R R' : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {A' : ControlledPacketTests F b R' ι}
    {Ef : ∀ i, PacketEvaluation Cf (A.test i)}
    {Es : ∀ i, PacketEvaluation Cs (A.test i)}
    {Ef' : ∀ i, PacketEvaluation Cf' (A'.test i)}
    {Es' : ∀ i, PacketEvaluation Cs' (A'.test i)}
    (Uf : UniformPacketBounds A Ef) (Df : FixedSourceLossData A Ef Uf)
    (Us : UniformPacketBounds A Es) (Ds : FixedSourceLossData A Es Us)
    (Uf' : UniformPacketBounds A' Ef') (Df' : FixedSourceLossData A' Ef' Uf')
    (Us' : UniformPacketBounds A' Es') (w : ℝ)
    (hpaths : ∀ i, (A'.test i).path = (A.test i).path)
    (hfamily : ∀ e ∈ A.threshold.comparisons,
      ∃ t ∈ A'.threshold.comparisons, e.1 = t.1)
    (hcut : ∀ (src : PacketSourceIndex Us'), src.term.mechanism.joinIndex = none →
      ∃ s : PacketSourceIndex Us, s.term.mechanism.joinIndex = none ∧
        s.member = src.member ∧ s.sign = src.sign ∧ s.band = src.band ∧
        src.active ⊆ s.active ∧ ∀ z ∈ src.active, src.term.cost z = s.term.cost z)
    (hjoin : ∀ (src : PacketSourceIndex Us') (j : Fin m),
      src.term.mechanism.joinIndex = some j →
      ∃ s : PacketSourceIndex Us, s.term.mechanism.joinIndex = some j ∧
        s.member = src.member ∧ s.sign = src.sign ∧ s.band = src.band ∧
        src.active ⊆ s.active)
    (hfactor : NumericalCrossFactorTransport Uf Df Uf' Df')
    (hsource : FixedSourceLossEvent A Es Us Ds)
    (hcross : FixedCrossLossEvent Uf Df Us w) :
    FixedCrossLossEvent Uf' Df' Us' w := by
  intro epsilon hε
  obtain ⟨kappa, c0, hkappa, hc0, hcutT, hjoinT⟩ := hfactor
  set M : ℝ := max (1 : ℝ) kappa with hM
  have hM_pos : 0 < M := by
    rw [hM]
    exact lt_of_lt_of_le one_pos (le_max_left _ _)
  have hkappa_le_M : kappa ≤ M := by
    rw [hM]
    exact le_max_right _ _
  set eta : ℝ := epsilon / (2 * M) with heta_def
  have heta : 0 < eta := by
    rw [heta_def]
    exact div_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hM_pos)
  have heta_nn : 0 ≤ eta := heta.le
  have hsum : kappa * (eta + eta) ≤ epsilon := by
    have h2 : eta + eta = epsilon / M := by
      rw [heta_def]
      field_simp [hM_pos.ne']
      ring
    rw [h2]
    have hrew : kappa * (epsilon / M) = epsilon * (kappa / M) := by ring
    rw [hrew]
    have hdiv : kappa / M ≤ 1 := (div_le_one hM_pos).mpr hkappa_le_M
    calc
      epsilon * (kappa / M) ≤ epsilon * 1 := mul_le_mul_of_nonneg_left hdiv hε.le
      _ = epsilon := mul_one _
  have hhalf : kappa * eta ≤ epsilon :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right heta_nn) hkappa).trans hsum
  obtain ⟨Kc0, Hc, hfamC, htailC⟩ := hcross eta heta
  obtain ⟨Ks0, Hs, hfamS, htailS⟩ := hsource eta heta
  set cCross : ℝ := max Kc0 0
  set cSource : ℝ := max Ks0 0
  have hcCross_ge : Kc0 ≤ cCross := le_max_left _ _
  have hcCross_nn : 0 ≤ cCross := le_max_right _ _
  have hcSource_ge : Ks0 ≤ cSource := le_max_left _ _
  have hcSource_nn : 0 ≤ cSource := le_max_right _ _
  set Kout : ℝ := max 0 (kappa * (cCross + cSource) + c0)
  let H0 : RateThreshold m :=
    ⟨((Hc.comparisons ++ Hs.comparisons) ++ Uf.threshold.comparisons) ++
        Us.threshold.comparisons⟩
  refine ⟨Kout, H0, ?_, ?_⟩
  · intro e he
    have hexpr : ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · exact hfamC e he
          · exact hfamS e he
        · exact Uf.threshold_expressions e he
      · exact Us.threshold_expressions e he
    obtain ⟨t, ht, heq⟩ := hexpr
    obtain ⟨t', ht', heq'⟩ := hfamily t ht
    exact ⟨t', ht', heq.trans heq'⟩
  · intro K H hK hH
    have hconst_le : kappa * (cCross + cSource) + c0 ≤ K :=
      (le_max_right (0 : ℝ) _).trans hK
    have hjoinAdd : kappa * cCross + c0 ≤ K := by
      have h0 : 0 ≤ kappa * cSource := mul_nonneg hkappa hcSource_nn
      have hstep : kappa * cCross + c0 ≤ kappa * (cCross + cSource) + c0 := by
        rw [mul_add]
        linarith
      exact hstep.trans hconst_le
    have hHc : ∀ e ∈ Hc.comparisons, e ∈ H.comparisons :=
      fun e he => hH e (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ he)))
    have hHs : ∀ e ∈ Hs.comparisons, e ∈ H.comparisons :=
      fun e he => hH e (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ he)))
    have hUfH : ∀ e ∈ Uf.threshold.comparisons, e ∈ H.comparisons :=
      fun e he => hH e (List.mem_append_left _ (List.mem_append_right _ he))
    have hUsH : ∀ e ∈ Us.threshold.comparisons, e ∈ H.comparisons :=
      fun e he => hH e (List.mem_append_right _ he)
    have hcrossK := htailC cCross H hcCross_ge hHc
    have hsourceK := htailS cSource H hcSource_ge hHs
    obtain ⟨_, hcrossImp⟩ := hcrossK
    obtain ⟨_, hsourceImp⟩ := hsourceK
    have hAtAll := hcrossImp hUfH hUsH
    have hSrcBounds := hsourceImp hUsH
    refine ⟨(le_max_left (0 : ℝ) (kappa * (cCross + cSource) + c0)).trans hK, ?_⟩
    intro _hOutF _hOutS src
    refine ⟨?_, ?_⟩
    · intro hnone z hz hReady'
      obtain ⟨s, hs, hm, hsign, hband, hsub, hcost⟩ := hcut src hnone
      have hz_s : z ∈ s.active := hsub hz
      have hReady : H.Ready (A.test s.member).path z.re := by
        rw [hm]
        rw [← hpaths src.member]
        exact hReady'
      obtain ⟨hcutB, _⟩ := hAtAll s
      have hIn := hcutB hs z hz_s hReady
      have hcost_eq : src.term.cost z = s.term.cost z := hcost z hz
      have hIn' : NumericalLossFactorsAt Uf Df eta cCross src.member src.sign src.band z
          (src.term.cost z) := by
        rw [← hcost_eq] at hIn
        rw [hm, hsign, hband] at hIn
        exact hIn
      have hroom : z ∈ ((A.test src.member).geometry.room src.sign src.band).domain := by
        have hroom_s : z ∈ ((A.test s.member).geometry.room s.sign s.band).domain :=
          Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz_s
        rw [hm, hsign, hband] at hroom_s
        exact hroom_s
      have hscale : ∀ sign' (j' l : Fin m), j' ≤ l →
          z ∈ ((A.test src.member).geometry.room sign' j').domain →
          |(((A.test src.member).geometry.determination sign' j').scale l z).re| +
            logPlusNorm (((A.test src.member).geometry.determination sign' j').scale l z) ≤
            eta * src.term.cost z + cSource := by
        intro sign' j' l hjl hroom'
        have hroom_s : z ∈ ((A.test s.member).geometry.room sign' j').domain := by
          rw [hm]
          exact hroom'
        have hsc := hSrcBounds.cutoff_scale_loss s hs sign' j' l hjl z hz_s hReady hroom_s
        rw [← hcost_eq] at hsc
        rw [hm] at hsc
        exact hsc
      have hOut := hcutT eta cCross eta cSource heta_nn hcCross_nn heta_nn hcSource_nn
        src.member src.sign src.band z (src.term.cost z) hroom hscale hIn'
      have hcost_nn : 0 ≤ src.term.cost z :=
        (src.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le
      exact numericalLossFactorsAt_mono hsum hconst_le hcost_nn hOut
    · intro j hj z hz hReady'
      obtain ⟨s, hsj, hm, hsign, _, hsub⟩ := hjoin src j hj
      have hz_s : z ∈ s.active := hsub hz
      have hReady : H.Ready (A.test s.member).path z.re := by
        rw [hm]
        rw [← hpaths src.member]
        exact hReady'
      obtain ⟨_, hjoinB⟩ := hAtAll s
      have hIn := hjoinB j hsj z hz_s hReady
      have hIn' : NumericalJoinLossFactorsAt Uf Df eta cCross w src.member src.sign j z := by
        rw [hm, hsign] at hIn
        exact hIn
      have hOut := hjoinT eta cCross heta_nn hcCross_nn w src.member src.sign j z hIn'
      have hjoin_nn : 0 ≤ (A'.test src.member).path.joinCost j z.re :=
        path_joinCost_nonneg (A'.test src.member) src.sign src.band j
          (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz)
      exact numericalJoinLossFactorsAt_mono hhalf hjoinAdd hjoin_nn hOut

end Hilbert16.FrameMaps
