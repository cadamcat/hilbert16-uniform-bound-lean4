import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.UniformNextRealLe
import Hilbert16.Separation.UniformFamilies
/-!
# Requested later children are suppressed on the collars of a family, uniformly

On the band-`p` collars of every member, every requested later child `b' > a`, weighted by
`exp ((a − b') Z_p)`, is `O(exp (−c V_p))` with one constant and one precision, at every point ready
for one gated threshold.
Source: 03-separation.tex:1065–1102.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem child_label_eq_castSucc {p : Fin m} {ell : Space m}
    (hp : p.val + 1 < m) (t : ℝ) :
    PacketLabel.child p (prefixCoefficients ell p) t =
      ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, Fin.snoc (prefixCoefficients ell p) t⟩ :=
  rfl

private theorem child_exponent_injective {j : Fin m} (α : Space j.val) {t1 t2 : ℝ}
    (h : PacketLabel.child j α t1 = PacketLabel.child j α t2) : t1 = t2 := by
  simp only [PacketLabel.child] at h
  injection h with _ hsnoc
  have := congrFun hsnoc (Fin.last j.val)
  simpa [Fin.snoc_last] using this

private theorem local_collar_subset_fringe {sign : Bool} (B : BandRoom sign) :
    B.collar ⊆ B.fringe := by
  intro z hz
  refine ⟨hz.1, ?_, ?_⟩
  · have hleft : -(B.collarWidth z.re) < signedHeight sign z - B.good z.re :=
      (abs_lt.mp hz.2).1
    linarith
  · have hstart : B.start < z.re := hz.1.1
    have hright : signedHeight sign z - B.good z.re < B.collarWidth z.re :=
      (abs_lt.mp hz.2).2
    have hside : B.good z.re + B.collarWidth z.re < B.side z.re := by
      have hord := B.ordered z.re hstart
      have hwidth : 0 < B.sideWidth z.re := B.side_positive z.re hstart
      linarith
    linarith

private theorem uniform_scale_re_le_ordered_next {m k : ℕ} (F : FlagSignature m k) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : FreePath F) (G : AngularGeometry P) (sign : Bool)
      (j : Fin m) (h : j.val + 1 < m) (z : ℂ) (B : ℝ),
      z ∈ (G.room sign j).collar →
      Antitone (fun t => P.referenceLog t z.re) →
      G.error.value z.re ≤ 1 →
      0 ≤ B →
      (∀ l : Fin m, ⟨j.val + 1, h⟩ ≤ l →
        ‖(G.determination sign j).background z l -
          (G.determination sign ⟨j.val + 1, h⟩).background z l‖ ≤ B) →
      ((G.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z).re ≤
        G.error.value z.re * P.joinCost j z.re +
          Real.exp (D * P.referenceLog ⟨j.val + 1, h⟩ z.re) * B := by
  obtain ⟨D, hD, hmul⟩ := exists_band_difference_multiplier F
  refine ⟨D, hD, ?_⟩
  intro P G sign j h z B hz horder herr hB hback
  let i : Fin m := ⟨j.val + 1, h⟩
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hnext : z ∈ (G.room sign i).domain :=
    G.fringe_overlap sign j h (local_collar_subset_fringe _ hz)
  have hji : j < i := by
    rw [Fin.lt_def]
    exact Nat.lt_succ_self j.val
  have hspan : i.val ≤ i.val + 1 := Nat.le_succ _
  obtain ⟨_, hscale⟩ := hmul P G sign sign j i i i i z B
    hdom hnext hji.le le_rfl hspan le_rfl horder herr hB hback
  have hdiff : ‖(G.determination sign i).scale i z -
      (G.determination sign j).scale i z‖ ≤
      Real.exp (D * P.referenceLog i z.re) * B := by
    simpa [norm_sub_rev] using hscale le_rfl
  have hparent := G.later_join_cost sign j i z hji hz
  have hsplit : ((G.determination sign i).scale i z).re ≤
      |((G.determination sign j).scale i z).re| +
        ‖(G.determination sign i).scale i z -
          (G.determination sign j).scale i z‖ := by
    calc
      ((G.determination sign i).scale i z).re =
          (((G.determination sign j).scale i z) +
            ((G.determination sign i).scale i z -
              (G.determination sign j).scale i z)).re := by
            congr 1
            exact (add_sub_cancel _ _).symm
      _ = ((G.determination sign j).scale i z).re +
          ((G.determination sign i).scale i z -
            (G.determination sign j).scale i z).re := by rw [Complex.add_re]
      _ ≤ |((G.determination sign j).scale i z).re| +
          |((G.determination sign i).scale i z -
            (G.determination sign j).scale i z).re| :=
          add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ |((G.determination sign j).scale i z).re| +
          ‖(G.determination sign i).scale i z -
            (G.determination sign j).scale i z‖ :=
          add_le_add le_rfl (Complex.abs_re_le_norm _)
  calc ((G.determination sign i).scale i z).re
      ≤ |((G.determination sign j).scale i z).re| +
          ‖(G.determination sign i).scale i z -
            (G.determination sign j).scale i z‖ := hsplit
    _ ≤ G.error.value z.re * P.joinCost j z.re +
          ‖(G.determination sign i).scale i z -
            (G.determination sign j).scale i z‖ := add_le_add hparent le_rfl
    _ ≤ G.error.value z.re * P.joinCost j z.re +
          Real.exp (D * P.referenceLog i z.re) * B := add_le_add le_rfl hdiff

private theorem eventually_readyFilter_of_gated {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : RateThreshold m)
    (hgate : familyGate A H) (hwithin : ClockWithin A H) {Q : ι → ℝ → Prop}
    (hQ : ∀ i u, H.Ready (A.test i).path u → Q i u) :
    ∀ᶠ x in readyFilter A, Q x.1 x.2 := by
  filter_upwards [readyFilter_ready A H hgate hwithin] with x hx
  exact hQ x.1 x.2 hx

private theorem eventually_of_ready {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {lf : Filter (ι × ℝ)} {H : RateThreshold m}
    (hH : ∀ᶠ x in lf, H.Ready (A.test x.1).path x.2) {Q : ι → ℝ → Prop}
    (hQ : ∀ i u, H.Ready (A.test i).path u → Q i u) :
    ∀ᶠ x in lf, Q x.1 x.2 :=
  hH.mono fun x hx => hQ x.1 x.2 hx

private theorem uniformReady_atTop {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {Q : ℝ → Prop}
    (hQ : ∀ᶠ u in atTop, Q u) :
    ∀ᶠ x in readyFilter A, (A.test x.1).path.start < x.2 → Q x.2 := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hm : 0 < m := by
      have h := (A.test i₀).path.smallest_last
      omega
    let last : Fin m := ⟨m - 1, by omega⟩
    have hlast : ∀ P : FreePath F, P.smallestNode = last := by
      intro P
      apply Fin.ext
      show P.smallestNode.val = m - 1
      have h := P.smallest_last
      omega
    obtain ⟨e, he_mem, he_eq⟩ := A.logarithm_comparisons last
    obtain ⟨T, hT⟩ := eventually_atTop.1 hQ
    let H : RateThreshold m := ⟨[(.logarithm last, Real.exp T)]⟩
    have hgate : familyGate A H := by
      intro e' he'
      change e' ∈ [(.logarithm last, Real.exp T)] at he'
      have heq : e' = (.logarithm last, Real.exp T) := List.mem_singleton.mp he'
      subst e'
      exact ⟨e, he_mem, he_eq.symm⟩
    refine eventually_readyFilter_of_gated A H hgate (ClockWithin.singleton trivial)
      (Q := fun i u => (A.test i).path.start < u → Q u) ?_
    intro i u hready hstart
    have hc : Real.exp T ≤ (A.test i).path.referenceLog last u := by
      have h := hready (.logarithm last, Real.exp T) (by simp [H])
      simpa [H, RateExpression.eval] using h
    have hlog : (A.test i).path.referenceLog last u = Real.exp u := by
      rw [← hlast (A.test i).path]
      exact (A.test i).path.smallest_log u hstart
    rw [hlog] at hc
    exact hT u (Real.exp_le_exp.mp hc)
  · exact Eventually.of_forall fun x => by
      exact absurd ⟨x.1⟩ hι

private theorem uniform_next_real_le_local {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {lf : Filter (ι × ℝ)} (hl : lf ≤ readyFilter A)
    (hB : ∀ᶠ x in lf, B.threshold.Ready (A.test x.1).path x.2) {p : Fin m}
    (hp : p.val + 1 < m) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in lf, ∀ sign (z : ℂ),
      z ∈ ((A.test x.1).geometry.room sign p).collar → z.re = x.2 →
      (((A.test x.1).geometry.determination sign ⟨p.val + 1, hp⟩).scale ⟨p.val + 1, hp⟩ z).re ≤
        η * (A.test x.1).path.joinCost p x.2 := by
  let next : Fin m := ⟨p.val + 1, hp⟩
  let gapPairs : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun pair => pair.1 < pair.2
  let gapComparisons : List (RateExpression m × ℝ) := gapPairs.toList.map fun pair =>
    ((.add (.logarithm pair.1) (.mul (.constant (-1)) (.logarithm pair.2))), 0)
  obtain ⟨gapMul, hgapMul, hordered⟩ := uniform_scale_re_le_ordered_next F
  obtain ⟨Tlin, hTlin⟩ := eventually_atTop.mp
    ((isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (div_pos B.joinPrecision_positive (mul_pos two_pos hgapMul)))
  obtain ⟨J0, hJ0⟩ := eventually_atTop.mp
    ((isLittleO_exp_neg_mul_rpow_atTop
      (div_pos B.joinPrecision_positive two_pos) (1 : ℝ)).bound
      (div_pos (half_pos hη) B.constant_positive))
  obtain ⟨T_half, hT_half_ge, hExpHalf⟩ :=
    exists_exp_half_le_scaled_exp_div_of_polylog A.commonBound (1 : ℝ)
      A.polylogBound A.commonBound_positive one_pos
  let Jneed : ℝ := max J0 1
  let Tlin0 : ℝ := max Tlin 0
  let Tbase : ℝ := max T_half Tlin0
  let T0 : ℝ := max Tbase (2 * Real.log Jneed)
  let H : RateThreshold m := ⟨B.threshold.comparisons ++
    ((.logarithm p, T0) :: gapComparisons)⟩
  have hgate : familyGate A H := by
    intro e he
    change e ∈ B.threshold.comparisons ++ ((.logarithm p, T0) :: gapComparisons) at he
    rcases List.mem_append.mp he with heB | heTail
    · exact B.threshold_expressions e heB
    · rcases List.mem_cons.mp heTail with heLog | heGap
      · subst e
        obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons p
        exact ⟨t, ht, hte.symm⟩
      · obtain ⟨pair, hpair, heq⟩ := List.mem_map.mp heGap
        have hpair' : pair ∈ gapPairs := Finset.mem_toList.mp hpair
        have hlt : pair.1 < pair.2 := (Finset.mem_filter.mp hpair').2
        obtain ⟨t, ht, hte⟩ := A.gap_comparisons pair.1 pair.2 hlt
        refine ⟨t, ht, ?_⟩
        rw [← heq]
        exact hte.symm
  have hGeoAtTop : ∀ᶠ u in atTop, A.geometry_error.value u ≤ min (η / 2) 1 := by
    have hlt : ∀ᶠ u in atTop, A.geometry_error.value u < min (η / 2) 1 :=
      (tendsto_order.mp A.geometry_error.tends_zero).2 _ (lt_min (half_pos hη) one_pos)
    exact hlt.mono fun _ hu => hu.le
  have hGeoReady := (uniformReady_atTop A hGeoAtTop).filter_mono hl
  have hcore : ∀ᶠ x in lf, ∀ sign (z : ℂ),
      z ∈ ((A.test x.1).geometry.room sign p).collar → z.re = x.2 →
      A.geometry_error.value x.2 ≤ min (η / 2) 1 →
        (((A.test x.1).geometry.determination sign next).scale next z).re ≤
          η * (A.test x.1).path.joinCost p x.2 := by
    -- the bounds are ready along the finer filter, the clock-free tail along the ready filter
    have hHready : ∀ᶠ x in lf, H.Ready (A.test x.1).path x.2 := by
      let Ht : RateThreshold m := ⟨(.logarithm p, T0) :: gapComparisons⟩
      have hgateT : familyGate A Ht := fun e he => hgate e (List.mem_append_right _ he)
      have hfreeT : Ht.ClockFree := by
        intro e he
        rcases List.mem_cons.mp he with heLog | heGap
        · subst e
          exact trivial
        · obtain ⟨pair, -, heq⟩ := List.mem_map.mp heGap
          rw [← heq]
          simp [RateExpression.ClockFree]
      filter_upwards [hB, (readyFilter_ready_of_clockFree A Ht hgateT hfreeT).filter_mono hl] with
        x h₁ h₂ e he
      change e ∈ B.threshold.comparisons ++ ((.logarithm p, T0) :: gapComparisons) at he
      rcases List.mem_append.mp he with heB | heT
      · exact h₁ e heB
      · exact h₂ e heT
    refine eventually_of_ready hHready
      (Q := fun i u => ∀ sign (z : ℂ),
        z ∈ ((A.test i).geometry.room sign p).collar → z.re = u →
          A.geometry_error.value u ≤ min (η / 2) 1 →
            (((A.test i).geometry.determination sign next).scale next z).re ≤
              η * (A.test i).path.joinCost p u) ?_
    intro i u hH sign z hz hre hcommonErr
    let T := A.test i
    let G := T.geometry
    let P := T.path
    let Ev := E i
    have hstart : (G.room sign p).start < u := by
      rw [← hre]
      exact hz.1.1
    let f : ℝ := P.referenceLog p u
    let J : ℝ := P.joinCost p u
    have hlogThreshold : T0 ≤ f := by
      have hmem : (.logarithm p, T0) ∈ H.comparisons := by
        change (.logarithm p, T0) ∈ B.threshold.comparisons ++
          ((.logarithm p, T0) :: gapComparisons)
        exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl rfl))
      have h := hH (.logarithm p, T0) hmem
      simpa [RateExpression.eval, f] using h
    have hreadyB : B.threshold.Ready P u := by
      intro e he
      exact hH e (List.mem_append_left _ he)
    have hanti : Antitone (fun t : Fin m => P.referenceLog t u) := by
      intro j1 j2 hj
      rcases lt_or_eq_of_le hj with hlt | heq
      · have hpair : (j1, j2) ∈ gapPairs := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hlt⟩
        have hmem : ((.add (.logarithm j1) (.mul (.constant (-1)) (.logarithm j2))), 0) ∈
            gapComparisons := by
          refine List.mem_map.mpr ⟨(j1, j2), Finset.mem_toList.mpr hpair, rfl⟩
        have hmemH : ((.add (.logarithm j1) (.mul (.constant (-1)) (.logarithm j2))), 0) ∈
            H.comparisons := by
          change ((.add (.logarithm j1) (.mul (.constant (-1)) (.logarithm j2))), 0) ∈
            B.threshold.comparisons ++ ((.logarithm p, T0) :: gapComparisons)
          refine List.mem_append_right _ (List.mem_cons.mpr (Or.inr hmem))
        have hdiff := hH _ hmemH
        dsimp [RateExpression.eval] at hdiff
        linarith
      · rw [heq]
    let Cb := B.constant
    let jp := B.joinPrecision
    have hC : 0 < Cb := B.constant_positive
    have hjp : 0 < jp := B.joinPrecision_positive
    have hf_half : T_half ≤ f :=
      (le_max_left T_half Tlin0).trans ((le_max_left Tbase _).trans hlogThreshold)
    have hf_lin : Tlin ≤ f :=
      (le_max_left Tlin 0).trans
        ((le_max_right T_half Tlin0).trans ((le_max_left Tbase _).trans hlogThreshold))
    have hf0 : 0 ≤ f :=
      (le_max_right Tlin 0).trans
        ((le_max_right T_half Tlin0).trans ((le_max_left Tbase _).trans hlogThreshold))
    have hf_log : 2 * Real.log Jneed ≤ f := (le_max_right Tbase _).trans hlogThreshold
    have hf1 : 1 ≤ f := hT_half_ge.trans hf_half
    have hrate_pos : 0 < P.rate p u := G.rates_positive sign p u hstart
    have hJpos : 0 < J := by
      simpa [J, FreePath.joinCost, FreePath.scale] using div_pos (Real.exp_pos _) hrate_pos
    have hconst : G.constant ≤ A.commonBound := A.geometry_bound i
    have hpoly : G.polylogPower ≤ A.polylogBound := A.polylog_bound i
    have hbase : 1 ≤ 1 + Real.log f := by linarith [Real.log_nonneg hf1]
    have hpow : (1 + Real.log f) ^ G.polylogPower ≤
        (1 + Real.log f) ^ A.polylogBound :=
      pow_le_pow_right₀ hbase hpoly
    have hrate_le : P.rate p u ≤
        A.commonBound * f * (1 + Real.log f) ^ A.polylogBound := by
      calc
        P.rate p u ≤ G.constant * f * (1 + Real.log f) ^ G.polylogPower :=
          (G.real_rate_bounds sign p p u hstart).2
        _ ≤ A.commonBound * f * (1 + Real.log f) ^ G.polylogPower := by
          have hcf : G.constant * f ≤ A.commonBound * f :=
            mul_le_mul_of_nonneg_right hconst (by linarith : 0 ≤ f)
          exact mul_le_mul_of_nonneg_right hcf (pow_nonneg (by linarith) _)
        _ ≤ A.commonBound * f * (1 + Real.log f) ^ A.polylogBound :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg A.commonBound_positive.le (by linarith : 0 ≤ f))
    have hExp : Real.exp (f / 2) ≤ J := by
      have hL := hExpHalf f (P.rate p u) hf_half hrate_pos hrate_le
      calc
        Real.exp (f / 2) ≤ 1 * (Real.exp f / P.rate p u) := hL
        _ = Real.exp f / P.rate p u := by rw [one_mul]
        _ = P.scale p u / P.rate p u := by simp [FreePath.scale, f]
        _ = J := by simp [J, FreePath.joinCost]
    have hJneed_pos : 0 < Jneed := lt_of_lt_of_le one_pos (le_max_right J0 1)
    have hJneed_le : Jneed ≤ Real.exp (f / 2) := by
      rw [← Real.exp_log hJneed_pos]
      exact Real.exp_le_exp.mpr (by linarith : Real.log Jneed ≤ f / 2)
    have hJ_big : Jneed ≤ J := hJneed_le.trans hExp
    have hJ0_le : J0 ≤ J := (le_max_left J0 1).trans hJ_big
    have hc_lin : 0 < jp / (2 * gapMul) := div_pos hjp (mul_pos two_pos hgapMul)
    have hlin_raw := hTlin f hf_lin
    have hlin_exp : f ≤ (jp / (2 * gapMul)) * Real.exp (f / 2) := by
      have hraw := hlin_raw
      rw [pow_one, Real.norm_eq_abs, abs_of_nonneg hf0] at hraw
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hraw
      refine le_trans hraw (mul_le_mul_of_nonneg_left ?_ hc_lin.le)
      exact Real.exp_le_exp.mpr (le_of_eq (by ring))
    have hgap_f : gapMul * f ≤ (jp / 2) * Real.exp (f / 2) := by
      have hdiv : (2 * gapMul / jp) * f ≤ Real.exp (f / 2) := by
        have hEq : (2 * gapMul / jp) * f = f / (jp / (2 * gapMul)) := by field_simp
        rw [hEq]
        exact (div_le_iff₀ hc_lin).mpr (by simpa [mul_comm] using hlin_exp)
      have hmul : gapMul * f = (jp / 2) * ((2 * gapMul / jp) * f) := by field_simp
      rw [hmul]
      exact mul_le_mul_of_nonneg_left hdiv (div_nonneg hjp.le (by norm_num))
    have hp_le : p ≤ next := by
      rw [Fin.le_iff_val_le_val]
      exact Nat.le_succ _
    have href_next : P.referenceLog next u ≤ f := by
      dsimp [f]
      exact hanti hp_le
    have hgap_next : gapMul * P.referenceLog next u ≤ (jp / 2) * J := by
      calc
        gapMul * P.referenceLog next u ≤ gapMul * f :=
          mul_le_mul_of_nonneg_left href_next hgapMul.le
        _ ≤ (jp / 2) * Real.exp (f / 2) := hgap_f
        _ ≤ (jp / 2) * J :=
          mul_le_mul_of_nonneg_left hExp (div_nonneg hjp.le (by norm_num))
    let Bgap : ℝ := Cb * Real.exp (-jp * J)
    have hB0 : 0 ≤ Bgap := mul_nonneg hC.le (Real.exp_pos _).le
    have herr_u : G.error.value u ≤ min (η / 2) 1 :=
      (A.geometry_error_bound i u ((A.test i).cut_lt_of_commonStart_lt
        (by rwa [G.common_start] at hstart)).le).trans hcommonErr
    have herr_z : G.error.value z.re ≤ 1 := by
      rw [hre]
      exact (le_min_iff.mp herr_u).2
    have herr_η : G.error.value u ≤ η / 2 := (le_min_iff.mp herr_u).1
    have hanti_z : Antitone (fun t : Fin m => P.referenceLog t z.re) := by
      intro i' j' hij
      rw [hre]
      exact hanti hij
    have hready_z : B.threshold.Ready P z.re := by
      rw [hre]
      exact hreadyB
    have hback : ∀ l : Fin m, next ≤ l →
        ‖(G.determination sign p).background z l -
          (G.determination sign next).background z l‖ ≤ Bgap := by
      intro l _
      have hjoin := B.background_join i sign p hp l z hz hready_z
      rw [Ev.background_identity sign p l z hz.1,
        Ev.background_identity sign next l z (collar_inward_next G hp hz).1] at hjoin
      simpa [Bgap, J, hre, FreePath.joinCost] using hjoin
    have hRe := hordered P G sign p hp z Bgap hz hanti_z herr_z hB0 hback
    have hdiff : gapMul * P.referenceLog next z.re - jp * J ≤ -(jp / 2) * J := by
      rw [hre]
      linarith
    have hextra : Real.exp (gapMul * P.referenceLog next z.re) * Bgap ≤
        (η / 2) * J := by
      have hdec := hJ0 J hJ0_le
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hdec
      rw [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hJpos.le] at hdec
      have hsmall : Real.exp (-(jp / 2) * J) ≤ ((η / 2) / Cb) * J := by
        simpa [show -(jp / 2) * J = -(jp / 2 * J) by ring] using hdec
      have hCexp : Cb * Real.exp (-(jp / 2) * J) ≤ (η / 2) * J := by
        calc
          Cb * Real.exp (-(jp / 2) * J) ≤ Cb * (((η / 2) / Cb) * J) :=
            mul_le_mul_of_nonneg_left hsmall hC.le
          _ = (η / 2) * J := by field_simp
      calc
        Real.exp (gapMul * P.referenceLog next z.re) * Bgap
            = Cb * Real.exp (gapMul * P.referenceLog next z.re - jp * J) := by
              simp only [Bgap]
              calc
                Real.exp (gapMul * P.referenceLog next z.re) *
                      (Cb * Real.exp (-jp * J))
                    = Cb * (Real.exp (gapMul * P.referenceLog next z.re) *
                        Real.exp (-jp * J)) := by ring
                _ = Cb * Real.exp (gapMul * P.referenceLog next z.re + (-jp * J)) := by
                      rw [← Real.exp_add]
                _ = Cb * Real.exp (gapMul * P.referenceLog next z.re - jp * J) := by
                      congr 1
                      ring_nf
        _ ≤ Cb * Real.exp (-(jp / 2) * J) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiff) hC.le
        _ ≤ (η / 2) * J := hCexp
    have herrJ : G.error.value z.re * J ≤ (η / 2) * J := by
      rw [hre]
      exact mul_le_mul_of_nonneg_right herr_η hJpos.le
    calc
      ((G.determination sign next).scale next z).re
          ≤ G.error.value z.re * P.joinCost p z.re +
              Real.exp (gapMul * P.referenceLog next z.re) * Bgap := hRe
      _ ≤ (η / 2) * J + (η / 2) * J := by
            simp only [hre, J] at herrJ hextra ⊢
            exact add_le_add herrJ hextra
      _ = η * J := by ring
  filter_upwards [hGeoReady, hcore] with x hGeo hbound
  intro sign z hz hre
  have hpathStart : (A.test x.1).path.start < x.2 := by
    calc
      (A.test x.1).path.start ≤ (A.test x.1).geometry.commonStart :=
        (A.test x.1).geometry.path_start
      _ = ((A.test x.1).geometry.room sign p).start :=
        ((A.test x.1).geometry.common_start sign p).symm
      _ < x.2 := by rw [← hre]; exact hz.1.1
  have hcommonErr := hGeo hpathStart
  exact hbound sign z hz hre hcommonErr

private theorem log_mul_pow_le {c f : ℝ} {N : ℕ} (hc : 0 < c) (hf : 1 ≤ f) :
    Real.log (c ^ 2 * f * (1 + Real.log f) ^ N) ≤
      2 * Real.log c + ((N : ℝ) + 1) * f := by
  have hf0 : 0 < f := lt_of_lt_of_le zero_lt_one hf
  have h1 : 0 < 1 + Real.log f := by linarith [Real.log_nonneg hf]
  have hlogf : Real.log f ≤ f := by
    have := Real.log_le_sub_one_of_pos hf0
    linarith
  have hlogle : Real.log (1 + Real.log f) ≤ f := by
    have := Real.log_le_sub_one_of_pos h1
    linarith
  rw [Real.log_mul (mul_ne_zero (pow_ne_zero 2 hc.ne') hf0.ne') (pow_ne_zero N h1.ne'),
    Real.log_mul (pow_ne_zero 2 hc.ne') hf0.ne', Real.log_pow, Real.log_pow]
  push_cast
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private theorem uniform_enteringExceptional_le {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {p : Fin m} (hp : p.val + 1 < m)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in readyFilter A, ∀ sign (z : ℂ),
      z ∈ ((A.test x.1).geometry.room sign p).collar → z.re = x.2 →
      (A.test x.1).path.enteringExceptional ⟨p.val + 1, hp⟩ ≤
        η * (A.test x.1).path.joinCost p x.2 := by
  let c : ℝ := max 1 A.commonBound
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  let N : ℕ := A.polylogBound
  let C0 : ℝ := 2 * Real.log c + |A.startFloor| + c
  have hC0_pos : 0 < C0 := by
    have hlog : 0 ≤ 2 * Real.log c := mul_nonneg (by norm_num) (Real.log_nonneg hc1)
    have hfloor : 0 ≤ |A.startFloor| := abs_nonneg _
    linarith
  obtain ⟨Tlin, hTlin⟩ := eventually_atTop.mp
    ((isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (div_pos (half_pos hη) (by positivity : (0 : ℝ) < (N : ℝ) + 1)))
  obtain ⟨Tconst, hTconst⟩ := eventually_atTop.mp
    ((isLittleO_pow_exp_pos_mul_atTop 0 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (div_pos (half_pos hη) hC0_pos))
  obtain ⟨T_half, hT_half_ge, hExpHalf⟩ :=
    exists_exp_half_le_scaled_exp_div_of_polylog A.commonBound (1 : ℝ)
      A.polylogBound A.commonBound_positive one_pos
  let T0 : ℝ := max (max Tlin Tconst) (max T_half 1)
  let H : RateThreshold m := ⟨[(.logarithm p, T0)]⟩
  have hgate : familyGate A H := by
    intro e he
    have heq : e = (.logarithm p, T0) := List.mem_singleton.mp he
    subst e
    obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons p
    exact ⟨t, ht, hte.symm⟩
  refine eventually_readyFilter_of_gated A H hgate (ClockWithin.singleton trivial)
    (Q := fun i u => ∀ sign (z : ℂ),
      z ∈ ((A.test i).geometry.room sign p).collar → z.re = u →
      (A.test i).path.enteringExceptional ⟨p.val + 1, hp⟩ ≤
        η * (A.test i).path.joinCost p u) ?_
  intro i u hH sign z hz hre
  let T := A.test i
  let G := T.geometry
  let P := T.path
  let next : Fin m := ⟨p.val + 1, hp⟩
  let Dent : ℝ := P.enteringExceptional next
  let f : ℝ := P.referenceLog p u
  let J : ℝ := P.joinCost p u
  have hf_ge : T0 ≤ f := by
    have hmem : (.logarithm p, T0) ∈ H.comparisons := List.mem_singleton.mpr rfl
    have h := hH (.logarithm p, T0) hmem
    simpa [RateExpression.eval, f] using h
  have hf_lin : Tlin ≤ f := ((le_max_left Tlin Tconst).trans (le_max_left _ _)).trans hf_ge
  have hf_const : Tconst ≤ f := ((le_max_right Tlin Tconst).trans (le_max_left _ _)).trans hf_ge
  have hf_half : T_half ≤ f := ((le_max_left T_half 1).trans (le_max_right _ _)).trans hf_ge
  have hf_one : 1 ≤ f := ((le_max_right T_half 1).trans (le_max_right _ _)).trans hf_ge
  have hf0 : 0 < f := zero_lt_one.trans_le hf_one
  have hstart_p : (G.room sign p).start < u := by
    rw [← hre]
    exact hz.1.1
  have hrate_pos : 0 < P.rate p u := G.rates_positive sign p u hstart_p
  have hrate_le : P.rate p u ≤ c * f * (1 + Real.log f) ^ N := by
    have hG_const : G.constant ≤ c := (A.geometry_bound i).trans (le_max_right 1 _)
    have hG_poly : G.polylogPower ≤ N := A.polylog_bound i
    have hbase : 1 ≤ 1 + Real.log f := by linarith [Real.log_nonneg hf_one]
    have hpow : (1 + Real.log f) ^ G.polylogPower ≤ (1 + Real.log f) ^ N :=
      pow_le_pow_right₀ hbase hG_poly
    calc
      P.rate p u ≤ G.constant * f * (1 + Real.log f) ^ G.polylogPower :=
        (G.real_rate_bounds sign p p u hstart_p).2
      _ ≤ c * f * (1 + Real.log f) ^ G.polylogPower := by
        have hcf : G.constant * f ≤ c * f :=
          mul_le_mul_of_nonneg_right hG_const hf0.le
        exact mul_le_mul_of_nonneg_right hcf (pow_nonneg (by linarith) _)
      _ ≤ c * f * (1 + Real.log f) ^ N :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hc0.le hf0.le)
  have hExp : Real.exp (f / 2) ≤ J := by
    have hrate_le_comm : P.rate p u ≤
        A.commonBound * f * (1 + Real.log f) ^ A.polylogBound := by
      calc
        P.rate p u ≤ G.constant * f * (1 + Real.log f) ^ G.polylogPower :=
          (G.real_rate_bounds sign p p u hstart_p).2
        _ ≤ A.commonBound * f * (1 + Real.log f) ^ G.polylogPower :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (A.geometry_bound i) hf0.le)
            (pow_nonneg (by linarith [Real.log_nonneg hf_one]) _)
        _ ≤ A.commonBound * f * (1 + Real.log f) ^ A.polylogBound :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by linarith [Real.log_nonneg hf_one]) (A.polylog_bound i))
            (mul_nonneg A.commonBound_positive.le hf0.le)
    have hL := hExpHalf f (P.rate p u) hf_half hrate_pos hrate_le_comm
    calc
      Real.exp (f / 2) ≤ 1 * (Real.exp f / P.rate p u) := hL
      _ = Real.exp f / P.rate p u := by rw [one_mul]
      _ = P.scale p u / P.rate p u := by simp [FreePath.scale, f]
      _ = J := by simp [J, FreePath.joinCost]
  have hin := collar_inward_next G hp hz
  have hstart_next : (G.room sign next).start < u := by
    rw [← hre]
    exact hin.1.1
  have hpos_next : 0 < next.val := Nat.succ_pos _
  have hDent_le_aff : Dent ≤ C0 + ((N : ℝ) + 1) * f := by
    by_cases hD : Dent ≤ G.constant
    · have hD_c : Dent ≤ c := hD.trans ((A.geometry_bound i).trans (le_max_right 1 _))
      have hc_le_C0 : c ≤ C0 := by
        have hlog : 0 ≤ 2 * Real.log c := mul_nonneg (by norm_num) (Real.log_nonneg hc1)
        have hfloor : 0 ≤ |A.startFloor| := abs_nonneg _
        linarith
      have hC0_le : C0 ≤ C0 + ((N : ℝ) + 1) * f := by
        have hNpos : 0 ≤ ((N : ℝ) + 1) * f :=
          mul_nonneg (by positivity) hf0.le
        linarith
      exact (hD_c.trans hc_le_C0).trans hC0_le
    · have hlarge : G.constant < Dent := lt_of_not_ge hD
      have hspeed := G.exceptional_large_speed sign next hpos_next u hstart_next hlarge
      have hfloor := A.start_floor i sign next hpos_next
      have hpred : (⟨next.val - 1, by omega⟩ : Fin m) = p := Fin.ext (by simp [next])
      rw [hpred] at hspeed
      have hG_pos : 0 < G.constant := G.constant_positive
      have hspeed_mul : Real.exp Dent * Real.exp (u - P.anchor) ≤ G.constant * P.rate p u := by
        have := (div_le_iff₀ hG_pos).mp hspeed
        calc Real.exp Dent * Real.exp (u - P.anchor) ≤ P.rate p u * G.constant := this
          _ = G.constant * P.rate p u := mul_comm _ _
      have hexp_floor : Real.exp (-A.startFloor) ≤ Real.exp (u - P.anchor) :=
        Real.exp_le_exp.mpr (by linarith)
      have hstep1 : Real.exp Dent * Real.exp (-A.startFloor) ≤ G.constant * P.rate p u :=
        (mul_le_mul_of_nonneg_left hexp_floor (Real.exp_pos _).le).trans hspeed_mul
      have hstep2 : Real.exp Dent ≤ G.constant * Real.exp A.startFloor * P.rate p u := by
        have heq : Real.exp Dent * Real.exp (-A.startFloor) * Real.exp A.startFloor =
            Real.exp Dent := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        calc Real.exp Dent = Real.exp Dent * Real.exp (-A.startFloor) * Real.exp A.startFloor := heq.symm
          _ ≤ (G.constant * P.rate p u) * Real.exp A.startFloor :=
            mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le
          _ = G.constant * Real.exp A.startFloor * P.rate p u := by ring
      have hGc : G.constant ≤ c := (A.geometry_bound i).trans (le_max_right 1 _)
      have hstep3 : Real.exp Dent ≤ c * Real.exp A.startFloor * (c * f * (1 + Real.log f) ^ N) := by
        calc Real.exp Dent ≤ G.constant * Real.exp A.startFloor * P.rate p u := hstep2
          _ ≤ c * Real.exp A.startFloor * P.rate p u :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGc (Real.exp_pos _).le) hrate_pos.le
          _ ≤ c * Real.exp A.startFloor * (c * f * (1 + Real.log f) ^ N) :=
            mul_le_mul_of_nonneg_left hrate_le (mul_nonneg hc0.le (Real.exp_pos _).le)
      have hprod : c * Real.exp A.startFloor * (c * f * (1 + Real.log f) ^ N) =
          Real.exp A.startFloor * (c ^ 2 * f * (1 + Real.log f) ^ N) := by ring
      rw [hprod] at hstep3
      have hlog_Dent : Dent ≤ Real.log (Real.exp A.startFloor * (c ^ 2 * f * (1 + Real.log f) ^ N)) := by
        rw [← Real.log_exp Dent]
        refine Real.log_le_log (Real.exp_pos _) hstep3
      have hinner_pos : 0 < c ^ 2 * f * (1 + Real.log f) ^ N := by
        refine mul_pos (mul_pos (pow_pos hc0 2) hf0) (pow_pos (by linarith [Real.log_nonneg hf_one]) _)
      have hsplit_log : Real.log (Real.exp A.startFloor * (c ^ 2 * f * (1 + Real.log f) ^ N)) =
          A.startFloor + Real.log (c ^ 2 * f * (1 + Real.log f) ^ N) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hinner_pos.ne', Real.log_exp]
      rw [hsplit_log] at hlog_Dent
      have hpow_le := log_mul_pow_le hc0 hf_one (N := N)
      have hfloor_le : A.startFloor ≤ |A.startFloor| := le_abs_self _
      calc Dent ≤ A.startFloor + Real.log (c ^ 2 * f * (1 + Real.log f) ^ N) := hlog_Dent
        _ ≤ |A.startFloor| + (2 * Real.log c + ((N : ℝ) + 1) * f) := add_le_add hfloor_le hpow_le
        _ ≤ C0 + ((N : ℝ) + 1) * f := by
          dsimp [C0]
          have hc_nonneg : 0 ≤ c := hc0.le
          linarith
  have hconst_le : C0 ≤ (η / 2) * Real.exp (f / 2) := by
    have hraw := hTconst f hf_const
    rw [pow_zero, Real.norm_eq_abs, abs_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hraw
    have heq : η / 2 / C0 * Real.exp (1 / 2 * f) = ((η / 2) * Real.exp (f / 2)) / C0 := by
      have : 1 / 2 * f = f / 2 := by ring
      rw [this]
      field_simp
    rw [heq] at hraw
    have hle := (le_div_iff₀ hC0_pos).mp hraw
    calc C0 = 1 * C0 := (one_mul C0).symm
      _ ≤ (η / 2) * Real.exp (f / 2) := hle
  have hlin_le : ((N : ℝ) + 1) * f ≤ (η / 2) * Real.exp (f / 2) := by
    have hraw := hTlin f hf_lin
    rw [pow_one, Real.norm_eq_abs, abs_of_pos hf0, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hraw
    have hN_pos : 0 < (N : ℝ) + 1 := by positivity
    have heq : η / 2 / ((N : ℝ) + 1) * Real.exp (1 / 2 * f) =
        ((η / 2) * Real.exp (f / 2)) / ((N : ℝ) + 1) := by
      have : 1 / 2 * f = f / 2 := by ring
      rw [this]
      field_simp
    rw [heq] at hraw
    have hle := (le_div_iff₀ hN_pos).mp hraw
    calc ((N : ℝ) + 1) * f = f * ((N : ℝ) + 1) := mul_comm _ _
      _ ≤ (η / 2) * Real.exp (f / 2) := hle
  have hDent_exp : Dent ≤ η * Real.exp (f / 2) := by
    calc Dent ≤ C0 + ((N : ℝ) + 1) * f := hDent_le_aff
      _ ≤ (η / 2) * Real.exp (f / 2) + (η / 2) * Real.exp (f / 2) := add_le_add hconst_le hlin_le
      _ = η * Real.exp (f / 2) := by ring
  exact hDent_exp.trans (mul_le_mul_of_nonneg_left hExp hη.le)

private theorem exp_log_re_lower {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) :
    Real.exp (P.referenceLog j z.re) * Real.exp (-G.error.value z.re) ≤
      Real.exp (((G.determination sign j).logarithm j z).re) := by
  have hreal := G.angular_real sign j j z le_rfl hz
  have hlow : P.referenceLog j z.re - G.error.value z.re ≤
      ((G.determination sign j).logarithm j z).re := by
    linarith [(abs_le.mp hreal).1]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hlow])

private theorem quarter_collar_is_thin (rate epsilon width error : ℝ)
    (hrate : 0 < rate) (hε : 0 ≤ epsilon) (herr : 0 ≤ error) (herror : error ≤ 1 / 100)
    (hwidth : width ≤ epsilon / (4 * rate ^ 2)) :
    (1 + error) * rate * width ≤ epsilon / (2 * rate) := by
  have hK : 0 ≤ (1 + error) * rate := by nlinarith
  have h1 : (1 + error) * rate * width ≤
      (1 + error) * rate * (epsilon / (4 * rate ^ 2)) :=
    mul_le_mul_of_nonneg_left hwidth hK
  have h2 : (1 + error) * rate * (epsilon / (4 * rate ^ 2)) =
      (1 + error) * epsilon / (4 * rate) := by
    have hrate0 : rate ≠ 0 := hrate.ne'
    field_simp [hrate0]
  have hcoeff : (1 + error) / 4 ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have h3 : (1 + error) * epsilon / (4 * rate) ≤ epsilon / (2 * rate) := by
    have hquot : 0 ≤ epsilon / rate := div_nonneg hε hrate.le
    calc (1 + error) * epsilon / (4 * rate)
        = ((1 + error) / 4) * (epsilon / rate) := by ring
      _ ≤ (1 / 2) * (epsilon / rate) := mul_le_mul_of_nonneg_right hcoeff hquot
      _ = epsilon / (2 * rate) := by ring
  calc (1 + error) * rate * width
      ≤ (1 + error) * rate * (epsilon / (4 * rate ^ 2)) := h1
    _ = (1 + error) * epsilon / (4 * rate) := h2
    _ ≤ epsilon / (2 * rate) := h3

private theorem signedPhase_abs_diff {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u v good : ℝ}
    (hu : (G.room sign j).start < u)
    (hv : v ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u))
    (hgood : good ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u)) :
    |signedPhase G sign j j u v - signedPhase G sign j j u good| ≤
      (1 + G.error.value u) * P.rate j u * |v - good| := by
  by_cases hvg : v = good
  · simp [hvg]
  · let φ := signedPhase G sign j j u
    let φ' : ℝ → ℝ := fun t =>
      fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign u t) Complex.I
    let a := min v good
    let b := max v good
    have hab : a < b := by
      rcases lt_trichotomy v good with h | h | h
      · simpa [a, b, min_eq_left h.le, max_eq_right h.le] using h
      · exact absurd h hvg
      · simpa [a, b, min_eq_right h.le, max_eq_left h.le] using h
    have hlower : (G.room sign j).lower u < a := by
      rw [lt_min_iff]
      exact ⟨hv.1, hgood.1⟩
    have hupper : b < (G.room sign j).upper u := by
      rw [max_lt_iff]
      exact ⟨hv.2, hgood.2⟩
    have hseg (t : ℝ) (ht : t ∈ Icc a b) :
        t ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u) :=
      ⟨lt_of_lt_of_le hlower ht.1, lt_of_le_of_lt ht.2 hupper⟩
    have hdom (t : ℝ) (ht : t ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u)) :
        atHeight sign u t ∈ (G.room sign j).domain :=
      (atHeight_mem_band_iff _ _ _).mpr ⟨hu, ht.1, ht.2⟩
    have hcont : ContinuousOn φ (Icc a b) := by
      intro t ht
      simpa [φ] using
        (hasDerivAt_signedPhase G (l := j) (hdom t (hseg t ht))).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t := by
      intro t ht
      simpa [φ, φ'] using
        hasDerivAt_signedPhase G (l := j) (hdom t (hseg t ⟨ht.1.le, ht.2.le⟩))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hab hcont hderiv
    have hc_dom : atHeight sign u c ∈ (G.room sign j).domain :=
      hdom c (hseg c ⟨hc.1.le, hc.2.le⟩)
    have hspeed := G.angular_speed sign j j (atHeight sign u c) le_rfl hc_dom
    rw [atHeight_re] at hspeed
    have hφ' : |φ' c| ≤ (1 + G.error.value u) * P.rate j u := by
      have habs : |φ' c - P.rate j u| ≤ G.error.value u * P.rate j u := by
        simpa [φ'] using hspeed
      have hrate_nonneg : 0 ≤ P.rate j u := (G.rates_positive sign j u hu).le
      calc |φ' c| = |(φ' c - P.rate j u) + P.rate j u| := by rw [sub_add_cancel]
        _ ≤ |φ' c - P.rate j u| + |P.rate j u| := abs_add_le _ _
        _ ≤ G.error.value u * P.rate j u + P.rate j u :=
            add_le_add habs (le_of_eq (abs_of_nonneg hrate_nonneg))
        _ = (1 + G.error.value u) * P.rate j u := by ring
    have hmul : φ' c * (b - a) = φ b - φ a := by
      rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
      exact hslope
    have hdiff : |φ b - φ a| ≤ (1 + G.error.value u) * P.rate j u * (b - a) := by
      rw [← hmul, abs_mul, abs_of_pos (sub_pos.mpr hab)]
      exact mul_le_mul_of_nonneg_right hφ' (sub_nonneg.mpr hab.le)
    have hspan : |v - good| = b - a := by
      rcases le_total v good with h | h
      · rw [show a = v from min_eq_left h, show b = good from max_eq_right h,
          abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [show a = good from min_eq_right h, show b = v from max_eq_left h,
          abs_of_nonneg (sub_nonneg.mpr h)]
    have hphase : |φ v - φ good| = |φ b - φ a| := by
      rcases le_total v good with h | h
      · rw [show a = v from min_eq_left h, show b = good from max_eq_right h, abs_sub_comm]
      · rw [show a = good from min_eq_right h, show b = v from max_eq_left h]
    calc |φ v - φ good| = |φ b - φ a| := hphase
      _ ≤ (1 + G.error.value u) * P.rate j u * (b - a) := hdiff
      _ = (1 + G.error.value u) * P.rate j u * |v - good| := by rw [hspan]

private theorem collar_scale_re_lower {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar)
    (hthin : (1 + G.error.value z.re) * P.rate j z.re *
        (G.room sign j).collarWidth z.re ≤
          G.epsilon j / (2 * P.rate j z.re)) :
    Real.exp (-G.error.value z.re) * G.epsilon j * P.joinCost j z.re / 2 ≤
      ((G.determination sign j).scale j z).re := by
  let room := G.room sign j
  have hstart : room.start < z.re := hz.1.1
  let u := z.re
  let v := signedHeight sign z
  let good := room.good u
  have hord := room.ordered u hstart
  have hcolw : 0 < room.collarWidth u := room.collar_positive u hstart
  have hsidew : 0 < room.sideWidth u := room.side_positive u hstart
  have hvabs := abs_lt.mp hz.2
  have hv_mem : v ∈ Ioo (room.lower u) (room.upper u) := by
    constructor <;> linarith
  have hgood_mem : good ∈ Ioo (room.lower u) (room.upper u) := by
    constructor <;> linarith
  have hrate : 0 < P.rate j u := G.rates_positive sign j u hstart
  have herr : 0 ≤ G.error.value u := G.error.nonnegative u
  have hosc := signedPhase_abs_diff G sign j hstart hv_mem hgood_mem
  have hK : 0 < (1 + G.error.value u) * P.rate j u := by nlinarith
  have hphase : |signedPhase G sign j j u v - signedPhase G sign j j u good| <
      G.epsilon j / (2 * P.rate j u) := by
    calc |signedPhase G sign j j u v - signedPhase G sign j j u good|
        ≤ (1 + G.error.value u) * P.rate j u * |v - good| := hosc
      _ < (1 + G.error.value u) * P.rate j u * room.collarWidth u :=
          mul_lt_mul_of_pos_left hz.2 hK
      _ ≤ G.epsilon j / (2 * P.rate j u) := hthin
  have hcos_phase (t : ℝ) : Real.cos (signedPhase G sign j j u t) =
      Real.cos (((G.determination sign j).logarithm j (atHeight sign u t)).im) := by
    cases sign <;> simp [signedPhase, lateralSign, Real.cos_neg]
  have hcos_good : Real.cos (signedPhase G sign j j u good) =
      G.epsilon j / P.rate j u := by
    rw [hcos_phase good]
    exact G.good_equation sign j u hstart
  have hlip := Real.abs_cos_sub_cos_le
    (signedPhase G sign j j u v) (signedPhase G sign j j u good)
  have hcos_v : G.epsilon j / (2 * P.rate j u) ≤
      Real.cos (signedPhase G sign j j u v) := by
    set Δ : ℝ := signedPhase G sign j j u v - signedPhase G sign j j u good
    have hdrop : Real.cos (signedPhase G sign j j u good) - |Δ| ≤
        Real.cos (signedPhase G sign j j u v) := by
      linarith [(abs_le.mp hlip).1]
    have hΔ : |Δ| ≤ G.epsilon j / (2 * P.rate j u) := hphase.le
    have hhalf : G.epsilon j / (2 * P.rate j u) ≤
        G.epsilon j / P.rate j u - |Δ| := by
      have hsub : G.epsilon j / P.rate j u - G.epsilon j / (2 * P.rate j u) =
          G.epsilon j / (2 * P.rate j u) := by ring
      linarith [hsub]
    rw [hcos_good] at hdrop
    linarith [hdrop, hhalf]
  have hz_at : z = atHeight sign u v := (atHeight_signedHeight sign z).symm
  have hcos_im : G.epsilon j / (2 * P.rate j u) ≤
      Real.cos (((G.determination sign j).logarithm j z).im) := by
    rw [hz_at, ← hcos_phase v]
    exact hcos_v
  have hexp := exp_log_re_lower G sign j hz.1
  rw [BandDetermination.scale, Complex.exp_re]
  calc Real.exp (-G.error.value u) * G.epsilon j * P.joinCost j u / 2
      = Real.exp (P.referenceLog j u) * Real.exp (-G.error.value u) *
          (G.epsilon j / (2 * P.rate j u)) := by
        rw [FreePath.joinCost, FreePath.scale]; ring
    _ ≤ Real.exp (((G.determination sign j).logarithm j z).re) *
          (G.epsilon j / (2 * P.rate j u)) := by
        have hden : 0 < 2 * P.rate j u := mul_pos (by norm_num) hrate
        exact mul_le_mul_of_nonneg_right hexp
          (div_nonneg (G.epsilon_positive j).le hden.le)
    _ ≤ Real.exp (((G.determination sign j).logarithm j z).re) *
          Real.cos (((G.determination sign j).logarithm j z).im) :=
        mul_le_mul_of_nonneg_left hcos_im (Real.exp_pos _).le

private theorem uniform_collar_quarter_lower {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (p : Fin m) {εlow : ℝ}
    (hε : ∀ i, εlow ≤ (A.test i).geometry.epsilon p) :
    ∀ᶠ x in readyFilter A, ∀ sign (z : ℂ),
      z ∈ ((A.test x.1).geometry.room sign p).collar → z.re = x.2 →
      εlow * (A.test x.1).path.joinCost p x.2 / 4 ≤
        (((A.test x.1).geometry.determination sign p).scale p z).re := by
  have herrAtTop : ∀ᶠ u in atTop, A.geometry_error.value u ≤ (1 : ℝ) / 100 := by
    have hlt : ∀ᶠ u in atTop, A.geometry_error.value u < (1 : ℝ) / 100 :=
      (tendsto_order.mp A.geometry_error.tends_zero).2 _ (by norm_num : (0 : ℝ) < 1 / 100)
    exact hlt.mono fun _ hu => hu.le
  have herrReady := uniformReady_atTop A herrAtTop
  filter_upwards [herrReady] with x hu sign z hz hre
  let T := A.test x.1
  let G := T.geometry
  let P := T.path
  have hpathStart : P.start < x.2 := by
    calc
      P.start ≤ G.commonStart := G.path_start
      _ = (G.room sign p).start := (G.common_start sign p).symm
      _ < x.2 := by rw [← hre]; exact hz.1.1
  have herror : G.error.value z.re ≤ 1 / 100 := by
    rw [hre]
    exact (A.geometry_error_bound x.1 x.2 (by
      rw [← hre]
      exact T.cut_le_re_of_mem_room hz.1)).trans (hu hpathStart)
  have hstart : (G.room sign p).start < z.re := hz.1.1
  have hrate : 0 < P.rate p z.re := G.rates_positive sign p z.re hstart
  have hwidth := G.collar_width_quarter sign p z.re hstart
  have hthin := quarter_collar_is_thin (P.rate p z.re) (G.epsilon p)
    ((G.room sign p).collarWidth z.re) (G.error.value z.re) hrate (G.epsilon_positive p).le
    (G.error.nonnegative z.re) herror hwidth
  have hbase := collar_scale_re_lower G sign p z hz hthin
  have hexp_half : (1 : ℝ) / 2 ≤ Real.exp (-G.error.value z.re) := by
    have hsub : (1 : ℝ) / 2 ≤ 1 - G.error.value z.re := by linarith
    have hexp : 1 - G.error.value z.re ≤ Real.exp (-G.error.value z.re) := by
      linarith [Real.add_one_le_exp (-G.error.value z.re)]
    exact hsub.trans hexp
  have hJpos : 0 < P.joinCost p z.re := div_pos (Real.exp_pos _) hrate
  have hcoe : 0 ≤ G.epsilon p * P.joinCost p z.re / 2 :=
    div_nonneg (mul_nonneg (G.epsilon_positive p).le hJpos.le) (by norm_num)
  have hquarter : G.epsilon p * P.joinCost p x.2 / 4 ≤
      Real.exp (-G.error.value z.re) * G.epsilon p * P.joinCost p z.re / 2 := by
    calc
      G.epsilon p * P.joinCost p x.2 / 4
          = (1 / 2) * (G.epsilon p * P.joinCost p z.re / 2) := by
            rw [hre]; ring
      _ ≤ Real.exp (-G.error.value z.re) * (G.epsilon p * P.joinCost p z.re / 2) :=
            mul_le_mul_of_nonneg_right hexp_half hcoe
      _ = Real.exp (-G.error.value z.re) * G.epsilon p * P.joinCost p z.re / 2 := by ring
  have hlower := hquarter.trans hbase
  have hJpos_u : 0 ≤ P.joinCost p x.2 := by
    rw [← hre]
    exact hJpos.le
  have hε_le : εlow * P.joinCost p x.2 / 4 ≤ G.epsilon p * P.joinCost p x.2 / 4 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hε x.1) hJpos_u) (by norm_num)
  exact hε_le.trans hlower

private theorem readyFilter_threshold_ready {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (H : RateThreshold m) (hgate : familyGate A H)
    (hwithin : ClockWithin A H) :
    ∀ᶠ x in readyFilter A, H.Ready (A.test x.1).path x.2 :=
  readyFilter_ready A H hgate hwithin

/-- Requested later children are suppressed on the band-`p` collars with one constant and one
precision, along `readyFilter`. Source: 03-separation.tex:1065–1102. -/
theorem uniform_later_child_terms_decay {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {lf : Filter (ι × ℝ)} (hl : lf ≤ readyFilter A)
    (hB : ∀ᶠ x in lf, B.threshold.Ready (A.test x.1).path x.2) {p : Fin m}
    {ell : Space m} (hp : p.val + 1 < m)
    (a : ℝ) (hzeroth : [] ∈ R.derivatives) {εlow : ℝ} (hεlow : 0 < εlow)
    (hε : ∀ i, εlow ≤ (A.test i).geometry.epsilon p) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ x in lf,
      (A.test x.1).workingAnchor - R.backstep ≤ x.2 → ∀ sign (b' : ℝ), a < b' →
      (sign, PacketLabel.child p (prefixCoefficients ell p) b') ∈ R.labels →
      ∀ z ∈ ((A.test x.1).geometry.room sign p).collar, z.re = x.2 →
        ‖Complex.exp (((a - b' : ℝ) : ℂ) *
            (((A.test x.1).geometry.determination sign p).scale p z)) *
          ((E x.1).raw sign (PacketLabel.child p (prefixCoefficients ell p) b')).jet [] z‖ ≤
        K * Real.exp (-c * (A.test x.1).path.joinCost p x.2) := by
  let next : Fin m := ⟨p.val + 1, hp⟩
  let α := prefixCoefficients ell p
  let later : Set ℝ :=
    {t | ∃ sign, (sign, PacketLabel.child p α t) ∈ R.labels ∧ a < t}
  have hfin : later.Finite := by
    let emb : later → {x // x ∈ R.labels} := fun t =>
      ⟨(Classical.choose t.property, PacketLabel.child p α t.val),
        (Classical.choose_spec t.property).1⟩
    have hinj : Function.Injective emb := by
      intro t1 t2 hEq
      apply Subtype.ext
      have hchild : PacketLabel.child p α t1.val = PacketLabel.child p α t2.val :=
        congrArg Prod.snd (congrArg Subtype.val hEq)
      exact child_exponent_injective α hchild
    exact Finite.of_injective emb hinj
  by_cases hne : later.Nonempty
  · obtain ⟨bmin, hmin⟩ := hfin.isPWO.exists_minimal hne
    have hbmin_mem : bmin ∈ later := (minimal_mem_iff.mp hmin).1
    obtain ⟨_, _, habmin⟩ := hbmin_mem
    let δ : ℝ := bmin - a
    have hδ : 0 < δ := sub_pos.mpr habmin
    have hC : 0 < B.constant := B.constant_positive
    let c : ℝ := εlow * δ / 16
    have hc : 0 < c := div_pos (mul_pos hεlow hδ) (by norm_num)
    let η : ℝ := c / (2 * B.constant)
    have hη : 0 < η := div_pos hc (mul_pos two_pos hC)
    have hBη : B.constant * η = c / 2 := by
      simp only [η]
      field_simp
    let K : ℝ := 1
    have hK : 0 < K := one_pos
    have hbmin_le : ∀ y ∈ later, bmin ≤ y := by
      intro y hy
      rcases le_total y bmin with hle | hle
      · exact le_of_eq ((minimal_mem_iff.mp hmin).2 hy hle)
      · exact hle
    refine ⟨K, c, hK, hc, ?_⟩
    filter_upwards [uniform_next_real_le_local B hl hB hp hη,
        (uniform_enteringExceptional_le A hp hη).filter_mono hl,
        (uniform_collar_quarter_lower A p hε).filter_mono hl,
        hB] with
      x hu_next hu_dent hu_low hu_ready
    intro hstart sign b' hab hlabel z hz hre
    have hbmem : b' ∈ later := ⟨sign, hlabel, hab⟩
    have hgap : δ ≤ b' - a := by linarith [hbmin_le b' hbmem]
    have hab_le : a - b' ≤ -δ := by linarith
    rw [child_label_eq_castSucc hp b'] at hlabel ⊢
    have hin := collar_inward_next (A.test x.1).geometry hp hz
    have hbelow : z ∈ ((A.test x.1).geometry.room sign next).belowSide := ⟨hin.1, hin.2.2.le⟩
    have hready_z : B.threshold.Ready (A.test x.1).path z.re := by
      rw [hre]
      exact hu_ready
    have hraw := B.raw_growth x.1 sign next (Fin.snoc α b') [] hzeroth z
      ⟨⟨hbelow, by rw [hre]; exact hstart, hready_z⟩,
        Or.inl ⟨next, _, rfl, hlabel, hbelow⟩⟩
    let Zp : ℂ := ((A.test x.1).geometry.determination sign p).scale p z
    let Zn : ℂ := ((A.test x.1).geometry.determination sign next).scale next z
    let Dent : ℝ := (A.test x.1).path.enteringExceptional next
    let J : ℝ := (A.test x.1).path.joinCost p x.2
    have hZp : εlow * J / 4 ≤ Zp.re := by
      simpa [Zp, J, hre] using hu_low sign z hz hre
    have hZn : Zn.re ≤ η * J := by
      simpa [Zn, next, J] using hu_next sign z hz hre
    have hDent : Dent ≤ η * J := by
      simpa [Dent, next, J] using hu_dent sign z hz hre
    have hrate : 0 < (A.test x.1).path.rate p x.2 :=
      (A.test x.1).geometry.rates_positive sign p x.2 (by rw [← hre]; exact hz.1.1)
    have hJpos : 0 ≤ J := by
      simpa [J, FreePath.joinCost, FreePath.scale] using (div_pos (Real.exp_pos _) hrate).le
    have hRe_le : (a - b') * Zp.re ≤ -((εlow * δ) / 4) * J := by
      have hnonpos : a - b' ≤ 0 := by linarith
      have hcoe : 0 ≤ (εlow * J) / 4 := div_nonneg (mul_nonneg hεlow.le hJpos) (by norm_num)
      calc
        (a - b') * Zp.re ≤ (a - b') * ((εlow * J) / 4) :=
          mul_le_mul_of_nonpos_left hZp hnonpos
        _ ≤ (-δ) * ((εlow * J) / 4) := mul_le_mul_of_nonneg_right hab_le hcoe
        _ = -((εlow * δ) / 4) * J := by ring
    have hZn_le : B.constant * Zn.re ≤ (c / 2) * J := by
      calc
        B.constant * Zn.re ≤ B.constant * (η * J) := mul_le_mul_of_nonneg_left hZn hC.le
        _ = (B.constant * η) * J := by ring
        _ = (c / 2) * J := by rw [hBη]
    have hDent_le : B.constant * Dent ≤ (c / 2) * J := by
      calc
        B.constant * Dent ≤ B.constant * (η * J) := mul_le_mul_of_nonneg_left hDent hC.le
        _ = (B.constant * η) * J := by ring
        _ = (c / 2) * J := by rw [hBη]
    have hsum : (a - b') * Zp.re + B.constant * Zn.re + B.constant * Dent ≤ -c * J := by
      have hstep : (a - b') * Zp.re + B.constant * Zn.re ≤ -((εlow * δ) / 4) * J + (c / 2) * J :=
        add_le_add hRe_le hZn_le
      have hstep2 : (a - b') * Zp.re + B.constant * Zn.re + B.constant * Dent ≤
          -((εlow * δ) / 4) * J + (c / 2) * J + (c / 2) * J :=
        add_le_add hstep hDent_le
      have hfour : (εlow * δ) / 4 = 4 * c := by
        simp only [c]
        ring
      have htwo : -((εlow * δ) / 4) * J + (c / 2) * J + (c / 2) * J = -(3 * c) * J := by
        rw [hfour]
        ring
      have hthree : -(3 * c) * J ≤ -c * J := by
        have : 0 ≤ 2 * c * J := mul_nonneg (mul_nonneg (by norm_num) hc.le) hJpos
        linarith
      linarith
    have hraw_norm : ‖((E x.1).raw sign ⟨next.castSucc, Fin.snoc α b'⟩).jet [] z‖ ≤
        Real.exp (B.constant * Zn.re + B.constant * Dent) := by
      simpa [Zn, Dent] using norm_le_exp_of_logPlusNorm_le hraw
    calc
      ‖Complex.exp (((a - b' : ℝ) : ℂ) * Zp) *
          ((E x.1).raw sign ⟨next.castSucc, Fin.snoc α b'⟩).jet [] z‖
          ≤ ‖Complex.exp (((a - b' : ℝ) : ℂ) * Zp)‖ *
              ‖((E x.1).raw sign ⟨next.castSucc, Fin.snoc α b'⟩).jet [] z‖ :=
            norm_mul_le _ _
      _ = Real.exp ((a - b') * Zp.re) *
            ‖((E x.1).raw sign ⟨next.castSucc, Fin.snoc α b'⟩).jet [] z‖ := by
            rw [Complex.norm_exp, Complex.re_ofReal_mul]
      _ ≤ Real.exp ((a - b') * Zp.re) * Real.exp (B.constant * Zn.re + B.constant * Dent) :=
            mul_le_mul_of_nonneg_left hraw_norm (Real.exp_pos _).le
      _ = Real.exp ((a - b') * Zp.re + (B.constant * Zn.re + B.constant * Dent)) := by
            rw [← Real.exp_add]
      _ ≤ Real.exp (-c * J) := by
            apply Real.exp_le_exp.mpr
            have hassoc : (a - b') * Zp.re + (B.constant * Zn.re + B.constant * Dent) =
                (a - b') * Zp.re + B.constant * Zn.re + B.constant * Dent := by ring
            rw [hassoc]
            exact hsum
      _ = 1 * Real.exp (-c * J) := by rw [one_mul]
      _ = K * Real.exp (-c * (A.test x.1).path.joinCost p x.2) := by simp [K, J]
  · refine ⟨1, 1, by norm_num, by norm_num, Eventually.of_forall fun _ _ sign b' hab hlabel _ _ _ => ?_⟩
    exact (hne ⟨b', ⟨sign, hlabel, hab⟩⟩).elim

end Hilbert16.Separation
