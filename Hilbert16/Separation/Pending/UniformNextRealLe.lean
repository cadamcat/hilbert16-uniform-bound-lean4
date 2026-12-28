import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.UniformFamilies
/-!
# The next band's scale is small on the collars of a family

On the band-`p` collars of every member of a family, the real part of the scale of band `p + 1` is
at most any fixed fraction of the band-`p` join cost, at every point ready for one gated threshold.
Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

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

/-- The next band's scale is at most `η` times the join cost on the band-`p` collars, along
`readyFilter`. Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597. -/
theorem uniform_next_real_le {R : PacketRequest m n k b} {ι : Type}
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
      intro i' j' hij
      rcases lt_or_eq_of_le hij with hlt | heq
      · have hpair : (i', j') ∈ gapPairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hmem :
            ((.add (.logarithm i') (.mul (.constant (-1)) (.logarithm j'))), 0) ∈
              H.comparisons := by
          change ((.add (.logarithm i')
            (.mul (.constant (-1)) (.logarithm j'))), 0) ∈
              B.threshold.comparisons ++ ((.logarithm p, T0) :: gapComparisons)
          exact List.mem_append_right _ <| List.mem_cons.mpr <| Or.inr <|
            List.mem_map.mpr ⟨(i', j'), Finset.mem_toList.mpr hpair, rfl⟩
        have hgap := hH
          ((.add (.logarithm i') (.mul (.constant (-1)) (.logarithm j'))), 0) hmem
        have hgap' : 0 ≤ P.referenceLog i' u + (-1) * P.referenceLog j' u := by
          simpa [RateExpression.eval] using hgap
        linarith
      · rw [heq]
    let Cb : ℝ := B.constant
    let jp : ℝ := B.joinPrecision
    have hC : 0 < Cb := B.constant_positive
    have hjp : 0 < jp := B.joinPrecision_positive
    have hf_half : T_half ≤ f := by
      dsimp [f]
      exact (le_max_left T_half Tlin0).trans ((le_max_left Tbase _).trans hlogThreshold)
    have hf_lin : Tlin ≤ f := by
      dsimp [f]
      exact (le_max_left Tlin 0).trans
        ((le_max_right T_half Tlin0).trans ((le_max_left Tbase _).trans hlogThreshold))
    have hf0 : 0 ≤ f := by
      dsimp [f]
      exact (le_max_right Tlin 0).trans
        ((le_max_right T_half Tlin0).trans ((le_max_left Tbase _).trans hlogThreshold))
    have hf_log : 2 * Real.log Jneed ≤ f := by
      dsimp [f]
      exact (le_max_right Tbase _).trans hlogThreshold
    have hf1 : 1 ≤ f := hT_half_ge.trans hf_half
    have hrate_pos : 0 < P.rate p u := G.rates_positive sign p u hstart
    have hJpos : 0 < J := by
      simpa [J, FreePath.joinCost, FreePath.scale] using div_pos (Real.exp_pos _) hrate_pos
    have hconst : G.constant ≤ A.commonBound := A.geometry_bound i
    have hpoly : G.polylogPower ≤ A.polylogBound := A.polylog_bound i
    have hlog0 : 0 ≤ Real.log f := Real.log_nonneg hf1
    have hbase : 1 ≤ 1 + Real.log f := by linarith
    have hpow : (1 + Real.log f) ^ G.polylogPower ≤
        (1 + Real.log f) ^ A.polylogBound := pow_le_pow_right₀ hbase hpoly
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
                      ring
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

end Hilbert16.Separation
