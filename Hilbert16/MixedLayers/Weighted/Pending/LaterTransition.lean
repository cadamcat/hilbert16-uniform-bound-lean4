import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.StageCross
/-!
# Transitions on the bands with bins
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The jet of the zero function is zero, for every word of independent derivatives. -/
private theorem laterW_complexIndependentJet_zero {d : ℕ} (wd : List (ComplexDerivativeSlot d)) :
    complexIndependentJet wd (0 : ComplexSpace d → ℂ) = 0 := by
  induction wd with
  | nil => rfl
  | cons slot rest ih =>
    funext x
    obtain ⟨j, im⟩ := slot
    change fderiv ℝ (complexIndependentJet rest (0 : ComplexSpace d → ℂ)) x _ = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

/-- The ordinary germ of the zero function is zero. -/
private theorem laterW_ordinaryGermAt_zero :
    ordinaryGermAt b (fun _ : Space n => (0 : ℂ)) = 0 := by
  unfold ordinaryGermAt
  rw [dif_pos (analyticAt_const : AnalyticAt ℝ (fun _ : Space n => (0 : ℂ)) b)]
  apply Subtype.ext
  rfl

/-- The lead charge of a child label after the lead node is the lead charge of its parent. -/
private theorem laterW_charge_snoc (X : MixedWeightedChart word A) (t : TransitionRequest m)
    (hj : X.lead < t.band) (c : ℝ) :
    X.charge (Fin.snoc t.prefixValues c) = X.charge t.prefixValues := by
  unfold MixedWeightedChart.charge weightedCharge
  have hlt : X.lead.val < t.band.val + 1 := by
    have := Fin.lt_def.mp hj
    omega
  rw [dif_pos hlt, dif_pos (Fin.lt_def.mp hj)]
  congr 1
  have hidx : (⟨X.lead.val, hlt⟩ : Fin (t.band.val + 1)) =
      Fin.castSucc ⟨X.lead.val, Fin.lt_def.mp hj⟩ := Fin.ext rfl
  rw [hidx, Fin.snoc_castSucc]

/-- At a negative lead charge the raw value at the parent label vanishes. -/
private theorem laterW_rawFun_parent_neg (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hν : ¬ 0 ≤ X.charge t.prefixValues) (x : ComplexSpace (n + k)) :
    X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ x = 0 := by
  classical
  have hl : X.lead.val < t.band.val := Fin.lt_def.mp hj
  unfold MixedWeightedChart.rawFun
  have h0 : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  rw [if_neg h0, if_neg hpres]
  have hlast : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    have := t.band.isLt
    omega
  rw [dif_neg hlast]
  have hle : ¬ ((⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val ≤ X.lead.val) := by
    simp only [Fin.val_castSucc]
    omega
  dsimp only
  rw [if_neg hle, dif_neg hν]

/-- At a negative lead charge the raw values at the children of a transition vanish. -/
private theorem laterW_rawFun_child_neg (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (hj : X.lead < t.band)
    (hν : ¬ 0 ≤ X.charge t.prefixValues) (harray : array = X.array)
    (c : ℝ) (x : ComplexSpace (n + k)) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x = 0 := by
  classical
  have hl : X.lead.val < t.band.val := Fin.lt_def.mp hj
  set lab : PacketLabel m := PacketLabel.child t.band t.prefixValues c
  have hlab : lab = ⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ := rfl
  unfold MixedWeightedChart.rawFun
  rw [hlab]
  have h0 : (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  rw [if_neg h0]
  by_cases habs : labelAbsent (X.jet array).tree t.sign
      ⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩
  · simp [habs]
  · rw [if_neg habs]
    by_cases hlast : (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m).1 =
        Fin.last m
    · rw [dif_pos hlast]
      set e : Space m := leafExponent
        (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m) hlast
      have hdim : t.band.val + 1 = m := by
        have hv := congrArg Fin.val hlast
        simp only [Fin.val_last] at hv
        exact hv
      have hlt : X.lead.val < m := by omega
      have hcoord : e ⟨X.lead.val, hlt⟩ = t.prefixValues ⟨X.lead.val, hl⟩ := by
        simp only [e, leafExponent]
        have hidx (p : X.lead.val < t.band.val + 1) :
            (⟨X.lead.val, p⟩ : Fin (t.band.val + 1)) = Fin.castSucc ⟨X.lead.val, hl⟩ :=
          Fin.ext rfl
        rw [hidx, Fin.snoc_castSucc]
      have heq : weightedCharge X.lead X.leadCoeff e = X.charge t.prefixValues := by
        unfold MixedWeightedChart.charge
        unfold weightedCharge
        rw [dif_pos hlt, dif_pos hl, hcoord]
      have hcharge : ¬ 0 ≤ weightedCharge X.lead X.leadCoeff e := by
        rw [heq]
        exact hν
      have hgerm : ((X.jet array).tree.array t.sign).coeff (exponentOfCoordinates m e) = 0 := by
        rw [(X.jet array).tree_array, harray, X.leaf t.sign e]
        simp only [dif_neg hcharge]
        exact laterW_ordinaryGermAt_zero
      rw [flagCoefficient_value_of_eq_zero hgerm]
    · rw [dif_neg hlast]
      have hle : ¬ ((⟨⟨t.band.val + 1, by omega⟩,
          Fin.snoc t.prefixValues c⟩ : PacketLabel m).1.val ≤ X.lead.val) := by
        simp only
        omega
      rw [if_neg hle]
      have hneg : ¬ 0 ≤ X.charge (Fin.snoc t.prefixValues c) := by
        rw [laterW_charge_snoc X t hj c]
        exact hν
      simp [hneg]

/-- At a negative lead charge the transition remainder vanishes identically. -/
private theorem laterW_transitionFun_of_neg (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (t : TransitionRequest m) (terms : Finset ℝ)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hν : ¬ 0 ≤ X.charge t.prefixValues) (harray : array = X.array)
    (x : ComplexSpace (n + k)) :
    X.transitionFun array t terms x = 0 := by
  have hparent := laterW_rawFun_parent_neg X array t hpres hj hν x
  unfold MixedWeightedChart.transitionFun
  rw [hparent, sub_eq_zero]
  exact (Finset.sum_eq_zero fun c _ => by
    rw [laterW_rawFun_child_neg X array t hj hν harray c x, mul_zero]).symm

/-- A transition remainder that vanishes identically has zero jets, so the threshold bound holds with
constant zero. -/
private theorem laterW_eventually_of_zero (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hzero : X.transitionFun array t ((X.plan array R').truncation t ht).terms = 0) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (X.plan array R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (X.transitionFun array t ((X.plan array R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget *
            (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  refine ⟨0, ⟨[]⟩, ?_, ?_⟩
  · intro e he
    simp at he
  · intro K H hK _ i word' _ z _ _
    rw [hzero, laterW_complexIndependentJet_zero]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg hK (le_of_lt (Real.exp_pos _))

/-- Below the bin limit the raw value of the parent of a transition at a nonnegative charge is the
weighted value of its prefix. -/
private theorem laterW_rawFun_parent_bin (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hν : 0 ≤ X.charge t.prefixValues) (hb : t.band.val < X.binLimit) :
    X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ =
      X.weightedValue _ hν (bandStage X.binNode t.band.val) t.band.val t.band.isLt.le t.prefixValues := by
  classical
  have hl : X.lead.val < t.band.val := Fin.lt_def.mp hj
  unfold MixedWeightedChart.rawFun
  have h0 : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have hlast : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    have := t.band.isLt
    omega
  have hle : ¬ ((⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val ≤ X.lead.val) := by
    simp only [Fin.val_castSucc]
    omega
  have hb' : (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m).1.val < X.binLimit := by
    simpa using hb
  rw [if_neg h0, if_neg hpres, dif_neg hlast]
  dsimp only
  rw [if_neg hle, dif_pos hν, if_pos hb']
  rfl

/-- Taylor coefficients of the zero function vanish. -/
private theorem laterW_smallTaylorCoeff_zero {p n : ℕ}
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun _ => (0 : ℂ)) y β = 0 := by
  unfold smallTaylorCoeff
  rw [iteratedFDeriv_fun_zero]
  simp

/-- An extraction whose value is identically zero is the zero function. -/
private theorem laterW_extract_of_zero {E : FlagChartExtension D} (P : FlagPresentation E)
    (hP : P.value = fun _ => 0) (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k)) :
    P.extract j hj α x = 0 := by
  rw [P.extract_eq_sum j hj α (P.matches_finite j hj α) x]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [hP, laterW_smallTaylorCoeff_zero, zero_mul]

/-- Outside the chart charges every raw presentation has zero value. -/
private theorem laterW_rawPres_value_zero (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (hmem : ν ∉ X.chargeSet) (s : Bool) (p : ℤ) :
    (X.rawPres ν hν s p).value = fun _ => 0 := by
  change (X.pres ν hν s p).value = fun _ => 0
  exact X.value_zero ν hν s p hmem

/-- A weighted value whose bin extractions vanish is zero. -/
private theorem laterW_weightedValue_of_zero (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (s : Bool)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hz : ∀ p : ℤ, (X.rawPres ν hν s p).value = fun _ => 0) :
    X.weightedValue ν hν s j hj α x = 0 := by
  unfold MixedWeightedChart.weightedValue
  have h : ∀ p : ℤ, (X.weight p x : ℂ) * (X.rawPres ν hν s p).extract j hj α x = 0 := fun p => by
    rw [laterW_extract_of_zero _ (hz p) j hj α x, mul_zero]
  simp only [h, finsum_zero]

/-- Outside the chart charges a child of a transition has zero raw value. -/
private theorem laterW_rawFun_child_outside (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (hj : X.lead < t.band) (hν : 0 ≤ X.charge t.prefixValues)
    (hmem : X.charge t.prefixValues ∉ X.chargeSet) (harray : array = X.array) (c : ℝ)
    (x : ComplexSpace (n + k)) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) x = 0 := by
  classical
  have hν' : 0 ≤ X.charge (Fin.snoc t.prefixValues c) := by
    rw [laterW_charge_snoc X t hj c]
    exact hν
  have hmem' : X.charge (Fin.snoc t.prefixValues c) ∉ X.chargeSet := by
    rw [laterW_charge_snoc X t hj c]
    exact hmem
  have hl : X.lead.val < t.band.val := Fin.lt_def.mp hj
  have h0 : (PacketLabel.child t.band t.prefixValues c).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [PacketLabel.child] at hv
  have hle : ¬ ((PacketLabel.child t.band t.prefixValues c).1.val ≤ X.lead.val) := by
    simp [PacketLabel.child]
    omega
  have hν2 : 0 ≤ X.charge (PacketLabel.child t.band t.prefixValues c).2 := hν'
  unfold MixedWeightedChart.rawFun
  rw [if_neg h0]
  by_cases habs : labelAbsent (X.jet array).tree t.sign (PacketLabel.child t.band t.prefixValues c)
  · rw [if_pos habs]
  · rw [if_neg habs]
    by_cases hlast : (PacketLabel.child t.band t.prefixValues c).1 = Fin.last m
    · rw [dif_pos hlast]
      set e : Space m := leafExponent
        (⟨⟨t.band.val + 1, by omega⟩, Fin.snoc t.prefixValues c⟩ : PacketLabel m) hlast
      have hdim : t.band.val + 1 = m := by
        have hv := congrArg Fin.val hlast
        simp only [PacketLabel.child, Fin.val_last] at hv
        exact hv
      have hlt : X.lead.val < m := by omega
      have hcoord : e ⟨X.lead.val, hlt⟩ = t.prefixValues ⟨X.lead.val, hl⟩ := by
        simp only [e, leafExponent]
        have hidx (p : X.lead.val < t.band.val + 1) :
            (⟨X.lead.val, p⟩ : Fin (t.band.val + 1)) = Fin.castSucc ⟨X.lead.val, hl⟩ :=
          Fin.ext rfl
        rw [hidx, Fin.snoc_castSucc]
      have heq : weightedCharge X.lead X.leadCoeff e = X.charge t.prefixValues := by
        unfold MixedWeightedChart.charge
        unfold weightedCharge
        rw [dif_pos hlt, dif_pos hl, hcoord]
      have hpos_e : 0 ≤ weightedCharge X.lead X.leadCoeff e := by
        rw [heq]
        exact hν
      have hnot_e : weightedCharge X.lead X.leadCoeff e ∉ X.chargeSet := by
        rw [heq]
        exact hmem
      have hgerm : ((X.jet array).tree.array t.sign).coeff (exponentOfCoordinates m e) = 0 := by
        rw [(X.jet array).tree_array, harray, X.leaf t.sign e]
        simp only [dif_pos hpos_e]
        convert laterW_ordinaryGermAt_zero using 2
        funext s
        exact laterW_extract_of_zero _ (X.value_zero _ hpos_e true (X.finalBin e) hnot_e) m le_rfl e _
      show (flagCoefficient (((X.jet array).tree.array t.sign).coeff (exponentOfCoordinates m e))).value
        (complexOrdinaryPart x) = 0
      rw [flagCoefficient_value_of_eq_zero hgerm]
    · rw [dif_neg hlast, if_neg hle, dif_pos hν2]
      by_cases hb : (PacketLabel.child t.band t.prefixValues c).1.val < X.binLimit
      · rw [if_pos hb]
        exact laterW_weightedValue_of_zero X _ hν' _ _ _ _ x (fun p => laterW_rawPres_value_zero X _ hν' hmem' _ p)
      · rw [if_neg hb]
        exact laterW_extract_of_zero _ (laterW_rawPres_value_zero X _ hν' hmem' _ _) _ _ _ x

/-- Outside the chart charges, on a bin band, the whole transition remainder vanishes. -/
private theorem laterW_transitionFun_of_outside (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (terms : Finset ℝ)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hν : 0 ≤ X.charge t.prefixValues)
    (hmem : X.charge t.prefixValues ∉ X.chargeSet) (hb : t.band.val < X.binLimit)
    (harray : array = X.array) (x : ComplexSpace (n + k)) :
    X.transitionFun array t terms x = 0 := by
  have hparent : X.rawFun array t.sign ⟨t.band.castSucc, t.prefixValues⟩ x = 0 := by
    rw [laterW_rawFun_parent_bin X array t hpres hj hν hb]
    exact laterW_weightedValue_of_zero X _ hν _ _ _ _ x (fun p => laterW_rawPres_value_zero X _ hν hmem _ p)
  unfold MixedWeightedChart.transitionFun
  rw [hparent, sub_eq_zero]
  exact (Finset.sum_eq_zero fun c _ => by
    rw [laterW_rawFun_child_outside X array t hj hν hmem harray c x, mul_zero]).symm

/-- On the bands with bins the transition remainders of the bin-weighted extractions decay at the budget. Source: `08-mixed.tex:1138–1225`. -/
theorem MixedWeightedChart.laterTransition_jets (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (harray : array = X.array)
    (hT : T.Covers (X.plan array R').comparisons)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hb : t.band.val < X.binLimit) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (X.plan array R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (X.transitionFun array t ((X.plan array R').truncation t ht).terms) ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  by_cases hν : 0 ≤ X.charge t.prefixValues
  · by_cases hmem : X.charge t.prefixValues ∈ X.chargeSet
    · obtain ⟨H_germ, hH_germ, hP_germ⟩ :=
        X.laterTransition_germ_ready array harray R' T E' t ht hpres hrooms hj hb hν
      obtain ⟨K_same, H_same, hK_same0, hH_same, hP_same⟩ :=
        X.sameStage_jets array R' T E' t ht hrooms hj hb hν hmem
      obtain ⟨K_cross, H_cross, hK_cross0, hH_cross, hP_cross⟩ :=
        X.stageDiff_jets array R' T E' t ht hrooms hj hb hν
      let K_tot : ℝ := 3 * (K_same + K_cross)
      let H_tot : RateThreshold m :=
        ⟨(H_germ.comparisons ++ H_same.comparisons) ++ H_cross.comparisons⟩
      have hH_tot : ∀ e ∈ H_tot.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1 := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · exact hH_germ e he
          · exact hH_same e he
        · exact hH_cross e he
      refine ⟨K_tot, H_tot, hH_tot, ?_⟩
      intro K_new H_new hK_new hcomp i word' hword z hz hready
      have hR_germ : H_germ.Ready (T.test i).path z.re := fun e he =>
        hready e (hcomp e (List.mem_append_left _ (List.mem_append_left _ he)))
      have hR_same : H_same.Ready (T.test i).path z.re := fun e he =>
        hready e (hcomp e (List.mem_append_left _ (List.mem_append_right _ he)))
      have hR_cross : H_cross.Ready (T.test i).path z.re := fun e he =>
        hready e (hcomp e (List.mem_append_right _ he))
      obtain ⟨U, hU_open, hx₀_U, Q, hQ_card, hQ_mem, hU_eq⟩ := hP_germ i z hz hR_germ
      let x₀ : ComplexSpace (n + k) := (T.test i).input z
      let Rej : ℝ := (((T.test i).geometry.determination t.sign t.band).scale t.band z).re
      let F_same : ℤ → ComplexSpace (n + k) → ℂ := fun q x =>
        (X.weight q x : ℂ) * X.sameStageRem array R' t ht hν q x
      let F_cross : ℤ → ComplexSpace (n + k) → ℂ := fun q x =>
        (X.weight q x : ℂ) * X.stageDiff array R' t ht hν q x
      let F_tot : ℤ → ComplexSpace (n + k) → ℂ := fun q x => F_same q x + F_cross q x
      have hq_tot : ∀ q ∈ Q,
          (∃ V : Set (ComplexSpace (n + k)), IsOpen V ∧ x₀ ∈ V ∧
            ContDiffOn ℝ (⊤ : ℕ∞) (F_tot q) V) ∧
          ‖complexIndependentJet word' (F_tot q) x₀‖ ≤
            (K_same + K_cross) * Real.exp (-t.budget * Rej) := by
        intro q hq
        obtain ⟨⟨V_s, hVs_open, hx₀_Vs, hVs_smooth⟩, hjet_s⟩ :=
          hP_same i word' hword z hz hR_same q (hQ_mem q hq)
        obtain ⟨⟨V_c, hVc_open, hx₀_Vc, hVc_smooth⟩, hjet_c⟩ :=
          hP_cross i word' hword z hz hR_cross q (hQ_mem q hq)
        let V_q : Set (ComplexSpace (n + k)) := V_s ∩ V_c
        have hVq_open : IsOpen V_q := hVs_open.inter hVc_open
        have hx₀_Vq : x₀ ∈ V_q := ⟨hx₀_Vs, hx₀_Vc⟩
        have hFs : ContDiffOn ℝ (⊤ : ℕ∞) (F_same q) V_q := hVs_smooth.mono Set.inter_subset_left
        have hFc : ContDiffOn ℝ (⊤ : ℕ∞) (F_cross q) V_q := hVc_smooth.mono Set.inter_subset_right
        refine ⟨⟨V_q, hVq_open, hx₀_Vq, hFs.add hFc⟩, ?_⟩
        have hjet_add := laterJet_add hVq_open hFs hFc word' hx₀_Vq
        change complexIndependentJet word' (F_tot q) x₀ =
          complexIndependentJet word' (F_same q) x₀ +
            complexIndependentJet word' (F_cross q) x₀ at hjet_add
        rw [hjet_add]
        calc ‖complexIndependentJet word' (F_same q) x₀ +
                complexIndependentJet word' (F_cross q) x₀‖
            ≤ ‖complexIndependentJet word' (F_same q) x₀‖ +
                ‖complexIndependentJet word' (F_cross q) x₀‖ := norm_add_le _ _
          _ ≤ K_same * Real.exp (-t.budget * Rej) +
                K_cross * Real.exp (-t.budget * Rej) := add_le_add hjet_s hjet_c
          _ = (K_same + K_cross) * Real.exp (-t.budget * Rej) := by ring
      have hWQ : ∃ W_Q : Set (ComplexSpace (n + k)), IsOpen W_Q ∧ x₀ ∈ W_Q ∧
          ∀ q ∈ Q, ContDiffOn ℝ (⊤ : ℕ∞) (F_tot q) W_Q := by
        have h_ind : ∀ (S : Finset ℤ), (∀ q ∈ S, ∃ V : Set (ComplexSpace (n + k)),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiffOn ℝ (⊤ : ℕ∞) (F_tot q) V) →
            ∃ W_S : Set (ComplexSpace (n + k)), IsOpen W_S ∧ x₀ ∈ W_S ∧
              ∀ q ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (F_tot q) W_S := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _
            exact ⟨Set.univ, isOpen_univ, Set.mem_univ x₀,
              fun q hq => False.elim (Finset.notMem_empty q hq)⟩
          | insert a S ha ih =>
            intro hS
            obtain ⟨V_a, hVa_open, hx₀_Va, hVa_smooth⟩ := hS a (Finset.mem_insert_self a S)
            obtain ⟨W_S, hWS_open, hx₀_WS, hWS_smooth⟩ :=
              ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
            refine ⟨V_a ∩ W_S, hVa_open.inter hWS_open, ⟨hx₀_Va, hx₀_WS⟩, ?_⟩
            intro q hq
            rcases Finset.mem_insert.mp hq with rfl | hq
            · exact hVa_smooth.mono Set.inter_subset_left
            · exact (hWS_smooth q hq).mono Set.inter_subset_right
        exact h_ind Q (fun q hq => (hq_tot q hq).1)
      obtain ⟨W_Q, hWQ_open, hx₀_WQ, hWQ_smooth⟩ := hWQ
      let W_open : Set (ComplexSpace (n + k)) := U ∩ W_Q
      have hW_open : IsOpen W_open := hU_open.inter hWQ_open
      have hx₀_W : x₀ ∈ W_open := ⟨hx₀_U, hx₀_WQ⟩
      have hEq_W : Set.EqOn (X.transitionFun array t ((X.plan array R').truncation t ht).terms)
          (fun x => ∑ q ∈ Q, F_tot q x) W_open := by
        intro x hx
        rw [hU_eq hx.1]
        refine Finset.sum_congr rfl fun q _ => ?_
        dsimp only [F_tot, F_same, F_cross]
        exact mul_add _ _ _
      have hjet_eq := laterJet_eqOn hW_open hEq_W word' hx₀_W
      have hjet_sum := laterJet_finset_sum hW_open Q F_tot
        (fun q hq => (hWQ_smooth q hq).mono Set.inter_subset_right) word' hx₀_W
      calc ‖complexIndependentJet word'
              (X.transitionFun array t ((X.plan array R').truncation t ht).terms) x₀‖
          = ‖∑ q ∈ Q, complexIndependentJet word' (F_tot q) x₀‖ := by
              rw [hjet_eq, hjet_sum]
        _ ≤ ∑ q ∈ Q, ‖complexIndependentJet word' (F_tot q) x₀‖ := norm_sum_le _ _
        _ ≤ ∑ _q ∈ Q, (K_same + K_cross) * Real.exp (-t.budget * Rej) :=
              Finset.sum_le_sum fun q hq => (hq_tot q hq).2
        _ = (Q.card : ℝ) * ((K_same + K_cross) * Real.exp (-t.budget * Rej)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * ((K_same + K_cross) * Real.exp (-t.budget * Rej)) := by
              refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (add_nonneg hK_same0 hK_cross0) (Real.exp_pos _).le)
              exact_mod_cast hQ_card
        _ = K_tot * Real.exp (-t.budget * Rej) := by dsimp [K_tot]; ring
        _ ≤ K_new * Real.exp (-t.budget * Rej) :=
              mul_le_mul_of_nonneg_right hK_new (Real.exp_pos _).le
    · exact laterW_eventually_of_zero X array R' T t ht
        (funext fun x => laterW_transitionFun_of_outside X array t
          ((X.plan array R').truncation t ht).terms hpres hj hν hmem hb harray x)
  · exact laterW_eventually_of_zero X array R' T t ht
      (funext fun x => laterW_transitionFun_of_neg X array t
        ((X.plan array R').truncation t ht).terms hpres hj hν harray x)

end Hilbert16.MixedLayers
