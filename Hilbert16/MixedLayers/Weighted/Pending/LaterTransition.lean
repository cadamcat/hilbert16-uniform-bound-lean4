import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinJetSideWeight
import Hilbert16.MixedLayers.Weighted.Pending.BinSideWeight
import Hilbert16.MixedLayers.Weighted.Pending.BinTransitionRegularChosen
import Hilbert16.MixedLayers.Weighted.Pending.ExtractTransitionRooms
import Hilbert16.MixedLayers.Weighted.Pending.FarBins
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.LocalIdentity
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.SameStage
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.StageCross
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.MixedLayers.Weighted.Pending.PlanChartControlled
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Pending.LeafComponentRoom
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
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

/-- Independent jets are local: functions that agree on an open set have equal jets on that set. -/
private theorem laterW_complexIndependentJet_eqOn {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hfg : Set.EqOn f g U) :
    ∀ wd : List (ComplexDerivativeSlot d), ∀ y ∈ U,
      complexIndependentJet wd f y = complexIndependentJet wd g y := by
  intro wd
  induction wd with
  | nil =>
    intro y hy
    exact hfg hy
  | cons slot rest ih =>
    intro y hy
    obtain ⟨j, im⟩ := slot
    have hev : complexIndependentJet rest f =ᶠ[nhds y] complexIndependentJet rest g :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => ih z hz
    simp only [complexIndependentJet]
    rw [hev.fderiv_eq]

/-- The ordinary projection is 1-Lipschitz. -/
private theorem laterW_norm_ordinary_sub_le {n k : ℕ} (x y : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart x - complexOrdinaryPart y‖ ≤ ‖x - y‖ := by
  have hsub : complexOrdinaryPart x - complexOrdinaryPart y = complexOrdinaryPart (x - y) := by
    funext j
    simp [complexOrdinaryPart]
  rw [hsub]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  simpa [complexOrdinaryPart] using norm_le_pi_norm (x - y) (Fin.castAdd k j)


/-- `exp (A + c L)` is absorbed by `exp (δ G)` once `G` dominates `exp L / (P L^{s+1})`. -/
private theorem laterW_exists_exp_over_buffer (A c P δ : ℝ) (hP : 0 < P) (hδ : 0 < δ) :
    ∃ T₀ K₀ : ℝ, 1 ≤ T₀ ∧ 0 ≤ K₀ ∧ ∀ L G s : ℝ, T₀ ≤ L → 0 ≤ s → s ≤ 4 →
      Real.exp L / (P * Real.rpow L (s + 1)) ≤ G →
        Real.exp (A + c * L) ≤ K₀ * Real.exp (δ * G) := by
  refine ⟨max 1 ((|A| + |c|) * P * (Nat.factorial 7 : ℝ) / δ), 1, le_max_left _ _,
      by positivity, ?_⟩
  intro L G s hL _hs0 hs hG
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hLP : (|A| + |c|) * P * (Nat.factorial 7 : ℝ) / δ ≤ L :=
    le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  have hF : (0 : ℝ) < (Nat.factorial 7 : ℝ) := by exact_mod_cast Nat.factorial_pos 7
  have hfac : (|A| + |c|) * P * (Nat.factorial 7 : ℝ) ≤ δ * L := by
    have hfac' := (div_le_iff₀ hδ).mp hLP
    rw [mul_comm L δ] at hfac'
    exact hfac'
  have hpow : L ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp L hL0.le 7
  have hpoly : (|A| + |c|) * P * L ^ 6 ≤ δ * Real.exp L := by
    have hsplit : (|A| + |c|) * P * L ^ 6 =
        ((|A| + |c|) * P * (Nat.factorial 7 : ℝ)) * (L ^ 6 / (Nat.factorial 7 : ℝ)) := by
      field_simp [hF.ne']
    calc (|A| + |c|) * P * L ^ 6
        = ((|A| + |c|) * P * (Nat.factorial 7 : ℝ)) * (L ^ 6 / (Nat.factorial 7 : ℝ)) := hsplit
      _ ≤ (δ * L) * (L ^ 6 / (Nat.factorial 7 : ℝ)) :=
          mul_le_mul_of_nonneg_right hfac (div_nonneg (pow_nonneg hL0.le 6) hF.le)
      _ = δ * (L ^ 7 / (Nat.factorial 7 : ℝ)) := by ring
      _ ≤ δ * Real.exp L := mul_le_mul_of_nonneg_left hpow hδ.le
  have hr : Real.rpow L (s + 1) ≤ L ^ 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (show s + 1 ≤ (5 : ℝ) by linarith)
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hQ : 0 < Real.rpow L (s + 1) := Real.rpow_pos_of_pos hL0 _
  have hPQ : 0 < P * Real.rpow L (s + 1) := mul_pos hP hQ
  have hP5 : 0 < P * L ^ 5 := mul_pos hP (pow_pos hL0 5)
  have hden : P * Real.rpow L (s + 1) ≤ P * L ^ 5 :=
    mul_le_mul_of_nonneg_left hr hP.le
  have hdiv : Real.exp L / (P * L ^ 5) ≤ Real.exp L / (P * Real.rpow L (s + 1)) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hPQ hden
  have hG' : Real.exp L / (P * L ^ 5) ≤ G := hdiv.trans hG
  have hAL : A + c * L ≤ (|A| + |c|) * L := by
    have hA : A ≤ |A| * L :=
      le_trans (le_abs_self A) (le_mul_of_one_le_right (abs_nonneg A) hL1)
    have hc : c * L ≤ |c| * L := mul_le_mul_of_nonneg_right (le_abs_self c) hL0.le
    linarith
  have hlin : (|A| + |c|) * L ≤ δ * (Real.exp L / (P * L ^ 5)) := by
    have hrewδ : δ * (Real.exp L / (P * L ^ 5)) = δ * Real.exp L / (P * L ^ 5) := by ring
    rw [hrewδ, le_div_iff₀ hP5]
    have hrew : (|A| + |c|) * L * (P * L ^ 5) = (|A| + |c|) * P * L ^ 6 := by ring
    rw [hrew]
    exact hpoly
  have hAG : A + c * L ≤ δ * G := by
    calc A + c * L ≤ (|A| + |c|) * L := hAL
      _ ≤ δ * (Real.exp L / (P * L ^ 5)) := hlin
      _ ≤ δ * G := mul_le_mul_of_nonneg_left hG' hδ.le
  calc Real.exp (A + c * L) ≤ Real.exp (δ * G) := Real.exp_le_exp.mpr hAG
    _ = 1 * Real.exp (δ * G) := by ring

/-- A shifted weight `max (1, C exp (θ Re))` is at most `max (1, C) exp (θ Re)` when `θ Re ≥ 0`. -/
private theorem laterW_shift_weight_le (C θ Re : ℝ) (hθ : 0 ≤ θ * Re) :
    max 1 (C * Real.exp (θ * Re)) ≤ max 1 C * Real.exp (θ * Re) := by
  have hexp : 1 ≤ Real.exp (θ * Re) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hθ
  refine max_le ?_ ?_
  · exact le_trans hexp (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- `(max (1, C exp (θ Re)) / ρ) ^ Nw` loses at most `exp (θ Nw Re)`. -/
private theorem laterW_shift_power_le (C θ Re ρ : ℝ) (Nw : ℕ) (hρ : 0 < ρ) (hθ : 0 ≤ θ * Re) :
    (max 1 (C * Real.exp (θ * Re)) / ρ) ^ Nw ≤
      (max 1 C / ρ) ^ Nw * Real.exp (θ * (Nw : ℝ) * Re) := by
  have hbase : max 1 (C * Real.exp (θ * Re)) / ρ ≤
      (max 1 C / ρ) * Real.exp (θ * Re) := by
    have hdiv : (max 1 C * Real.exp (θ * Re)) / ρ =
        (max 1 C / ρ) * Real.exp (θ * Re) := by ring
    rw [← hdiv]
    exact div_le_div_of_nonneg_right (laterW_shift_weight_le C θ Re hθ) hρ.le
  have hnonneg : 0 ≤ max 1 (C * Real.exp (θ * Re)) / ρ :=
    div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)) hρ.le
  have hpow := pow_le_pow_left₀ hnonneg hbase Nw
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  have hcoeff : (↑Nw * (θ * Re)) = θ * (Nw : ℝ) * Re := by ring
  rw [hcoeff] at hpow
  exact hpow

/-- Once the real part dominates `exp L`, the Cauchy prefactor and the quarter from the shifted
weight leave a full budget of decay. -/
private theorem laterW_budget_majorant (B cut θNw ε Re A c L Kabs Cpre : ℝ)
    (hcut : cut = max 0 B + 1) (hθ : θNw ≤ 1 / 4) (hRe : 0 ≤ Re)
    (hK : 0 ≤ Kabs) (hC : 0 ≤ Cpre)
    (habs : Real.exp (A + c * L) ≤ Kabs * Real.exp ((3 / 4) * Re)) :
    Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) * Real.exp (A + c * L) ≤
      Kabs * Cpre * Real.exp (cut * ε) * Real.exp (-B * Re) := by
  have hcut1 : cut - 1 = max 0 B := by rw [hcut]; ring
  have hBRe : B * Re ≤ (cut - 1) * Re := by
    rw [hcut1]
    exact mul_le_mul_of_nonneg_right (le_max_right 0 B) hRe
  have hθRe : θNw * Re ≤ (1 / 4) * Re := mul_le_mul_of_nonneg_right hθ hRe
  have hleft : 0 ≤ Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) := by
    positivity
  have hstep : Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) * Real.exp (A + c * L) ≤
      Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) *
        (Kabs * Real.exp ((3 / 4) * Re)) :=
    mul_le_mul_of_nonneg_left habs hleft
  have hform : Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) *
      (Kabs * Real.exp ((3 / 4) * Re)) =
      Kabs * Cpre * Real.exp (θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re) := by
    calc Cpre * Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) *
          (Kabs * Real.exp ((3 / 4) * Re))
        = Kabs * Cpre * (Real.exp (θNw * Re) * Real.exp (-cut * (Re - ε)) *
            Real.exp ((3 / 4) * Re)) := by ring
      _ = Kabs * Cpre * Real.exp (θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re) := by
          rw [← Real.exp_add, ← Real.exp_add]
  have hexp : θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re ≤ cut * ε - B * Re := by
    have hlin : θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re ≤
        (1 / 4) * Re + (-cut * (Re - ε)) + (3 / 4) * Re := by linarith
    have hrest : (1 / 4) * Re + (-cut * (Re - ε)) + (3 / 4) * Re =
        cut * ε - (cut - 1) * Re := by ring
    linarith [hBRe]
  have htail : Kabs * Cpre * Real.exp (θNw * Re + (-cut * (Re - ε)) + (3 / 4) * Re) ≤
      Kabs * Cpre * Real.exp (cut * ε - B * Re) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (mul_nonneg hK hC)
  have hsplit : Kabs * Cpre * Real.exp (cut * ε - B * Re) =
      Kabs * Cpre * Real.exp (cut * ε) * Real.exp (-B * Re) := by
    rw [show cut * ε - B * Re = cut * ε + (-B * Re) by ring, Real.exp_add]
    ring
  exact hstep.trans ((le_of_eq hform).trans (htail.trans (le_of_eq hsplit)))


/-- Coordinate exponents add. -/
private theorem laterW_exponentOfCoordinates_add (q : ℕ) (x y : Space q) :
    exponentOfCoordinates q (x + y) =
      exponentOfCoordinates q x + exponentOfCoordinates q y := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change toLex ((x + y) 0, exponentOfCoordinates q (Fin.tail (x + y))) =
      toLex (x 0, exponentOfCoordinates q (Fin.tail x)) +
        toLex (y 0, exponentOfCoordinates q (Fin.tail y))
    rw [show Fin.tail (x + y) = Fin.tail x + Fin.tail y by rfl, ih]
    simp only [Pi.add_apply]
    rw [← Prod.mk_add_mk]
    exact toLex_add _ _

/-- Coordinate exponents commute with natural scaling. -/
private theorem laterW_exponentOfCoordinates_nsmul (q c : ℕ) (x : Space q) :
    exponentOfCoordinates q (c • x) = c • exponentOfCoordinates q x := by
  induction c with
  | zero => simp [exponentOfCoordinates_zero]
  | succ c ih =>
    rw [succ_nsmul, laterW_exponentOfCoordinates_add, ih, succ_nsmul]

/-- Coordinate exponents commute with finite sums. -/
private theorem laterW_exponentOfCoordinates_sum {ι : Type*} (q : ℕ) (s : Finset ι)
    (f : ι → Space q) :
    exponentOfCoordinates q (∑ i ∈ s, f i) = ∑ i ∈ s, exponentOfCoordinates q (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [exponentOfCoordinates_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, laterW_exponentOfCoordinates_add, ih]

/-- A negative leading coordinate, after a string of zeros, is lexicographically negative. -/
private theorem laterW_exponent_neg_of_leading {q : ℕ} {ν : Space q} {j : Fin q}
    (hν : ν j < 0) (hzero : ∀ l, l < j → ν l = 0) :
    exponentOfCoordinates q ν < 0 := by
  induction q with
  | zero => exact Fin.elim0 j
  | succ q ih =>
    rw [← exponentOfCoordinates_zero (q + 1)]
    change toLex (ν 0, exponentOfCoordinates q (Fin.tail ν)) <
      toLex (0, exponentOfCoordinates q 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hν)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      have hhead : ν 0 = 0 := hzero 0 (by simpa using hjpos)
      let j' : Fin q := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        apply Fin.ext
        dsimp [j']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simpa [hhead]
      · rw [exponentOfCoordinates_zero q]
        exact ih (j := j') (by simpa only [Fin.tail, hj'] using hν) (by
          intro l hl
          apply hzero l.succ
          rw [← hj']
          exact Fin.succ_lt_succ_iff.mpr hl)

/-- The first index is the witness found by `Nat.find`. -/
private theorem laterW_flagFirstIndex_eq_find {q : ℕ} {ν : Space q}
    (h : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

/-- Coordinates before the first index vanish. -/
private theorem laterW_flagFirstIndex_zero_before {q : ℕ} {ν : Space q} {l : ℕ}
    (hl : l < q) (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < q, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [laterW_flagFirstIndex_eq_find hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

/-- The first nonzero coordinate of a lexicographically positive exponent is positive. -/
private theorem laterW_flagFirstIndex_pos {q : ℕ} {ν : Space q}
    (hpos : 0 < exponentOfCoordinates q ν) {hf : flagFirstIndex ν < q} :
    0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hex : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    have hzero : ν = 0 := funext fun l => h l.val l.isLt
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hne : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
    have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin q) = ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := by
      apply Fin.ext
      exact laterW_flagFirstIndex_eq_find hex
    intro hz
    exact (Nat.find_spec hex).2 (by rwa [hidx] at hz)
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hpos'
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin q) → ν l = 0 := by
      intro l hl
      exact laterW_flagFirstIndex_zero_before l.isLt hl
    exact False.elim ((not_lt_of_ge hpos.le) (laterW_exponent_neg_of_leading hneg hbefore))
  · exact False.elim (hne heq)
  · exact hpos'


/-- A polynomial denominator loses to the exponential: `exp L / (1 + L) ^ p` exceeds any fixed real. -/
private theorem laterW_exists_exp_div_pow (p : ℕ) (M : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ L : ℝ, T ≤ L → M ≤ Real.exp L / (1 + L) ^ p := by
  refine ⟨max 1 ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p * max M 1), le_max_left _ _, ?_⟩
  intro L hL
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hfact : (0 : ℝ) < (Nat.factorial (p + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p + 1)
  have htwo : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hden : 0 < (Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p := mul_pos hfact htwo
  have hbound : (Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p * max M 1 ≤ L :=
    le_trans (le_max_right _ _) hL
  have h1L : 1 + L ≤ 2 * L := by linarith
  have hpow : (1 + L) ^ p ≤ (2 * L) ^ p :=
    pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + L) h1L p
  have hsplit : (2 * L) ^ p = (2 : ℝ) ^ p * L ^ p := by rw [mul_pow]
  have hden1 : 0 < (1 + L) ^ p := pow_pos (by linarith) p
  have hden2 : 0 < (2 : ℝ) ^ p * L ^ p := mul_pos htwo (pow_pos hL0 p)
  have hcmp : (1 + L) ^ p ≤ (2 : ℝ) ^ p * L ^ p := by
    rw [← hsplit]
    exact hpow
  have hseries : L ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp L hL0.le (p + 1)
  have hstep1 : Real.exp L / ((2 : ℝ) ^ p * L ^ p) ≤ Real.exp L / (1 + L) ^ p :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hden1 hcmp
  have hstep2 : (L ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) / ((2 : ℝ) ^ p * L ^ p) ≤
      Real.exp L / ((2 : ℝ) ^ p * L ^ p) :=
    div_le_div_of_nonneg_right hseries (le_of_lt hden2)
  have hrew : (L ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) / ((2 : ℝ) ^ p * L ^ p) =
      L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) := by
    have hLp : L ^ p ≠ 0 := (pow_pos hL0 p).ne'
    rw [div_div, pow_succ, mul_comm (L ^ p) L]
    have hassoc : (Nat.factorial (p + 1) : ℝ) * ((2 : ℝ) ^ p * L ^ p) =
        ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) * L ^ p := by ring
    rw [hassoc, mul_div_mul_right _ _ hLp]
  have hquot : L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) ≤
      Real.exp L / (1 + L) ^ p :=
    (hrew ▸ hstep2).trans hstep1
  have hM1 : max M 1 ≤ L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) := by
    rw [le_div_iff₀ hden]
    have hord : max M 1 * ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) =
        (Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p * max M 1 := by ring
    rw [hord]
    exact hbound
  calc M ≤ max M 1 := le_max_left _ _
    _ ≤ L / ((Nat.factorial (p + 1) : ℝ) * (2 : ℝ) ^ p) := hM1
    _ ≤ Real.exp L / (1 + L) ^ p := hquot

/-- The modulus of a real multiple of one scale is the exponential of the negative real part. -/
private theorem laterW_exp_neg_mul_norm (a : ℝ) (z : ℂ) :
    ‖Complex.exp (-(a : ℂ) * z)‖ = Real.exp (-a * z.re) := by
  rw [Complex.norm_exp]
  congr 1
  rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The real part of a real linear combination of complex scales. -/
private theorem laterW_sum_re (ν : Fin m → ℝ) (Z : Fin m → ℂ) :
    (∑ l : Fin m, (ν l : ℂ) * Z l).re = ∑ l : Fin m, ν l * (Z l).re := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  simp


/-- `Kf exp(-logTerm) ≤ ρ/4` for the logarithm that clears a factor bound `Kf`. -/
private theorem laterW_logTerm_small (Kf ρ logTerm : ℝ) (hρ : 0 < ρ) (hKf : 0 ≤ Kf)
    (hlog : logTerm = if Kf = 0 then 0 else max 0 (Real.log (4 * Kf / ρ))) :
    Kf * Real.exp (-logTerm) ≤ ρ / 4 := by
  rw [hlog]
  by_cases h0 : Kf = 0
  · rw [if_pos h0, h0, neg_zero, Real.exp_zero, mul_one]
    exact div_nonneg hρ.le (by norm_num : (0 : ℝ) ≤ 4)
  · have hpos : 0 < Kf := lt_of_le_of_ne hKf (Ne.symm h0)
    have harg : 0 < 4 * Kf / ρ := by positivity
    rw [if_neg h0]
    by_cases hlg : Real.log (4 * Kf / ρ) ≤ 0
    · rw [max_eq_left hlg, neg_zero, Real.exp_zero, mul_one]
      have hle : 4 * Kf / ρ ≤ 1 := by
        rw [← Real.exp_log harg, ← Real.exp_zero]
        exact (Real.exp_le_exp).mpr hlg
      have h4 : Kf * 4 ≤ ρ := by
        rw [mul_comm]
        exact (div_le_one hρ).mp hle
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr h4
    · have hlg0 : 0 ≤ Real.log (4 * Kf / ρ) := le_of_lt (lt_of_not_ge hlg)
      rw [max_eq_right hlg0, Real.exp_neg, Real.exp_log harg, inv_div]
      have hKfne : (4 : ℝ) * Kf ≠ 0 := by positivity
      field_simp
      exact le_rfl

/-- A lexicographically positive exponent has its first nonzero coordinate before the last node. -/
private theorem laterW_flagFirstIndex_lt {q : ℕ} {ν : Space q}
    (hpos : 0 < exponentOfCoordinates q ν) : flagFirstIndex ν < q := by
  classical
  by_cases hex : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0
  · rw [laterW_flagFirstIndex_eq_find hex]
    exact (Nat.find_spec hex).1
  · have hzero : ν = 0 := by
      funext l
      by_contra hne
      exact hex ⟨l.val, l.isLt, hne⟩
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl _ hpos).elim

/-- The absolute value of a real zero is zero. -/
private theorem laterW_abs_eq_zero {a : ℝ} (h : a = 0) : |a| = 0 := by
  simp [h]

/-- A zero real factor kills a product. -/
private theorem laterW_mul_eq_zero_left {a b : ℝ} (h : a = 0) : a * b = 0 := by
  simp [h]


/-- The tail mass after the first index is the first coordinate times the ratio sum. -/
private theorem laterW_tail_abs (ν : Space m) (hpos : 0 < exponentOfCoordinates m ν) :
    ∑ l ∈ (Finset.univ : Finset (Fin m)).filter (fun l => flagFirstIndex ν < l.val), |ν l| =
      ν ⟨flagFirstIndex ν, laterW_flagFirstIndex_lt hpos⟩ *
        ∑ l : Fin m, |if l = (⟨flagFirstIndex ν, laterW_flagFirstIndex_lt hpos⟩ : Fin m) then 0
          else ν l / ν ⟨flagFirstIndex ν, laterW_flagFirstIndex_lt hpos⟩| := by
  classical
  set hlt := laterW_flagFirstIndex_lt hpos
  set f : Fin m := ⟨flagFirstIndex ν, hlt⟩
  have hc : 0 < ν f := laterW_flagFirstIndex_pos hpos
  have hbefore : ∀ l : Fin m, l.val < f.val → ν l = (0 : ℝ) := by
    intro l hl
    exact laterW_flagFirstIndex_zero_before l.isLt (by simpa [f] using hl)
  have hsum : (∑ l : Fin m, |if l = f then 0 else ν l / ν f|) =
      ∑ l ∈ Finset.univ.erase f, |ν l| / ν f := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun l => |if l = f then (0 : ℝ) else ν l / ν f|) (Finset.mem_univ f)]
    have hself : |if f = f then (0 : ℝ) else ν f / ν f| = 0 := by simp
    rw [hself, zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hne : l ≠ f := (Finset.mem_erase.mp hl).1
    have hif : (if l = f then (0 : ℝ) else ν l / ν f) = ν l / ν f := by simp [hne]
    rw [hif, abs_div, abs_of_pos hc]
  have hmul : ν f * ∑ l : Fin m, |if l = f then 0 else ν l / ν f| =
      ∑ l ∈ Finset.univ.erase f, |ν l| := by
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    field_simp [hc.ne']
  have hsub : (Finset.univ.filter (fun l : Fin m => f.val < l.val)) ⊆ Finset.univ.erase f := by
    intro l hl
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ l⟩
    intro heq
    have hlt := (Finset.mem_filter.mp hl).2
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hrest : ∑ l ∈ Finset.univ.erase f \ Finset.univ.filter (fun l : Fin m => f.val < l.val),
      |ν l| = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl1 := (Finset.mem_sdiff.mp hl).1
    have hl2 := (Finset.mem_sdiff.mp hl).2
    have hne : l ≠ f := (Finset.mem_erase.mp hl1).1
    have hnot : ¬ f.val < l.val := by
      intro hlt
      exact hl2 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩)
    have hlt : l.val < f.val := by
      have hle : l.val ≤ f.val := le_of_not_gt hnot
      have hneq : l.val ≠ f.val := fun h => hne (Fin.ext h)
      omega
    have hv : ν l = (0 : ℝ) := hbefore l hlt
    simp only [hv, abs_zero]
  have hdecomp := Finset.sum_sdiff (f := fun l => |ν l|) hsub
  have htail : ∑ l ∈ Finset.univ.erase f, |ν l| =
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), |ν l| := by
    rw [← hdecomp, hrest, zero_add]
  rw [show (Finset.univ.filter (fun l : Fin m => flagFirstIndex ν < l.val)) =
      Finset.univ.filter (fun l : Fin m => f.val < l.val) from rfl, ← htail, ← hmul]

/-- The Cauchy prefactor of a motion ball of radius `ε (C exp(L+1))^{-(m+1)}` is `exp(A + c L)`. -/
private theorem laterW_cauchy_exp (N : ℕ) (ε C L : ℝ) (hε : 0 < ε) (hC : 1 ≤ C) :
    (((N : ℝ) + 1) / (ε / (C * Real.exp (L + 1)) ^ (m + 1))) ^ N =
      Real.exp ((N : ℝ) * Real.log ((N : ℝ) + 1) - (N : ℝ) * Real.log ε +
        (N : ℝ) * ((m : ℝ) + 1) * (Real.log C + 1) + (N : ℝ) * ((m : ℝ) + 1) * L) := by
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hexp : 0 < C * Real.exp (L + 1) := mul_pos hCpos (Real.exp_pos _)
  have hden : 0 < (C * Real.exp (L + 1)) ^ (m + 1) := pow_pos hexp _
  have hR : 0 < ε / (C * Real.exp (L + 1)) ^ (m + 1) := div_pos hε hden
  have hbase : 0 < ((N : ℝ) + 1) / (ε / (C * Real.exp (L + 1)) ^ (m + 1)) :=
    div_pos (by positivity) hR
  rw [← Real.exp_log hbase, ← Real.exp_nat_mul]
  congr 1
  rw [Real.log_div (by positivity) hR.ne', Real.log_div hε.ne' hden.ne', Real.log_pow,
    Real.log_mul hCpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  push_cast
  ring

/-- A positive exponent sum splits into the first coordinate and the strict tail. -/
private theorem laterW_sum_from_first (ν : Space m) (hpos : 0 < exponentOfCoordinates m ν)
    (Z : Fin m → ℝ) :
    ∑ l : Fin m, ν l * Z l =
      ν ⟨flagFirstIndex ν, laterW_flagFirstIndex_lt hpos⟩ *
          Z ⟨flagFirstIndex ν, laterW_flagFirstIndex_lt hpos⟩ +
        ∑ l ∈ (Finset.univ : Finset (Fin m)).filter (fun l => flagFirstIndex ν < l.val),
          ν l * Z l := by
  classical
  set hlt := laterW_flagFirstIndex_lt hpos
  set f : Fin m := ⟨flagFirstIndex ν, hlt⟩
  have hbefore : ∀ l : Fin m, l.val < f.val → ν l = (0 : ℝ) := by
    intro l hl
    exact laterW_flagFirstIndex_zero_before l.isLt (by simpa [f] using hl)
  rw [← Finset.add_sum_erase Finset.univ (fun l => ν l * Z l) (Finset.mem_univ f)]
  have hsub : (Finset.univ.filter (fun l : Fin m => f.val < l.val)) ⊆ Finset.univ.erase f := by
    intro l hl
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ l⟩
    intro heq
    have hlt2 := (Finset.mem_filter.mp hl).2
    rw [heq] at hlt2
    exact lt_irrefl _ hlt2
  have hrest : ∑ l ∈ Finset.univ.erase f \
      Finset.univ.filter (fun l : Fin m => f.val < l.val), ν l * Z l = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl1 := (Finset.mem_sdiff.mp hl).1
    have hl2 := (Finset.mem_sdiff.mp hl).2
    have hne : l ≠ f := (Finset.mem_erase.mp hl1).1
    have hnot : ¬ f.val < l.val := by
      intro hlt2
      exact hl2 (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt2⟩)
    have hlt2 : l.val < f.val := by
      have hle : l.val ≤ f.val := le_of_not_gt hnot
      have hneq : l.val ≠ f.val := fun h => hne (Fin.ext h)
      omega
    have hv : ν l = (0 : ℝ) := hbefore l hlt2
    simp only [hv, zero_mul]
  have hdecomp := Finset.sum_sdiff (f := fun l => ν l * Z l) hsub
  have htail : ∑ l ∈ Finset.univ.erase f, ν l * Z l =
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => f.val < l.val), ν l * Z l := by
    rw [← hdecomp, hrest, zero_add]
  rw [show (Finset.univ.filter (fun l : Fin m => flagFirstIndex ν < l.val)) =
      Finset.univ.filter (fun l : Fin m => f.val < l.val) from rfl, ← htail]

/-- Moving the scales from one band on changes a real exponent sum by at most the mass times `ρ`. -/
private theorem laterW_real_perturb (j : ℕ) (mass rho : ℝ) (ν : Fin m → ℝ)
    (Z0 Z1 : Fin m → ℂ) (hmass : ∑ l : Fin m, |ν l| ≤ mass) (hrho : 0 ≤ rho)
    (hzero : ∀ l : Fin m, l.val < j → ν l = 0)
    (hmove : ∀ l : Fin m, j ≤ l.val → ‖Z1 l - Z0 l‖ ≤ rho) :
    |∑ l : Fin m, ν l * ((Z1 l).re - (Z0 l).re)| ≤ mass * rho := by
  have habs : |∑ l : Fin m, ν l * ((Z1 l).re - (Z0 l).re)| ≤
      ∑ l : Fin m, |ν l * ((Z1 l).re - (Z0 l).re)| :=
    Finset.abs_sum_le_sum_abs _ _
  refine habs.trans ?_
  have hterm : ∀ l : Fin m, |ν l * ((Z1 l).re - (Z0 l).re)| ≤ |ν l| * rho := by
    intro l
    by_cases hl : j ≤ l.val
    · rw [abs_mul]
      have hre : |(Z1 l).re - (Z0 l).re| ≤ ‖Z1 l - Z0 l‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (Z1 l - Z0 l)
      exact mul_le_mul_of_nonneg_left (hre.trans (hmove l hl)) (abs_nonneg _)
    · have hlt : l.val < j := Nat.lt_of_not_ge hl
      simp only [hzero l hlt, abs_zero, zero_mul]
      exact le_rfl
  refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hmass hrho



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

/-- Below the bin limit, a child of a transition at a nonnegative charge with an absent label has zero raw value. -/
private theorem laterW_rawFun_child_bin_absent (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (c : ℝ)
    (habs : labelAbsent (X.jet array).tree t.sign (PacketLabel.child t.band t.prefixValues c)) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) = fun _ => 0 := by
  classical
  unfold MixedWeightedChart.rawFun
  have h0 : (PacketLabel.child t.band t.prefixValues c).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [PacketLabel.child] at hv
  rw [if_neg h0, if_pos habs]

/-- Below the bin limit, a child of a transition at a nonnegative charge with a present label has the weighted
value of its prefix at band `j + 1`. -/
private theorem laterW_rawFun_child_bin_present (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (t : TransitionRequest m) (hj : X.lead < t.band)
    (hb : t.band.val + 1 < X.binLimit) (c : ℝ) (hν : 0 ≤ X.charge (Fin.snoc t.prefixValues c))
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign (PacketLabel.child t.band t.prefixValues c)) :
    X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues c) =
      X.weightedValue _ hν (bandStage X.binNode (t.band.val + 1)) (t.band.val + 1)
        (le_of_lt (lt_of_lt_of_le hb X.binLimit_le)) (Fin.snoc t.prefixValues c) := by
  classical
  have hl : X.lead.val < t.band.val := Fin.lt_def.mp hj
  have hm : t.band.val + 1 < m := lt_of_lt_of_le hb X.binLimit_le
  have hlast' : (PacketLabel.child t.band t.prefixValues c).1 ≠ Fin.last m := by
    intro h
    have hv := congrArg Fin.val h
    simp [PacketLabel.child, Fin.val_last] at hv
    omega
  have h0 : (PacketLabel.child t.band t.prefixValues c).1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [PacketLabel.child] at hv
  have hle : ¬ ((PacketLabel.child t.band t.prefixValues c).1.val ≤ X.lead.val) := by
    simp [PacketLabel.child]
    omega
  have hb' : (PacketLabel.child t.band t.prefixValues c).1.val < X.binLimit := hb
  have hν' : 0 ≤ X.charge (PacketLabel.child t.band t.prefixValues c).2 := hν
  unfold MixedWeightedChart.rawFun
  rw [if_neg h0, if_neg hpres, dif_neg hlast', if_neg hle, dif_pos hν', if_pos hb']
  rfl

/-- Chart scales read only the background, so the restricted extension has the same scales. -/
private theorem laterW_flagScales_extension (X : MixedWeightedChart word A)
    (x : ComplexSpace (n + k)) (l : Fin m) :
    flagScales X.extension x l = flagScales X.baseExtension x l := rfl

/-- The chart restriction does not change the extraction. -/
private theorem laterW_extract_raw (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (p : ℤ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k)) :
    (X.rawPres ν hν s p).extract j hj α x = (X.pres ν hν s p).extract j hj α x := rfl

/-- A child coordinate that the tree records is not an absent label. -/
private theorem laterW_not_absent_child (T : PacketTree m n b) (sign : Bool) (j : Fin m)
    (α : Space j.val) (a : ℝ) (ha : a ∈ T.children sign j α) :
    ¬ labelAbsent T sign (PacketLabel.child j α a) := by
  intro habs
  rcases habs with ⟨i, hi, hmiss⟩
  have hlen : (PacketLabel.child j α a).1.val = j.val + 1 := by
    simp [PacketLabel.child]
  have hval : i.val = j.val := by
    have hi' : i.val + 1 = j.val + 1 := by
      rw [← hlen]
      exact hi
    omega
  have hcoord : (PacketLabel.child j α a).2 ⟨i.val, by omega⟩ = a := by
    have hidx : (⟨i.val, by omega⟩ : Fin (j.val + 1)) = Fin.last j.val := by
      apply Fin.ext
      rw [Fin.val_last]
      exact hval
    simp only [PacketLabel.child, hidx, Fin.snoc_last]
  have hprefix : (fun q : Fin i.val => (PacketLabel.child j α a).2 ⟨q.val, by omega⟩) =
      fun q : Fin i.val => α (Fin.cast hval q) := by
    funext q
    have hpi : (⟨q.val, by omega⟩ : Fin (j.val + 1)) =
        Fin.castSucc (Fin.cast hval q) := by
      apply Fin.ext
      simp [Fin.val_castSucc, Fin.val_cast]
    simp only [PacketLabel.child, hpi, Fin.snoc_castSucc]
  have hmiss' : a ∉ T.children sign i (fun q : Fin i.val => α (Fin.cast hval q)) := by
    intro hbad
    apply hmiss
    rw [hcoord, hprefix]
    exact hbad
  have htransport : a ∈ T.children sign i (fun q : Fin i.val => α (Fin.cast hval q)) := by
    have hmem : a ∈ T.children sign ⟨i.val, Eq.mp (congrArg (fun n => n < m) hval.symm) j.isLt⟩
        (hval.symm ▸ α) := by
      refine Eq.rec (motive := fun v hv => a ∈ T.children sign
          ⟨v, Eq.mp (congrArg (fun n => n < m) hv) j.isLt⟩ (hv ▸ α)) ha hval.symm
    have hidx : (⟨i.val, Eq.mp (congrArg (fun n => n < m) hval.symm) j.isLt⟩ : Fin m) = i :=
      Fin.ext rfl
    have hfun : hval.symm ▸ α = fun q : Fin i.val => α (Fin.cast hval q) := by
      funext q
      revert q
      refine Eq.rec (motive := fun v hv => ∀ q : Fin v,
          (hv ▸ α) q = α (Fin.cast hv.symm q)) ?_ hval.symm
      intro q
      simp [Fin.cast_eq_self]
    have hmemI : a ∈ T.children sign i
        (Eq.mp (congrArg (fun t : Fin m => Space t.val) hidx) (hval.symm ▸ α)) := by
      refine Eq.rec (motive := fun k hk => a ∈ T.children sign k
          (Eq.mp (congrArg (fun t : Fin m => Space t.val) hk) (hval.symm ▸ α))) hmem hidx
    have hcast : Eq.mp (congrArg (fun t : Fin m => Space t.val) hidx) (hval.symm ▸ α) =
        hval.symm ▸ α := by
      have hr : congrArg (fun t : Fin m => Space t.val) hidx =
          (rfl : Space i.val = Space i.val) := Subsingleton.elim _ _
      rw [hr]
      rfl
    rw [hcast, hfun] at hmemI
    exact hmemI
  exact hmiss' htransport

/-- A truncation term of a transition is a child that the tree records, hence not an absent label. -/
private theorem laterW_terms_children (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (a : ℝ) (ha : a ∈ ((X.plan array R').truncation t ht).terms) :
    ¬ labelAbsent (X.jet array).tree t.sign (PacketLabel.child t.band t.prefixValues a) := by
  have htrunc : (X.plan array R').truncation t ht =
      sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
        t.sign t.band t.prefixValues t.budget := by
    rfl
  have hex : a ∈ ((X.plan array R').truncation t ht).terms ↔
      a ∈ ((X.jet array).toCore X.nodes_pos).tree.children t.sign t.band t.prefixValues ∧
        a < max 0 t.budget + 1 := by
    rw [htrunc, PrefixTruncation.exact_terms]
    rfl
  exact laterW_not_absent_child _ t.sign t.band t.prefixValues a (hex.mp ha).1

/-- On an annulus of the bin modulus, a transition below the bin limit with the next band also below it is the
sum over the three bins meeting the annulus of the bin weight times the bin's extraction remainder. -/
private theorem laterW_transitionFun_local (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hν : 0 ≤ X.charge t.prefixValues) (hb : t.band.val + 1 < X.binLimit)
    (hcs : ∀ a : ℝ, 0 ≤ X.charge (Fin.snoc t.prefixValues a))
    {p : ℤ} {x : ComplexSpace (n + k)} (hx : x ∈ X.binAnnulus p) :
    X.transitionFun array t ((X.plan array R').truncation t ht).terms x =
      ∑ q ∈ ({p - 1, p, p + 1} : Finset ℤ), (X.weight q x : ℂ) *
        ((X.rawPres _ hν (bandStage X.binNode t.band.val) q).extract t.band.val t.band.isLt.le
            t.prefixValues x -
          ∑ a ∈ ((X.plan array R').truncation t ht).terms,
            Complex.exp (-(a : ℂ) * flagScales X.extension x t.band) *
              (X.rawPres _ (hcs a) (bandStage X.binNode (t.band.val + 1)) q).extract (t.band.val + 1)
                (le_of_lt (lt_of_lt_of_le hb X.binLimit_le)) (Fin.snoc t.prefixValues a) x) := by
  classical
  have hb0 : t.band.val < X.binLimit := lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_lt hb)
  have hchild : ∀ a ∈ ((X.plan array R').truncation t ht).terms,
      X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues a) x =
        ∑ q ∈ ({p - 1, p, p + 1} : Finset ℤ), (X.weight q x : ℂ) *
          (X.rawPres _ (hcs a) (bandStage X.binNode (t.band.val + 1)) q).extract (t.band.val + 1)
            (le_of_lt (lt_of_lt_of_le hb X.binLimit_le)) (Fin.snoc t.prefixValues a) x := by
    intro a ha
    rw [laterW_rawFun_child_bin_present X array t hj hb a (hcs a)
      (laterW_terms_children X array R' t ht a ha)]
    exact X.weightedValue_eq_sum _ (hcs a) _ _ _ _ p hx
  unfold MixedWeightedChart.transitionFun
  rw [laterW_rawFun_parent_bin X array t hpres hj hν hb0]
  rw [X.weightedValue_eq_sum _ hν _ _ _ _ p hx]
  have hsum : ∑ a ∈ ((X.plan array R').truncation t ht).terms,
      Complex.exp (-(a : ℂ) * flagScales X.extension x t.band) *
        X.rawFun array t.sign (PacketLabel.child t.band t.prefixValues a) x =
      ∑ a ∈ ((X.plan array R').truncation t ht).terms,
        Complex.exp (-(a : ℂ) * flagScales X.extension x t.band) *
          ∑ q ∈ ({p - 1, p, p + 1} : Finset ℤ), (X.weight q x : ℂ) *
            (X.rawPres _ (hcs a) (bandStage X.binNode (t.band.val + 1)) q).extract (t.band.val + 1)
              (le_of_lt (lt_of_lt_of_le hb X.binLimit_le)) (Fin.snoc t.prefixValues a) x :=
    Finset.sum_congr rfl (fun a ha => by rw [hchild a ha])
  rw [hsum]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => by ring

/-- A shift monomial from node `j` has modulus `exp` of the negative weighted real parts. -/
private theorem laterW_shift_norm {E : FlagChartExtension D} (j : ℕ) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    ‖flagShiftFrom E j ν x‖ =
      Real.exp (-∑ l : Fin m, if j ≤ l.val then ν l * (flagScales E x l).re else 0) := by
  unfold flagShiftFrom
  rw [Complex.norm_exp]
  congr 1
  have hsum : (-(∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else (0 : ℂ))).re =
      -∑ l : Fin m, (if j ≤ l.val then (ν l : ℂ) * flagScales E x l else (0 : ℂ)).re := by
    rw [Complex.neg_re, Complex.re_sum]
  rw [hsum]
  refine congrArg Neg.neg ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : j ≤ l.val
  · simp only [hl, if_true, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp [hl, Complex.zero_re]


/-- An argument whose weighted real part clears `logTerm` is at most `ρ/4`. -/
private theorem laterW_argument_small_of_real {E : FlagChartExtension D} (P : FlagPresentation E)
    (s : Fin P.count) (x : ComplexSpace (n + k)) (Kf rho logTerm : ℝ)
    (hKf : 0 ≤ Kf) (hsmall : Kf * Real.exp (-logTerm) ≤ rho / 4)
    (hfac : ‖P.factor s (complexOrdinaryPart x)‖ ≤ Kf)
    (hRe : logTerm ≤ ∑ l : Fin m, P.exponent s l * (flagScales E x l).re) :
    ‖P.argument s x‖ ≤ rho / 4 := by
  rw [FlagPresentation.argument, norm_mul]
  have hsh : ‖flagShiftFrom E 0 (P.exponent s) x‖ =
      Real.exp (-∑ l : Fin m, P.exponent s l * (flagScales E x l).re) := by
    rw [laterW_shift_norm]
    congr 1
  rw [hsh]
  calc Real.exp (-∑ l : Fin m, P.exponent s l * (flagScales E x l).re) *
        ‖P.factor s (complexOrdinaryPart x)‖
      ≤ Real.exp (-∑ l : Fin m, P.exponent s l * (flagScales E x l).re) * Kf :=
        mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le
    _ = Kf * Real.exp (-∑ l : Fin m, P.exponent s l * (flagScales E x l).re) := by ring
    _ ≤ Kf * Real.exp (-logTerm) := by
        refine mul_le_mul_of_nonneg_left ?_ hKf
        exact Real.exp_le_exp.mpr (neg_le_neg hRe)
    _ ≤ rho / 4 := hsmall

/-- The Cauchy quotient, the motion prefactor and the budget majorant chain to `K exp(-B Re)`. -/
private theorem laterW_jet_budget_chain
    (jetNorm Mball δ Rball Cpre thetaNw Rej cut rho Acoeff ccoeff Lj Kabs Kfinal B : ℝ)
    (nmax wordLen : ℕ) (hMball0 : 0 ≤ Mball)
    (hcauchy : jetNorm ≤ Mball / δ ^ wordLen)
    (hdivId : Mball / δ ^ wordLen =
      Mball * (((nmax : ℝ) + 1) / Rball) ^ wordLen)
    (hpowLen : (((nmax : ℝ) + 1) / Rball) ^ wordLen ≤
      (((nmax : ℝ) + 1) / Rball) ^ nmax)
    (hExp : (((nmax : ℝ) + 1) / Rball) ^ nmax = Real.exp (Acoeff + ccoeff * Lj))
    (hMeq : Mball * Real.exp (Acoeff + ccoeff * Lj) =
      Cpre * Real.exp (thetaNw * Rej) * Real.exp (-cut * (Rej - rho)) *
        Real.exp (Acoeff + ccoeff * Lj))
    (hmaj : Cpre * Real.exp (thetaNw * Rej) * Real.exp (-cut * (Rej - rho)) *
        Real.exp (Acoeff + ccoeff * Lj) ≤
      Kabs * Cpre * Real.exp (cut * rho) * Real.exp (-B * Rej))
    (hfold : Kabs * Cpre * Real.exp (cut * rho) = Kfinal) :
    jetNorm ≤ Kfinal * Real.exp (-B * Rej) := by
  calc jetNorm ≤ Mball / δ ^ wordLen := hcauchy
    _ = Mball * (((nmax : ℝ) + 1) / Rball) ^ wordLen := hdivId
    _ ≤ Mball * (((nmax : ℝ) + 1) / Rball) ^ nmax :=
        mul_le_mul_of_nonneg_left hpowLen hMball0
    _ = Mball * Real.exp (Acoeff + ccoeff * Lj) := by rw [hExp]
    _ = Cpre * Real.exp (thetaNw * Rej) * Real.exp (-cut * (Rej - rho)) *
          Real.exp (Acoeff + ccoeff * Lj) := hMeq
    _ ≤ Kabs * Cpre * Real.exp (cut * rho) * Real.exp (-B * Rej) := hmaj
    _ = Kfinal * Real.exp (-B * Rej) := by rw [hfold]

/-- Factors of one presentation are bounded on the closed ball of radius `2 ρ`. -/
private theorem laterW_factor_bound (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ Kf : ℝ, 0 ≤ Kf ∧ ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * X.radius),
      ∀ t, ‖(X.basePres ν hν).factor t w‖ ≤ Kf := by
  have hsub : Metric.closedBall (fun i => (b i : ℂ)) (2 * X.radius) ⊆
      (X.basePres ν hν).ordinaryDomain := by
    rw [X.basePres_ordinary ν hν]
    exact (Metric.closedBall_subset_ball (by linarith [X.radius_pos])).trans X.ball_inside
  let P := X.basePres ν hν
  choose Kt hKt using fun t : Fin P.count =>
    (isCompact_closedBall (fun i => (b i : ℂ)) (2 * X.radius)).exists_bound_of_continuousOn
      (f := P.factor t)
      (fun w hw => ((P.factor_analytic t) w (hsub hw)).continuousAt.continuousWithinAt)
  refine ⟨∑ t, max (Kt t) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, ?_⟩
  intro w hw t
  have hle : ‖P.factor t w‖ ≤ Kt t := hKt t w hw
  exact hle.trans (le_trans (le_max_left _ _)
    (Finset.single_le_sum (f := fun t => max (Kt t) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ t)))


/-- A multi-index matching a snoc prefix is a monoid child of that prefix. -/
private theorem laterW_child_of_match (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (ν : ℝ) (hν : 0 ≤ ν) (hmem : ν ∈ X.chargeSet)
    (sign : Bool) (j : Fin m) (α : Space j.val) (a : ℝ)
    (β : Fin (X.basePres ν hν).count → ℕ)
    (hβ : (X.basePres ν hν).Matches (j.val + 1) j.isLt (Fin.snoc α a) β) :
    a ∈ (X.jet array).tree.children sign j α := by
  classical
  let P := X.basePres ν hν
  let v : Space m := fun l => ∑ t, (β t : ℝ) * P.exponent t l
  have hv : v = ∑ t, (β t) • P.exponent t := by
    funext l
    simp only [v]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.smul_apply, nsmul_eq_mul]
  let S : AddSubmonoid (Retest.FlagExponent m) :=
    AddSubmonoid.closure {e | ∃ ν ∈ X.chargeSet, ∃ hν : 0 ≤ ν, ∃ t,
      e = exponentOfCoordinates m ((X.basePres ν hν).exponent t)}
  have hmon : exponentOfCoordinates m v ∈ S := by
    rw [hv, laterW_exponentOfCoordinates_sum]
    refine AddSubmonoid.sum_mem S fun t _ => ?_
    rw [laterW_exponentOfCoordinates_nsmul]
    exact AddSubmonoid.nsmul_mem S
      (AddSubmonoid.subset_closure ⟨ν, hmem, hν, t, rfl⟩) (β t)
  have hmon' : exponentOfCoordinates m v ∈ X.monoid := by
    simpa [MixedWeightedChart.monoid, S] using hmon
  have hpre : PacketLabel.takePrefix v j = α := by
    funext q
    simp only [PacketLabel.takePrefix, v]
    have hsum := hβ.2 (Fin.castSucc q)
    have hidx : (⟨(Fin.castSucc q).val, lt_of_lt_of_le (Fin.castSucc q).isLt j.isLt⟩ : Fin m) =
        ⟨q.val, lt_trans q.isLt j.isLt⟩ := by
      apply Fin.ext
      simp [Fin.coe_castSucc]
    rw [show ∑ t, (β t : ℝ) * P.exponent t ⟨q.val, lt_trans q.isLt j.isLt⟩ =
        ∑ t, (β t : ℝ) * P.exponent t
          ⟨(Fin.castSucc q).val, lt_of_lt_of_le (Fin.castSucc q).isLt j.isLt⟩ from
      congrArg (fun i : Fin m => ∑ t, (β t : ℝ) * P.exponent t i) hidx.symm]
    rw [hsum, Fin.snoc_castSucc]
  have ha : v j = a := by
    simp only [v]
    have hl : j.val < j.val + 1 := by omega
    have hsum := hβ.2 ⟨j.val, hl⟩
    have hidx : (⟨j.val, lt_of_lt_of_le hl j.isLt⟩ : Fin m) = ⟨j.val, j.isLt⟩ := Fin.ext rfl
    have hlast : (⟨j.val, hl⟩ : Fin (j.val + 1)) = Fin.last j.val := by
      apply Fin.ext
      simp [Fin.last]
    rw [show ∑ t, (β t : ℝ) * P.exponent t ⟨j.val, j.isLt⟩ =
        ∑ t, (β t : ℝ) * P.exponent t ⟨j.val, lt_of_lt_of_le hl j.isLt⟩ from
      congrArg (fun i : Fin m => ∑ t, (β t : ℝ) * P.exponent t i) hidx.symm]
    rw [hsum, hlast, Fin.snoc_last]
  have htree : (X.jet array).tree = supportPacketTree array X.monoid X.monoid_finite := rfl
  rw [htree]
  change a ∈ PacketDesign.supportNext
    (Function.support ((array sign).coeff) ∪ X.monoid) j α
  refine ⟨v, Or.inr hmon', hpre, ha⟩

/-- A matching child below the budget cutoff is one of the plan's retained terms. -/
private theorem laterW_term_of_match (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R').working.transitions)
    (ν : ℝ) (hν : 0 ≤ ν) (hmem : ν ∈ X.chargeSet)
    (a : ℝ)
    (ha : a < max 0 t.budget + 1)
    (hβ : ∃ β, (X.basePres ν hν).Matches (t.band.val + 1) t.band.isLt
      (Fin.snoc t.prefixValues a) β) :
    a ∈ ((X.plan array R').truncation t ht).terms := by
  rcases hβ with ⟨β, hβ⟩
  have hchild := laterW_child_of_match X array ν hν hmem t.sign t.band t.prefixValues a β hβ
  have htrunc : (X.plan array R').truncation t ht =
      sourcePrefixTruncation ((X.jet array).toCore X.nodes_pos).tree
        t.sign t.band t.prefixValues t.budget := by
    rfl
  have htree : ((X.jet array).toCore X.nodes_pos).tree = (X.jet array).tree := rfl
  have hex : a ∈ ((X.plan array R').truncation t ht).terms ↔
      a ∈ ((X.jet array).toCore X.nodes_pos).tree.children t.sign t.band t.prefixValues ∧
        a < max 0 t.budget + 1 := by
    rw [htrunc, PrefixTruncation.exact_terms]
    rfl
  exact hex.mpr ⟨by simpa [htree] using hchild, ha⟩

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
