import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
/-!
# Growth of sum tails

Source: 03-separation.tex:93–103; 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have hpos : (0 : ℝ) < 2 := by norm_num
  have h := Real.add_one_le_exp (Real.log 2)
  have hexp : Real.exp (Real.log 2) = 2 := Real.exp_log hpos
  linarith

private theorem logPlusNorm_add_le_sum (a b : ℂ) :
    logPlusNorm (a + b) ≤ logPlusNorm a + logPlusNorm b + Real.log 2 := by
  have ha0 := logPlusNorm_nonneg a
  have hb0 := logPlusNorm_nonneg b
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hsum : ‖a + b‖ ≤ 2 * max ‖a‖ ‖b‖ := by
    calc
      ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
      _ ≤ max ‖a‖ ‖b‖ + max ‖a‖ ‖b‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖a‖ ‖b‖ := by ring
  set E : ℝ := max (max 1 ‖a‖) (max 1 ‖b‖)
  have hEge : (1 : ℝ) ≤ E := le_trans (le_max_left (1 : ℝ) ‖a‖) (le_max_left _ _)
  have hEpos : (0 : ℝ) < E := lt_of_lt_of_le zero_lt_one hEge
  have hbound : max (1 : ℝ) ‖a + b‖ ≤ 2 * E := by
    refine max_le ?_ ?_
    · exact le_trans hEge (le_mul_of_one_le_left (le_of_lt hEpos) (by norm_num : (1 : ℝ) ≤ 2))
    · have e1 : ‖a‖ ≤ E := le_trans (le_max_right (1 : ℝ) ‖a‖) (le_max_left _ _)
      have e2 : ‖b‖ ≤ E := le_trans (le_max_right (1 : ℝ) ‖b‖) (le_max_right _ _)
      exact hsum.trans (mul_le_mul_of_nonneg_left (max_le e1 e2) htwo.le)
  have hposL : (0 : ℝ) < max (1 : ℝ) ‖a + b‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog := Real.log_le_log hposL hbound
  have hsplit := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hEpos)
  have hlogMax : Real.log E = max (logPlusNorm a) (logPlusNorm b) := by
    have hpair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
        Real.log (max x y) = max (Real.log x) (Real.log y) := by
      rcases le_total x y with hxy | hxy
      · rw [max_eq_right hxy, max_eq_right (Real.log_le_log hx hxy)]
      · rw [max_eq_left hxy, max_eq_left (Real.log_le_log hy hxy)]
    have hx : 0 < max (1 : ℝ) ‖a‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hy : 0 < max (1 : ℝ) ‖b‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    simpa [logPlusNorm, E] using hpair hx hy
  have hlemax : max (logPlusNorm a) (logPlusNorm b) ≤ logPlusNorm a + logPlusNorm b :=
    max_le (by linarith) (by linarith)
  calc
    logPlusNorm (a + b) = Real.log (max 1 ‖a + b‖) := rfl
    _ ≤ Real.log (2 * E) := hlog
    _ = Real.log 2 + Real.log E := hsplit
    _ = Real.log 2 + max (logPlusNorm a) (logPlusNorm b) := by rw [hlogMax]
    _ ≤ logPlusNorm a + logPlusNorm b + Real.log 2 := by linarith

private theorem absorb_sum_below {K₁ K₂ S E : ℝ} (hS : (1 : ℝ) ≤ S) (hE : 0 ≤ E) {a b : ℂ}
    (ha : logPlusNorm a ≤ K₁ * S + K₁ * E) (hb : logPlusNorm b ≤ K₂ * S + K₂ * E) :
    logPlusNorm (a + b) ≤ (|K₁| + |K₂| + 1) * S + (|K₁| + |K₂| + 1) * E := by
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have ha' : logPlusNorm a ≤ |K₁| * S + |K₁| * E :=
    ha.trans (by linarith [mul_le_mul_of_nonneg_right (le_abs_self K₁) hS0,
      mul_le_mul_of_nonneg_right (le_abs_self K₁) hE])
  have hb' : logPlusNorm b ≤ |K₂| * S + |K₂| * E :=
    hb.trans (by linarith [mul_le_mul_of_nonneg_right (le_abs_self K₂) hS0,
      mul_le_mul_of_nonneg_right (le_abs_self K₂) hE])
  have hlog : Real.log 2 ≤ S + E := le_trans log_two_le_one (by linarith)
  have hadd := logPlusNorm_add_le_sum a b
  linarith

private theorem absorb_sum_fringe {K₁ K₂ S : ℝ} (hS : (1 : ℝ) ≤ S) {a b : ℂ}
    (ha : logPlusNorm a ≤ K₁ * S) (hb : logPlusNorm b ≤ K₂ * S) :
    logPlusNorm (a + b) ≤ (|K₁| + |K₂| + 1) * S := by
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have ha' : logPlusNorm a ≤ |K₁| * S :=
    ha.trans (mul_le_mul_of_nonneg_right (le_abs_self K₁) hS0)
  have hb' : logPlusNorm b ≤ |K₂| * S :=
    hb.trans (mul_le_mul_of_nonneg_right (le_abs_self K₂) hS0)
  have hlog : Real.log 2 ≤ S := le_trans log_two_le_one hS
  have hadd := logPlusNorm_add_le_sum a b
  linarith

private theorem exceptional_nonneg {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (i : Fin m) : 0 ≤ P.exceptional i := by
  cases h : P.uncappedAnchor i with
  | none => simp only [FreePath.exceptional, h]; norm_num
  | some x =>
    simp only [FreePath.exceptional, h]
    change 0 ≤ Real.log (2 + x)
    apply Real.log_nonneg
    have hx := P.uncapped_positive i x h
    linarith

private theorem enteringCost_nonneg {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · exact exceptional_nonneg P _
  · exact le_rfl

private theorem bandScaleRePos {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpositive : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact hpositive.trans_le (G.retained_buffer sign j i z hji hz)

/-- Below its side and past `referenceLog ≥ 720 c + 1` with `constant ≤ c`, the current
scale has real part at least one. -/
private theorem scaleRe_ge_one {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).belowSide) {c : ℝ} (hc : G.constant ≤ c)
    (hf : 720 * c + 1 ≤ P.referenceLog j z.re) :
    1 ≤ ((G.determination sign j).scale j z).re := by
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hbuf := G.inward_buffer sign j z hdom hz.2
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re :=
    Finset.sum_nonneg fun i hi =>
      (bandScaleRePos G (le_of_lt (Finset.mem_filter.mp hi).2) hdom).le
  have hW : 0 ≤ G.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re := mul_nonneg G.sideWeight_positive.le hsum
  set f := P.referenceLog j z.re with hfdef
  have hf1 : 1 < f := G.reference_positive sign j j z.re hdom.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have hc0 := G.constant_positive
  have hcpos : 0 < c := lt_of_lt_of_le hc0 hc
  have hrpow : Real.rpow f (G.sidePower + 1) ≤ f ^ 5 := by
    have h5 : Real.rpow f (5 : ℝ) = f ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast f 5
    rw [← h5]
    exact Real.rpow_le_rpow_of_exponent_le hf1.le (by linarith [G.sidePower_upper])
  have hrpow_pos : 0 < Real.rpow f (G.sidePower + 1) := Real.rpow_pos_of_pos hf0 _
  have hmain : P.scale j z.re / (G.constant * Real.rpow f (G.sidePower + 1)) ≤
      ((G.determination sign j).scale j z).re := by linarith
  have hexp : f ^ 6 / 720 ≤ Real.exp f := by
    have := Real.pow_div_factorial_le_exp (x := f) hf0.le 6
    simpa [Nat.factorial] using this
  have hbig : G.constant * f ^ 5 ≤ Real.exp f := by
    have h1 : G.constant * f ^ 5 ≤ c * f ^ 5 := mul_le_mul_of_nonneg_right hc (by positivity)
    have h2 : c * f ^ 5 ≤ f ^ 6 / 720 := by
      have hf5 : 0 ≤ f ^ 5 := by positivity
      have hcf : 720 * c ≤ f := by linarith
      have hmul : (720 * c) * f ^ 5 ≤ f * f ^ 5 :=
        mul_le_mul_of_nonneg_right hcf hf5
      have h720 : (0 : ℝ) < 720 := by norm_num
      have hdiv : (720 * c) * f ^ 5 / 720 ≤ f * f ^ 5 / 720 :=
        div_le_div_of_nonneg_right hmul h720.le
      have hrewrite : c * f ^ 5 = (720 * c) * f ^ 5 / 720 := by ring
      have hpow : f * f ^ 5 / 720 = f ^ 6 / 720 := by ring
      linarith
    linarith
  have hden : 0 < G.constant * Real.rpow f (G.sidePower + 1) := mul_pos hc0 hrpow_pos
  have hscale : P.scale j z.re = Real.exp f := rfl
  calc (1 : ℝ) ≤ P.scale j z.re / (G.constant * Real.rpow f (G.sidePower + 1)) := by
        rw [le_div_iff₀ hden, one_mul, hscale]
        exact (mul_le_mul_of_nonneg_left hrpow hc0.le).trans hbig
    _ ≤ _ := hmain

/- Proof sketch. Threshold: the two summand thresholds and one from the family's comparison
expressions past which the band scales have real part at least one (`one_le_belowSide_scale`, as
in `productGrowth`). On the sum domain the jet is the sum of the summand jets (`hL`), and
`logPlusNorm (a + b) ≤ logPlusNorm a + logPlusNorm b + log 2`; the labels and words of `L` are
those of the summand request of `L` (`Finset.mem_union_left`); `log 2 ≤ Re Z`. The chosen evaluation is zero off the intersection. -/
/-- Request-level growth of a sum tail from the growth of its summands.
Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
theorem sumGrowth {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (R L : PacketRequest m n k b) (hLR : L.GrowthExtension R) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (L₁ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas (E a))
    (L₂ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas (E a))
    (Ls : ∀ a, TailEvalOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) (E a))
    (hL : ∀ a, SumEvalSpec (L₁ a) (L₂ a) (Ls a) ∧
      ∀ sign α word z, z ∉ (Ls a).domain sign α → ((Ls a).raw sign α).jet word z = 0)
    (K₁ K₂ : ℝ)
    (h₁ : TailLabelGrowth (summandRequest T₁.atlas T₂.atlas L) (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A L₁ K₁)
    (h₂ : TailLabelGrowth (summandRequest T₁.atlas T₂.atlas L) (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A L₂ K₂) :
    TailLabelGrowth L (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) A Ls (|K₁| + |K₂| + 1) := by
  classical
  obtain ⟨H₁, hcov₁, hbelow₁, hfringe₁⟩ := h₁
  obtain ⟨H₂, hcov₂, hbelow₂, hfringe₂⟩ := h₂
  have both {Q : PacketRequest m n k b} (T : PacketTest F n b Q) sign α z
      (hd : T.MainDemandAt L sign α z) :
      T.MainDemandAt (summandRequest T₁.atlas T₂.atlas L) sign α z := by
    rcases hd with ⟨j, v, rfl, hl, hz⟩ | ⟨v, hv, d⟩
    · exact Or.inl ⟨j, v, rfl, hl, hz⟩
    · exact Or.inr ⟨v, List.mem_append_left _ hv, d⟩
  let extra : List (RateExpression m × ℝ) :=
    (List.finRange m).map fun j => (RateExpression.logarithm j, 720 * A.commonBound + 1)
  refine ⟨⟨H₁.comparisons ++ (H₂.comparisons ++ extra)⟩, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hcov₁ e he
    · rcases List.mem_append.mp he with he | he
      · exact hcov₂ e he
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
        obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons j
        exact ⟨t, ht, hte.symm⟩
  · intro i sign j α word hw z hzActual
    have hz : z ∈ ((A.test i).geometry.room sign j).belowSide :=
      (A.test i).ownerRegion_onTail_subset (Ls i).room sign j .band hzActual.1.1
    have hReady := hzActual.1.2.2
    have hd := both ((A.test i).onTail _ (Ls i).room) sign _ z hzActual.2
    have hR₁ : H₁.Ready (A.test i).path z.re := fun e he =>
      hReady e (List.mem_append_left _ he)
    have hR₂ : H₂.Ready (A.test i).path z.re := fun e he =>
      hReady e (List.mem_append_right _ (List.mem_append_left _ he))
    have hfloor : 720 * A.commonBound + 1 ≤ (A.test i).path.referenceLog j z.re :=
      hReady (RateExpression.logarithm j, 720 * A.commonBound + 1)
        (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
    have hS : 1 ≤ (((A.test i).geometry.determination sign j).scale j z).re :=
      scaleRe_ge_one (A.test i).geometry hz (A.geometry_bound i) hfloor
    have hws : word ∈ (summandRequest T₁.atlas T₂.atlas L).derivatives := by
      simpa [summandRequest] using hw
    have ha := hbelow₁ i sign j α word hws z ⟨⟨hzActual.1.1, hzActual.1.2.1, hR₁⟩, hd⟩
    have hb := hbelow₂ i sign j α word hws z ⟨⟨hzActual.1.1, hzActual.1.2.1, hR₂⟩, hd⟩
    by_cases hzD : z ∈ (Ls i).domain sign ⟨j.castSucc, α⟩
    · rw [(hL i).1.2 sign ⟨j.castSucc, α⟩ word z hzD]
      exact absorb_sum_below hS (enteringCost_nonneg (A.test i).path j) ha hb
    · rw [(hL i).2 _ _ _ _ hzD]
      simp only [logPlusNorm, norm_zero, max_eq_left zero_le_one, Real.log_one]
      exact add_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hS))
        (mul_nonneg (by positivity) (enteringCost_nonneg (A.test i).path j))
  · intro i sign j α word hw z hzActual demand
    have hz : z ∈ ((A.test i).geometry.room sign j).fringe :=
      (A.test i).ownerRegion_onTail_subset (Ls i).room sign j .fringe hzActual.1
    have hReady := hzActual.2.2
    have hd := both (A.test i) sign _ z demand
    have hzB : z ∈ ((A.test i).geometry.room sign j).belowSide :=
      BandRoom.fringe_subset_belowSide _ hz
    have hR₁ : H₁.Ready (A.test i).path z.re := fun e he =>
      hReady e (List.mem_append_left _ he)
    have hR₂ : H₂.Ready (A.test i).path z.re := fun e he =>
      hReady e (List.mem_append_right _ (List.mem_append_left _ he))
    have hfloor : 720 * A.commonBound + 1 ≤ (A.test i).path.referenceLog j z.re :=
      hReady (RateExpression.logarithm j, 720 * A.commonBound + 1)
        (List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
    have hS : 1 ≤ (((A.test i).geometry.determination sign j).scale j z).re :=
      scaleRe_ge_one (A.test i).geometry hzB (A.geometry_bound i) hfloor
    have hws : word ∈ (summandRequest T₁.atlas T₂.atlas L).derivatives := by
      simpa [summandRequest] using hw
    have ha := hfringe₁ i sign j α word hws z ⟨hzActual.1, hzActual.2.1, hR₁⟩ hd
    have hb := hfringe₂ i sign j α word hws z ⟨hzActual.1, hzActual.2.1, hR₂⟩ hd
    by_cases hzD : z ∈ (Ls i).domain sign ⟨j.castSucc, α⟩
    · rw [(hL i).1.2 sign ⟨j.castSucc, α⟩ word z hzD]
      exact absorb_sum_fringe hS ha hb
    · rw [(hL i).2 _ _ _ _ hzD]
      simp only [logPlusNorm, norm_zero, max_eq_left zero_le_one, Real.log_one]
      exact mul_nonneg (by positivity) (zero_le_one.trans hS)

end Hilbert16.OwningSymbols
