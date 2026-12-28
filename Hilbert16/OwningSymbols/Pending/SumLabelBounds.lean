import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.LiftedDerivatives
/-!
# Label bounds of sum tails

Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,403–489.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Classical Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem sum_logPlusNorm_nonneg (z : ℂ) : 0 ≤ logPlusNorm z := by
  unfold logPlusNorm
  exact Real.log_nonneg (le_max_left 1 ‖z‖)

/-- A sum raises the logarithmic norm by at most `log 2` above the larger summand. -/
private theorem sum_logPlusNorm_add (z w : ℂ) :
    logPlusNorm (z + w) ≤ Real.log 2 + max (logPlusNorm z) (logPlusNorm w) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hsum : ‖z + w‖ ≤ 2 * max ‖z‖ ‖w‖ := by
    calc
      ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
      _ ≤ max ‖z‖ ‖w‖ + max ‖z‖ ‖w‖ :=
        add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖z‖ ‖w‖ := by ring
  have henvelope : (1 : ℝ) ≤ max (max 1 ‖z‖) (max 1 ‖w‖) :=
    le_trans (le_max_left (1 : ℝ) ‖z‖) (le_max_left _ _)
  have hbound : max (1 : ℝ) ‖z + w‖ ≤ 2 * max (max 1 ‖z‖) (max 1 ‖w‖) := by
    refine max_le ?_ ?_
    · exact le_trans henvelope (by nlinarith [henvelope])
    · exact le_trans hsum (mul_le_mul_of_nonneg_left
        (max_le
          (le_trans (le_max_right (1 : ℝ) ‖z‖) (le_max_left (max 1 ‖z‖) (max 1 ‖w‖)))
          (le_trans (le_max_right (1 : ℝ) ‖w‖) (le_max_right (max 1 ‖z‖) (max 1 ‖w‖))))
        htwo.le)
  have hposL : (0 : ℝ) < max 1 ‖z + w‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hposR : (0 : ℝ) < 2 * max (max 1 ‖z‖) (max 1 ‖w‖) :=
    mul_pos htwo (lt_of_lt_of_le zero_lt_one henvelope)
  have hlog := Real.log_le_log hposL hbound
  have hsplit := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (ne_of_gt (lt_of_lt_of_le zero_lt_one henvelope))
  have hmax : Real.log (max (max 1 ‖z‖) (max 1 ‖w‖)) =
      max (logPlusNorm z) (logPlusNorm w) := by
    have hlogMax {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
        Real.log (max a b) = max (Real.log a) (Real.log b) := by
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab, max_eq_right (Real.log_le_log ha hab)]
      · rw [max_eq_left hab, max_eq_left (Real.log_le_log hb hab)]
    have hz : 0 < max (1 : ℝ) ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hw : 0 < max (1 : ℝ) ‖w‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    simpa [logPlusNorm] using hlogMax hz hw
  calc
    logPlusNorm (z + w) = Real.log (max 1 ‖z + w‖) := rfl
    _ ≤ Real.log (2 * max (max 1 ‖z‖) (max 1 ‖w‖)) := hlog
    _ = Real.log 2 + Real.log (max (max 1 ‖z‖) (max 1 ‖w‖)) := hsplit
    _ = Real.log 2 + max (logPlusNorm z) (logPlusNorm w) := by rw [hmax]

private theorem sum_logPlusNorm_two_add (z w : ℂ) :
    logPlusNorm (z + w) ≤ logPlusNorm z + logPlusNorm w + Real.log 2 := by
  have hmax : max (logPlusNorm z) (logPlusNorm w) ≤ logPlusNorm z + logPlusNorm w :=
    max_le (le_add_of_nonneg_right (sum_logPlusNorm_nonneg w))
      (le_add_of_nonneg_left (sum_logPlusNorm_nonneg z))
  linarith [sum_logPlusNorm_add z w]

private theorem sum_log_two_le_one : Real.log 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2
  simpa [Real.log_exp] using this

/-- Once the scale is at least one, `log 2` is absorbed by one extra multiple of the scale. -/
private theorem sum_logPlusNorm_absorb {c1 c2 S E : ℝ} (hE : 0 ≤ E) (hS : (1 : ℝ) ≤ S)
    {z w : ℂ} (hz : logPlusNorm z ≤ c1 * S + c1 * E) (hw : logPlusNorm w ≤ c2 * S + c2 * E) :
    logPlusNorm (z + w) ≤ (c1 + c2 + 1) * S + (c1 + c2 + 1) * E := by
  have hlogS : Real.log 2 ≤ S := le_trans sum_log_two_le_one hS
  calc
    logPlusNorm (z + w) ≤ logPlusNorm z + logPlusNorm w + Real.log 2 :=
      sum_logPlusNorm_two_add z w
    _ ≤ (c1 * S + c1 * E) + (c2 * S + c2 * E) + Real.log 2 := by linarith
    _ ≤ (c1 * S + c1 * E) + (c2 * S + c2 * E) + S := by linarith
    _ = (c1 + c2 + 1) * S + (c1 + c2) * E := by ring
    _ ≤ (c1 + c2 + 1) * S + (c1 + c2 + 1) * E := by linarith

private theorem sum_logPlusNorm_loss {f1 f2 o1 o2 M : ℝ} {z w : ℂ}
    (hz : logPlusNorm z ≤ f1 * M + o1) (hw : logPlusNorm w ≤ f2 * M + o2) :
    logPlusNorm (z + w) ≤ (f1 + f2) * M + (o1 + o2 + Real.log 2) := by
  calc
    logPlusNorm (z + w) ≤ logPlusNorm z + logPlusNorm w + Real.log 2 :=
      sum_logPlusNorm_two_add z w
    _ ≤ (f1 * M + o1) + (f2 * M + o2) + Real.log 2 := by linarith
    _ = (f1 + f2) * M + (o1 + o2 + Real.log 2) := by ring

private theorem sum_scale_re_nonneg {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j i : Fin m} {z : ℂ} (hji : j ≤ i) (hz : z ∈ (G.room sign j).domain) :
    0 ≤ ((G.determination sign j).scale i z).re := by
  have href := G.reference_positive sign j i z.re hz.1
  have hpos : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
    div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  exact (hpos.trans_le (G.retained_buffer sign j i z hji hz)).le

/-- Below its side and past `log scale_j ≥ 720 c + 1` with `constant ≤ c`, the current
scale has real part at least one. -/
private theorem sum_one_le_scale {P : FreePath F} (G : AngularGeometry P) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).belowSide) {c : ℝ} (hc : G.constant ≤ c)
    (hf : 720 * c + 1 ≤ P.referenceLog j z.re) :
    1 ≤ ((G.determination sign j).scale j z).re := by
  have hdom : z ∈ (G.room sign j).domain := hz.1
  have hbuf := G.inward_buffer sign j z hdom hz.2
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re :=
    Finset.sum_nonneg fun i hi =>
      sum_scale_re_nonneg G (le_of_lt (Finset.mem_filter.mp hi).2) hdom
  have hW : 0 ≤ G.sideWeight * ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re := mul_nonneg G.sideWeight_positive.le hsum
  set f := P.referenceLog j z.re with hfdef
  have hf1 : 1 < f := G.reference_positive sign j j z.re hdom.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have hc0 := G.constant_positive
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
      have : 720 * c ≤ f := by linarith
      calc c * f ^ 5 = (720 * c) * f ^ 5 / 720 := by ring
        _ ≤ f * f ^ 5 / 720 := by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right (by linarith) hf5
        _ = f ^ 6 / 720 := by ring
    linarith
  have hden : 0 < G.constant * Real.rpow f (G.sidePower + 1) := mul_pos hc0 hrpow_pos
  have hscale : P.scale j z.re = Real.exp f := rfl
  calc (1 : ℝ) ≤ P.scale j z.re / (G.constant * Real.rpow f (G.sidePower + 1)) := by
        rw [le_div_iff₀ hden, one_mul, hscale]
        exact (mul_le_mul_of_nonneg_left hrpow hc0.le).trans hbig
    _ ≤ _ := hmain

private theorem sum_entering_nonneg (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · unfold FreePath.exceptional
    cases hanc : P.uncappedAnchor ⟨j.val - 1, by omega⟩ with
    | none => simp
    | some x =>
      simp
      apply Real.log_nonneg
      have := P.uncapped_positive _ x hanc
      linarith
  · exact le_rfl

/-- The entering collar of band `j` lies at or below the side of band `j`. -/
private theorem sum_jet_differentiable {d : ℕ} {g : LiftedFunction Tag d} {D : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input) {U : Set ℂ}
    (hU : IsOpen U) (hUsub : U ⊆ D) {z : ℂ} (hz : z ∈ U)
    (hinput : DifferentiableAt ℝ input z) (word : List (ComplexDerivativeSlot d)) :
    DifferentiableAt ℝ (E.jet word) z := by
  obtain ⟨W, r, hW, hWz, _htag, hlocal⟩ := E.locally_represented z (hUsub hz)
  have hmem : input z ∈ g.domain r := (hlocal z ⟨hWz, hUsub hz⟩).1
  have hfun : E.jet word =ᶠ[𝓝 z]
      fun w => complexIndependentJet word (g.value r) (input w) := by
    filter_upwards [(hW.inter hU).mem_nhds ⟨hWz, hz⟩] with w hw
    exact (hlocal w ⟨hw.1, hUsub hw.2⟩).2 word
  have hjet : DifferentiableAt ℝ (complexIndependentJet word (g.value r)) (input z) :=
    ((independentJet_smooth (g.domain_open r) (g.smooth r) word).contDiffAt
      ((g.domain_open r).mem_nhds hmem)).differentiableAt (by simp)
  exact (hjet.comp z hinput).congr_of_eventuallyEq hfun

private theorem sum_input_differentiable {R : PacketRequest m n k b} (T : PacketTest F n b R)
    {z : ℂ} (hz : z ∈ T.ordinary.domain ∩ T.path.domain) :
    DifferentiableAt ℝ T.input z := by
  have hord : DifferentiableAt ℝ T.ordinary.value z :=
    (((T.ordinary.holomorphic z hz.1).differentiableAt).hasFDerivAt.restrictScalars
      ℝ).differentiableAt
  have hfree : DifferentiableAt ℝ T.path.freeLog z :=
    (((T.path.freeLog_analytic z hz.2).differentiableAt).hasFDerivAt.restrictScalars
      ℝ).differentiableAt
  rw [differentiableAt_pi]
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa [PacketTest.input, Fin.append_left] using (differentiableAt_pi.mp hord) i
  · intro i
    have hlogi : DifferentiableAt ℝ (fun w => T.path.freeLog w i) z :=
      (differentiableAt_pi.mp hfree) i
    have hexp : DifferentiableAt ℝ Complex.exp (T.path.freeLog z i) :=
      (((Complex.differentiable_exp.differentiableAt (x := T.path.freeLog z i) :
          DifferentiableAt ℂ Complex.exp (T.path.freeLog z i)).hasFDerivAt).restrictScalars
        ℝ).differentiableAt
    have hcomp : DifferentiableAt ℝ (fun w => Complex.exp (T.path.freeLog w i)) z :=
      hexp.comp z hlogi
    simpa [PacketTest.input, Fin.append_right] using hcomp

private theorem sumLabel_mem {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (R : PacketRequest m n k b) {sign : Bool} {α : PacketLabel m}
    (hα : (sign, α) ∈ (tailRequested p π R).labels) :
    (sign, α) ∈ (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)).labels :=
  hα

private def sumScaleComparisons {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) : List (RateExpression m × ℝ) :=
  (List.finRange m).map fun j => (RateExpression.logarithm j, 720 * A.commonBound + 1)

/-- The sum uses the two lists of local cutoff and join terms without
changing their costs. Both decompositions hold on the sum's admitted
region, where the independent and path derivatives add.
Source: 03-separation.tex:91–147,174–205 and 04-calculus.tex:245–313,407–453. -/
def sumLabelBoundsData {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (L₁ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas (E a))
    (L₂ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas (E a))
    (Ls : ∀ a, TailEvalOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) (E a))
    (hL : ∀ a, SumEvalSpec (L₁ a) (L₂ a) (Ls a))
    (TB₁ : TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A E B L₁)
    (TB₂ : TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A E B L₂) :
    TailLabelBoundsOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) A E B Ls := by
  let extra := sumScaleComparisons A
  let H : RateThreshold m :=
    ⟨(TB₁.threshold.comparisons ++ TB₂.threshold.comparisons) ++ extra⟩
  let cnst : ℝ := TB₁.constant + TB₂.constant + 1
  let prec : ℝ := min TB₁.sourcePrecision TB₂.sourcePrecision
  let lf : ℝ := TB₁.lossFactor + TB₂.lossFactor
  let lo : ℝ := TB₁.lossOffset + TB₂.lossOffset + Real.log 2
  have hready1 : ∀ {i : ι} {u : ℝ}, H.Ready (A.test i).path u →
      TB₁.threshold.Ready (A.test i).path u :=
    fun {_} {_} h e he => h e (List.mem_append_left extra
      (List.mem_append_left TB₂.threshold.comparisons he))
  have hready2 : ∀ {i : ι} {u : ℝ}, H.Ready (A.test i).path u →
      TB₂.threshold.Ready (A.test i).path u :=
    fun {_} {_} h e he => h e (List.mem_append_left extra
      (List.mem_append_right TB₁.threshold.comparisons he))
  have hlogReady : ∀ {i : ι} {u : ℝ}, H.Ready (A.test i).path u →
      ∀ j : Fin m, 720 * A.commonBound + 1 ≤ (A.test i).path.referenceLog j u := by
    intro i u hready j
    have hmem : (RateExpression.logarithm j, 720 * A.commonBound + 1) ∈ sumScaleComparisons A :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have hmem' : (RateExpression.logarithm j, 720 * A.commonBound + 1) ∈ H.comparisons :=
      List.mem_append_right (TB₁.threshold.comparisons ++ TB₂.threshold.comparisons) hmem
    have hineq := hready _ hmem'
    simpa [RateExpression.eval] using hineq
  have hscale : ∀ {i : ι} {sign : Bool} {j : Fin m} {z : ℂ},
      z ∈ ((A.test i).geometry.room sign j).belowSide → H.Ready (A.test i).path z.re →
        1 ≤ (((A.test i).geometry.determination sign j).scale j z).re :=
    fun hz hready => sum_one_le_scale (A.test _).geometry hz (A.geometry_bound _) (hlogReady hready _)
  let S := tailRequested p π R
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset (Ls i).room
  let Q := tailRequested p π (summandRequest T₁.atlas T₂.atlas R)
  have hl : S.labels ⊆ Q.labels := by
    rintro ⟨sign, α⟩ ha
    exact sumLabel_mem T₁ T₂ R ha
  have hu : ∀ v ∈ S.domainUses, v ∈ Q.domainUses :=
    fun _ hv => List.mem_append_left _ hv
  have left (i : ι) sign j α :
      ((A.test i).onTail S (Ls i).room).mainRegion S H sign j α ⊆
        ((A.test i).onTail Q (L₁ i).room).mainRegion Q TB₁.threshold sign j α :=
    fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, hready1 (i := i) hz.1.2.2⟩,
      tail_demand_inclusion (T := (A.test i).onTail S (Ls i).room) hl hu hz.2⟩
  have right (i : ι) sign j α :
      ((A.test i).onTail S (Ls i).room).mainRegion S H sign j α ⊆
        ((A.test i).onTail Q (L₂ i).room).mainRegion Q TB₂.threshold sign j α :=
    fun _ hz => ⟨⟨hz.1.1, hz.1.2.1, hready2 (i := i) hz.1.2.2⟩,
      tail_demand_inclusion (T := (A.test i).onTail S (Ls i).room) hl hu hz.2⟩
  have hdom (i : ι) sign α (z : ℂ)
      (hw : ((A.test i).onTail S (Ls i).room).InWindow H z.re)
      (hd : (A.test i).MainDemandAt S sign α z) : z ∈ (Ls i).domain sign α := by
    rw [(hL i).1]
    have hd' := tail_demand_inclusion hl hu hd
    exact ⟨TB₁.coverage i sign α z ⟨hw.1, hready1 (i := i) hw.2⟩ hd',
      TB₂.coverage i sign α z ⟨hw.1, hready2 (i := i) hw.2⟩ hd'⟩
  have both (i : ι) sign α {z : ℂ} (hz : z ∈ (Ls i).domain sign α) :
      z ∈ (L₁ i).domain sign α ∧ z ∈ (L₂ i).domain sign α := by
    rw [(hL i).1] at hz
    exact hz
  have lossBoth (i : ι) sign α {z : ℂ} (hz : z ∈ (Ls i).lossDomain sign α) :
      z ∈ (Ls i).domain sign α ∧ z ∈ (L₁ i).lossDomain sign α ∧
        z ∈ (L₂ i).lossDomain sign α := by
    unfold TailEvalOn.lossDomain at hz ⊢
    split_ifs at hz ⊢ with h
    · exact ⟨hz.2, ⟨hz.1, (both i sign α hz.2).1⟩, ⟨hz.1, (both i sign α hz.2).2⟩⟩
    · exact ⟨hz, both i sign α hz⟩
  have hjet : ∀ {i : ι} {sign : Bool} {α : PacketLabel m} {word : List (ComplexDerivativeSlot (n + k))}
      {z : ℂ}, z ∈ (Ls i).domain sign α →
        ((Ls i).raw sign α).jet word z =
          ((L₁ i).raw sign α).jet word z + ((L₂ i).raw sign α).jet word z :=
    fun hz => (hL _).2 _ _ _ _ hz
  have hdefect : ∀ {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val}
      (word : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k)) {z : ℂ}
      (hz : z ∈ ((A.test i).onTail S (Ls i).room).mainRegion S H sign j α),
      liftedDefect ((Ls i).raw sign ⟨j.castSucc, α⟩) word direction z =
        liftedDefect ((L₁ i).raw sign ⟨j.castSucc, α⟩) word direction z +
          liftedDefect ((L₂ i).raw sign ⟨j.castSucc, α⟩) word direction z := by
    intro i sign j α word direction z hz
    have hopen := (Ls i).domain_open sign ⟨j.castSucc, α⟩
    have hzS := hdom i sign _ z hz.1.2 (PacketTest.mainDemandAt_mono (orig i) hz.2)
    have hsub1 : (Ls i).domain sign ⟨j.castSucc, α⟩ ⊆ (L₁ i).domain sign ⟨j.castSucc, α⟩ :=
      fun _ hw => (both i _ _ hw).1
    have hsub2 : (Ls i).domain sign ⟨j.castSucc, α⟩ ⊆ (L₂ i).domain sign ⟨j.castSucc, α⟩ :=
      fun _ hw => (both i _ _ hw).2
    cases direction with
    | independent t =>
      simp only [liftedDefect]
      rw [hjet hzS, hjet hzS]
      ring
    | path =>
      have hagree : ((Ls i).raw sign ⟨j.castSucc, α⟩).jet word =ᶠ[𝓝 z]
          ((L₁ i).raw sign ⟨j.castSucc, α⟩).jet word +
            ((L₂ i).raw sign ⟨j.castSucc, α⟩).jet word := by
        filter_upwards [hopen.mem_nhds hzS] with w hw
        exact hjet hw
      have hzRoom := (orig i sign j .band hz.1.1).1
      have hinput := sum_input_differentiable (A.test i)
        ⟨((A.test i).room_ordinary_range hzRoom).1,
          (A.test i).geometry.path_domain sign j hzRoom⟩
      have hd1 := sum_jet_differentiable ((L₁ i).raw sign ⟨j.castSucc, α⟩) hopen hsub1 hzS
        hinput word
      have hd2 := sum_jet_differentiable ((L₂ i).raw sign ⟨j.castSucc, α⟩) hopen hsub2 hzS
        hinput word
      simp only [liftedDefect]
      rw [hagree.fderiv_eq, fderiv_add hd1 hd2]
      simp only [add_apply]
      ring
  refine {
    constant := cnst
    constant_positive := by linarith [TB₁.constant_positive, TB₂.constant_positive]
    threshold := H
    threshold_expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact TB₁.threshold_expressions e he
        · exact TB₂.threshold_expressions e he
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
        obtain ⟨t, ht, ht1⟩ := A.logarithm_comparisons j
        exact ⟨t, ht, ht1.symm⟩
    threshold_base := fun e he =>
      List.mem_append_left extra
        (List.mem_append_left TB₂.threshold.comparisons (TB₁.threshold_base e he))
    cap_control := TB₁.cap_control
    coverage := hdom
    growth := by
      intro i sign j α word hw z hz
      have hS := hscale (i := i) (orig i sign j .band hz.1.1) hz.1.2.2
      have hent := sum_entering_nonneg (A.test i).path j
      have h1 := TB₁.growth i sign j α word hw z (left i sign j α hz)
      have h2 := TB₂.growth i sign j α word hw z (right i sign j α hz)
      rw [hjet (hdom i sign _ z hz.1.2 (PacketTest.mainDemandAt_mono (orig i) hz.2))]
      exact sum_logPlusNorm_absorb hent hS h1 h2
    side_growth := by
      intro i sign j α word hw z hz hd
      have hbelow := BandRoom.fringe_subset_belowSide _ (orig i sign j .fringe hz.1)
      have hS := hscale (i := i) hbelow hz.2.2
      have ha' := tail_demand_inclusion hl hu hd
      have h1 := TB₁.side_growth i sign j α word hw z
        ⟨hz.1, hz.2.1, hready1 (i := i) hz.2.2⟩ ha'
      have h2 := TB₂.side_growth i sign j α word hw z
        ⟨hz.1, hz.2.1, hready2 (i := i) hz.2.2⟩ ha'
      rw [hjet (hdom i _ _ z hz.2 hd)]
      have h1' : logPlusNorm (((L₁ i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
          TB₁.constant * (((A.test i).geometry.determination sign j).scale j z).re +
            TB₁.constant * 0 := by simpa using h1
      have h2' : logPlusNorm (((L₂ i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
          TB₂.constant * (((A.test i).geometry.determination sign j).scale j z).re +
            TB₂.constant * 0 := by simpa using h2
      simpa using sum_logPlusNorm_absorb (le_refl (0 : ℝ)) hS h1' h2'
    safe_columns := by
      intro i u col sign j α word hw z hz point
      have hS := hscale (i := i) (orig i sign j .band hz.1.1) hz.1.2.2
      have h1 := TB₁.safe_columns i u col sign j α word hw z (left i sign j α hz) point
      have h2 := TB₂.safe_columns i u col sign j α word hw z (right i sign j α hz) point
      rw [hjet (hdom i sign _ z hz.1.2 (PacketTest.mainDemandAt_mono (orig i) hz.2))]
      have h1' : logPlusNorm (((L₁ i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
          TB₁.constant * (((A.test i).geometry.determination sign j).scale j z).re +
            TB₁.constant * 0 := by simpa using h1
      have h2' : logPlusNorm (((L₂ i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
          TB₂.constant * (((A.test i).geometry.determination sign j).scale j z).re +
            TB₂.constant * 0 := by simpa using h2
      simpa using sum_logPlusNorm_absorb (le_refl (0 : ℝ)) hS h1' h2'
    sourceCount := TB₁.sourceCount + TB₂.sourceCount
    sourcePrecision := prec
    sourcePrecision_positive := lt_min TB₁.sourcePrecision_positive TB₂.sourcePrecision_positive
    sources := fun i sign j α ha word hw direction =>
      sumTailSourcesOfUses (Ls i)
        (TB₁.sources i sign j α (tail_requested_inclusion hl hu ha) word hw direction)
        (TB₂.sources i sign j α (tail_requested_inclusion hl hu ha) word hw direction)
        (left i sign j α) (right i sign j α)
        (fun _ hw => hready1 (i := i) hw) (fun _ hw => hready2 (i := i) hw)
        (fun z hz => hdom i sign _ z hz.1.2 (PacketTest.mainDemandAt_mono (orig i) hz.2))
        (fun {_} hz => hdefect word direction hz)
    source_count := by
      intro i sign j α ha word hw direction
      exact add_le_add
        (TB₁.source_count i sign j α (tail_requested_inclusion hl hu ha) word hw direction)
        (TB₂.source_count i sign j α (tail_requested_inclusion hl hu ha) word hw direction)
    source_precision := by
      intro i sign j α ha word hw direction q
      refine Fin.addCases ?_ ?_ q <;> intro a
      · dsimp only [sumTailSourcesOfUses]
        rw [localSourcePair_left]
        exact (min_le_left _ _).trans
          (TB₁.source_precision i sign j α (tail_requested_inclusion hl hu ha) word hw direction a)
      · dsimp only [sumTailSourcesOfUses]
        rw [localSourcePair_right]
        exact (min_le_right _ _).trans
          (TB₂.source_precision i sign j α (tail_requested_inclusion hl hu ha) word hw direction a)
    source_prefactor := by
      intro i sign j α ha word hw direction q
      refine Fin.addCases ?_ ?_ q <;> intro a
      · dsimp only [sumTailSourcesOfUses]
        rw [localSourcePair_left]
        exact (TB₁.source_prefactor i sign j α (tail_requested_inclusion hl hu ha) word hw direction a).trans
          (by linarith [TB₂.constant_positive])
      · dsimp only [sumTailSourcesOfUses]
        rw [localSourcePair_right]
        exact (TB₂.source_prefactor i sign j α (tail_requested_inclusion hl hu ha) word hw direction a).trans
          (by linarith [TB₁.constant_positive])
    source_cost := by
      intro i sign j α ha word hw direction q
      refine Fin.addCases ?_ ?_ q <;> intro a
      · dsimp only [sumTailSourcesOfUses]
        rw [localSourcePair_left]
        exact (min_le_left _ _).trans
          (TB₁.source_cost i sign j α (tail_requested_inclusion hl hu ha) word hw direction a)
      · dsimp only [sumTailSourcesOfUses]
        rw [localSourcePair_right]
        exact (min_le_right _ _).trans
          (TB₂.source_cost i sign j α (tail_requested_inclusion hl hu ha) word hw direction a)
    lossFactor := lf
    lossFactor_nonnegative := add_nonneg TB₁.lossFactor_nonnegative TB₂.lossFactor_nonnegative
    lossOffset := lo
    lossOffset_nonnegative := by
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith [TB₁.lossOffset_nonnegative, TB₂.lossOffset_nonnegative, h2]
    losses := by
      intro eta c hEta hc i sign j z U hzdom hLoss hsc sign' α ha word hw hzSl
      have ha' := tail_loss_inclusion hl hu ha
      obtain ⟨hzS, hz1, hz2⟩ := lossBoth i sign' α hzSl
      have h1 := TB₁.losses eta c hEta hc i sign j z U
        hzdom hLoss hsc sign' α ha' word hw hz1
      have h2 := TB₂.losses eta c hEta hc i sign j z U
        hzdom hLoss hsc sign' α ha' word hw hz2
      rw [hjet hzS]
      simpa using sum_logPlusNorm_loss h1 h2
    join_losses := by
      intro eta c hEta hc i j z hjoin sign l α hjl ha word hw hzdom hzS
      have ha' := tail_demand_inclusion hl hu ha
      obtain ⟨hz1, hz2⟩ := both i _ _ hzS
      have h1 := TB₁.join_losses eta c hEta hc i j z
        hjoin sign l α hjl ha' word hw hzdom hz1
      have h2 := TB₂.join_losses eta c hEta hc i j z
        hjoin sign l α hjl ha' word hw hzdom hz2
      rw [hjet hzS]
      simpa using sum_logPlusNorm_loss h1 h2 }

/-- The two summand witnesses on a common family give the full label
bounds of their sum. Source: 04-calculus.tex:245–313,407–453. -/
theorem sumLabelBounds_exists {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (R : PacketRequest m n k b) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E)
    (L₁ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas (E a))
    (L₂ : ∀ a, TailEvalOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas (E a))
    (Ls : ∀ a, TailEvalOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) (E a))
    (hL : ∀ a, SumEvalSpec (L₁ a) (L₂ a) (Ls a))
    (TB₁ : TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₁.atlas A E B L₁)
    (TB₂ : TailBoundsOn (tailRequested p π (summandRequest T₁.atlas T₂.atlas R)) T₂.atlas A E B L₂) :
    Nonempty (TailLabelBoundsOn (tailRequested p π R) (sumAtlas T₁.atlas T₂.atlas) A E B Ls) :=
  ⟨sumLabelBoundsData T₁ T₂ R A E B L₁ L₂ Ls hL TB₁ TB₂⟩

end Hilbert16.OwningSymbols
