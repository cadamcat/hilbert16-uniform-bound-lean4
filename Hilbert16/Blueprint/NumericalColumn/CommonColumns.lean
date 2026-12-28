import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-! # Common safe columns of finitely many numerical column certificates -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter

/-- The rate of a free path is nonnegative after the common start of its angular geometry. -/
private theorem ncolcert_rate_nonneg {ι : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {T : ControlledPacketTests F b R ι} (i : ι) (j : Fin m) {u : ℝ}
    (hu : (T.test i).geometry.commonStart < u) : 0 ≤ (T.test i).path.rate j u := by
  have hs : ((T.test i).geometry.room true j).start < u := by
    rw [(T.test i).geometry.common_start true j]
    exact hu
  have hpos := (T.test i).geometry.reference_positive true j j u hs
  have hb := (T.test i).geometry.real_rate_bounds true j j u hs
  exact le_trans (div_nonneg (by linarith) (T.test i).geometry.constant_positive.le) hb.1

/-- The family with no sweeps, used for a member whose certificate needs none. -/
private def ncolcert_emptySweeps {ι : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : ControlledPacketTests F b R ι) : FamilyPoleSweeps T Empty where
  value _ c := c.elim
  owner c := c.elim
  offset c := c.elim
  period c := c.elim
  period_positive c := c.elim
  constant := 0
  constant_nonnegative := le_rfl
  far _ _ := ⟨⟨[]⟩, fun _ he => by simp at he, fun _ _ he => by simp at he,
    fun _ _ _ _ _ c => c.elim⟩
  shift := ⟨fun _ => 0, fun _ => le_rfl, tendsto_const_nhds⟩
  complex_shift _ c := c.elim

/-- The far clause of the concatenation of finitely many families of sweeps: the comparisons of
the members' thresholds at the enlarged parameter `max X 1` are concatenated, the constant is the
sum of the members' constants, and the rate bound is monotone in the constant since the scale is
positive and the rate is nonnegative after the common start. -/
private theorem ncolcert_concat_far {ι : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {T : ControlledPacketTests F b R ι} {s : ℕ}
    (σ : Fin s → Type) (S : ∀ e, FamilyPoleSweeps T (σ e)) (X V : ℝ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ i e, e ∈ H.comparisons → Tendsto (e.1.eval (T.test i).path) atTop atTop) ∧
      ∀ i (a L : ℝ), (T.test i).geometry.commonStart < a →
        (∀ u ∈ Icc a (a + L), H.Ready (T.test i).path u) → ∀ c : (Σ e : Fin s, σ e),
        ∃ x : ℝ → ℝ, Differentiable ℝ x ∧ Differentiable ℝ (deriv x) ∧
          ∀ u ∈ Icc a (a + L), x u = ((S c.1).value i c.2 u).re ∧ X ≤ x u ∧ V ≤ deriv x u ∧
            |deriv (deriv x) u / deriv x u ^ 2| ≤ (∑ e, (S e).constant) / x u ∧
            deriv x u ≤ (∑ e, (S e).constant) * (T.test i).path.scale ((S c.1).owner c.2) u *
              (T.test i).path.rate ((S c.1).owner c.2) u := by
  choose Hf hHf using fun e : Fin s => (S e).far (max X 1) V
  refine ⟨⟨(List.finRange s).flatMap fun e => (Hf e).comparisons⟩, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
    exact (hHf e).1 x hx
  · intro i x hx
    obtain ⟨e, -, hx⟩ := List.mem_flatMap.1 hx
    exact (hHf e).2.1 i x hx
  · intro i a L ha hready c
    obtain ⟨e, c'⟩ := c
    have hready' : ∀ u ∈ Icc a (a + L), (Hf e).Ready (T.test i).path u := fun u hu x hx =>
      hready u hu x (List.mem_flatMap.2 ⟨e, List.mem_finRange e, hx⟩)
    obtain ⟨x, hx1, hx2, hx⟩ := (hHf e).2.2 i a L ha hready' c'
    refine ⟨x, hx1, hx2, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hx u hu
    have hstart : (T.test i).geometry.commonStart < u := lt_of_lt_of_le ha hu.1
    have hxpos : 0 < x u := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right X 1)) h2
    have hC : (S e).constant ≤ ∑ e', (S e').constant :=
      Finset.single_le_sum (f := fun e' => (S e').constant)
        (fun e' _ => (S e').constant_nonnegative) (Finset.mem_univ e)
    have hr := ncolcert_rate_nonneg i ((S e).owner c') hstart
    have hsc : 0 ≤ (T.test i).path.scale ((S e).owner c') u := (Real.exp_pos _).le
    refine ⟨h1, le_trans (le_max_left X 1) h2, h3, le_trans h4 ?_, le_trans h5 ?_⟩
    · exact div_le_div_of_nonneg_right hC hxpos.le
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hsc) hr

/-- Concatenation of finitely many families of sweeps over the sigma type: the fields are taken
member by member, the constant and the modulus are sums of the members', and a column safe for the
concatenation is safe for every member's own sweeps. -/
private theorem ncolcert_concat {ι : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {T : ControlledPacketTests F b R ι} {s : ℕ}
    (σ : Fin s → Type) (S : ∀ e, FamilyPoleSweeps T (σ e)) :
    ∃ Sall : FamilyPoleSweeps T (Σ e : Fin s, σ e), ∀ (Cw δ : ℝ) (i : ι) (u : ℝ),
      Sall.SafeAt Cw δ i u → ∀ e, (S e).SafeAt Cw δ i u := by
  refine ⟨{ value := fun i c => (S c.1).value i c.2
            owner := fun c => (S c.1).owner c.2
            offset := fun c => (S c.1).offset c.2
            period := fun c => (S c.1).period c.2
            period_positive := fun c => (S c.1).period_positive c.2
            constant := ∑ e, (S e).constant
            constant_nonnegative := Finset.sum_nonneg fun e _ => (S e).constant_nonnegative
            far := fun X V => ncolcert_concat_far σ S X V
            shift := ⟨fun u => ∑ e, (S e).shift.value u,
              fun u => Finset.sum_nonneg fun e _ => (S e).shift.nonnegative u,
              by simpa using tendsto_finsetSum Finset.univ fun e _ => (S e).shift.tends_zero⟩
            complex_shift := fun i c sign z hz him =>
              le_trans ((S c.1).complex_shift i c.2 sign z hz him)
                (Finset.single_le_sum (f := fun e => (S e).shift.value z.re)
                  (fun e _ => (S e).shift.nonnegative z.re) (Finset.mem_univ c.1)) }, ?_⟩
  intro Cw δ i u h e
  unfold FamilyPoleSweeps.SafeAt at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun hu c q => h1 hu ⟨e, c⟩ q,
    fun c sign z hz hzu q => h2 ⟨e, c⟩ sign z hz hzu q,
    fun c hc hlt sign z hz hzc hst hw q => h3 ⟨e, c⟩ hc hlt sign z hz hzc hst hw q⟩

/-- Each member's column certificate yields its own finitely many sweeps (none in the first branch)
and, for every small `δ`, its bounds and their cross control, with the safety clause stated for its
own sweeps. -/
private theorem ncolcert_member_sweeps {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {core : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (Ev : ∀ i, PacketEvaluation core (T.test i))
    (Good : ∀ i, PacketEvaluation core (T.test i) → Prop)
    (hcert : NumericalChartFrameColumnCertificate T Ev Good) :
    ∃ (σ : Type) (_ : Finite σ) (S : FamilyPoleSweeps T σ), ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ Ev' : ∀ i, PacketEvaluation core (T.test i),
        (∀ i, (Ev' i).lift = (Ev i).lift) ∧ (∀ i, Good i (Ev' i)) ∧
        ∃ D : DifferentiatedPacketBounds T Ev', NumericalChartFrameCrossControl T D ∧
          (∀ src : PacketSourceIndex D.toUniformPacketBounds,
            src.term.mechanism.joinIndex = none) ∧
          ∀ i u, (T.test i).geometry.commonStart < u →
            D.threshold.Ready (T.test i).path u → S.SafeAt R.collarWindowConstant δ i u →
              SafeColumn (Ev' i) D.threshold D.constant u := by
  rcases hcert with ⟨Ev', hlift, hgood, D, hcc, hcut, hsafe⟩ | ⟨σ, hfin, S, hS⟩
  · refine ⟨Empty, inferInstance, ncolcert_emptySweeps T, fun _ _ _ =>
      ⟨Ev', hlift, hgood, D, hcc, hcut, fun i u hu hr _ =>
        hsafe i u (lt_of_le_of_lt (T.test i).geometry.path_start hu) hr⟩⟩
  · exact ⟨σ, hfin, S, hS⟩

/- Proof sketch. The proof of `exists_common_columns_of_certificates`
(Pending/ColumnCertificatesCommon.lean) with `NumericalChartFrameCrossControl` for
`ChartFrameCrossControl`: that proof never opens the cross control, it only carries it with the
bounds chosen at the common `δ`. Its private helpers (`colcert_rate_nonneg`, `colcert_emptySweeps`,
`colcert_concat`, `colcert_member_sweeps`) are copied here privately, the last one for the numerical
certificate. Concatenate the members' sweeps, take `δ` and `H₀` from
`FamilyPoleSweeps.exists_safe_columns`, choose each member's re-evaluation, bounds, numerical
cross control and cutoff fact at that `δ`, and let `H` list `H₀` and every member's threshold. -/
/-- **Finitely many numerical column certificates on one controlled family have common safe
columns**: re-evaluations with the old lifts satisfying the members' conditions, differentiated
bounds for each member with their numerical cross control and only cutoff sources, and one
threshold built from the family's comparison expressions that readies every member's bounds, such
that every ready interval of the request's safe length after the common start of a member contains
one column safe for all members at once.
Source: `02-flags.tex:842–880`; `03-separation.tex:149–172`; `04-calculus.tex:110–114`. -/
theorem exists_common_columns_of_numerical_certificates {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    {s : ℕ} {core : Fin s → PacketCore Tag F n b}
    (Ev : ∀ e i, PacketEvaluation (core e) (T.test i))
    (Good : ∀ e i, PacketEvaluation (core e) (T.test i) → Prop)
    (hcert : ∀ e, NumericalChartFrameColumnCertificate T (Ev e) (Good e)) :
    ∃ (Ev' : ∀ e i, PacketEvaluation (core e) (T.test i))
      (D : ∀ e, DifferentiatedPacketBounds T (Ev' e)) (H : RateThreshold m),
      (∀ e i, (Ev' e i).lift = (Ev e i).lift) ∧ (∀ e i, Good e i (Ev' e i)) ∧
      (∀ e, NumericalChartFrameCrossControl T (D e)) ∧
      (∀ e (src : PacketSourceIndex (D e).toUniformPacketBounds),
        src.term.mechanism.joinIndex = none) ∧
      (∀ x ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, x.1 = t.1) ∧
      (∀ i x, x ∈ H.comparisons → Tendsto (x.1.eval (T.test i).path) atTop atTop) ∧
      (∀ e i u, H.Ready (T.test i).path u → (D e).threshold.Ready (T.test i).path u) ∧
      ∀ i a, (T.test i).geometry.commonStart < a →
        (∀ u ∈ Icc a (a + R.safeIntervalLength), H.Ready (T.test i).path u) →
        ∃ u ∈ Icc a (a + R.safeIntervalLength),
          ∀ e, SafeColumn (Ev' e i) (D e).threshold (D e).constant u := by
  choose σ hfin S hS using fun e : Fin s => ncolcert_member_sweeps T (Ev e) (Good e) (hcert e)
  have : ∀ e, Finite (σ e) := hfin
  obtain ⟨Sall, hSall⟩ := ncolcert_concat σ S
  obtain ⟨δ, hδ, hδh, H₀, H₀c, H₀t, H₀safe⟩ :=
    FamilyPoleSweeps.exists_safe_columns Sall R.safeIntervalLength R.collarWindowConstant
      R.safeIntervalLength_positive R.collarWindowConstant_positive
  choose Ev' hlift hgood D hcc hcut hsafe using fun e => hS e δ hδ hδh
  obtain ⟨Hc, hHc⟩ : ∃ Hc : RateThreshold m, ∀ x, x ∈ Hc.comparisons ↔
      (x ∈ H₀.comparisons ∨ ∃ e, x ∈ (D e).threshold.comparisons) :=
    ⟨⟨H₀.comparisons ++ (List.finRange s).flatMap fun e => (D e).threshold.comparisons⟩,
      fun x => by simp [List.mem_flatMap]⟩
  refine ⟨Ev', D, Hc, hlift, hgood, hcc, hcut, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases (hHc x).1 hx with h | ⟨e, h⟩
    · exact H₀c x h
    · exact (D e).threshold_expressions x h
  · intro i x hx
    rcases (hHc x).1 hx with h | ⟨e, h⟩
    · exact H₀t i x h
    · exact (D e).comparisons_diverge i x h
  · intro e i u hH x hx
    exact hH x ((hHc x).2 (Or.inr ⟨e, hx⟩))
  · intro i a ha hH
    have hH₀ : ∀ u ∈ Set.Icc a (a + R.safeIntervalLength), H₀.Ready (T.test i).path u :=
      fun u hu x hx => hH u hu x ((hHc x).2 (Or.inl hx))
    obtain ⟨u, hu, hsafe₀⟩ := H₀safe i a ha hH₀
    refine ⟨u, hu, fun e => hsafe e i u (lt_of_lt_of_le ha hu.1) ?_ (hSall _ _ i u hsafe₀ e)⟩
    exact fun x hx => hH u hu x ((hHc x).2 (Or.inr ⟨e, hx⟩))

end Hilbert16.Blueprint
