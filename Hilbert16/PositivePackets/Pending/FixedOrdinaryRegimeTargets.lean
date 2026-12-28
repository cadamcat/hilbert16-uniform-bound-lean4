import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackgroundReevaluation
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.BackgroundStability
/-!
# Targets with a fixed ordinary input along a regime's free inputs

Keep the free inputs of a regime witness and replace its ordinary input by a
fixed point of the ordinary domain lying in a request's smaller room. The
actual scales at these admitted points are the triangular reevaluation of the
regime flag at bounded backgrounds; after a subsequence the backgrounds
converge, the heights are separated and the dependent/free cut transfers, so
the points form actual packet targets.
Source: 02-flags.tex:192–259; 03-separation.tex:78–112; 04-calculus.tex:607–613.
-/

noncomputable section

namespace Hilbert16.PositivePackets

open Set Filter Hilbert16.Blueprint
open scoped Topology

/- Proof sketch. Set `x q := Fin.append t (packetFreeInput (A.point q))`. The product-domain property
and the admission hypotheses make these points real. The supplied free and dependent scale
identities, together with uniqueness of triangular reevaluation, identify their scales with the
regime flag at each actual background. Uniform bounded-background stability gives divergence,
hierarchy, and affine leading comparisons. Compactness selects convergent backgrounds, and a finite
selection chooses height blocks. Finite exponential envelopes preserve height classes under bounded
background changes; the affine comparison transfers the dependent/free logarithmic cut. The selected
points and their flag data form packet targets. -/
/-- Points with a fixed ordinary input in a smaller room and the free inputs of a regime
witness form actual packet targets after a subsequence.
Source: 02-flags.tex:192–259; 03-separation.tex:78–112; 04-calculus.tex:607–613. -/
private theorem finite_eventual_selection {ι β : Type} (s : Finset ι)
    (P : ι → β → ℕ → Prop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i ∈ s,
      (∃ b, ∀ᶠ q in atTop, P i b (σ q)) ∨
      (∀ b, ∀ᶠ q in atTop, ¬ P i b (σ q)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨σ, hσ, hselected⟩ := ih
    by_cases h : ∃ b, ∃ᶠ q in atTop, P a b (σ q)
    · obtain ⟨b, hb⟩ := h
      obtain ⟨τ, hτ, hvalues⟩ := extraction_of_frequently_atTop hb
      refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inl ⟨b, Eventually.of_forall hvalues⟩
      · rcases hselected i hi with ⟨c, hc⟩ | hc
        · exact Or.inl ⟨c, hτ.tendsto_atTop.eventually hc⟩
        · exact Or.inr (fun c => hτ.tendsto_atTop.eventually (hc c))
    · refine ⟨σ, hσ, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inr (fun b => not_frequently.mp (fun hb => h ⟨b, hb⟩))
      · exact hselected i hi

private theorem exists_heightSeparated_subsequence {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ), HeightSeparated (A.reindex σ hσ) := by
  classical
  obtain ⟨σ, hσ, hdecide⟩ := finite_eventual_selection
    (Finset.univ : Finset (Fin m × Fin m))
    (fun p N q => A.scale q p.1 ≤ (Real.exp^[N]) (A.scale q p.2))
  refine ⟨σ, hσ, ?_⟩
  intro i j hij
  rcases hdecide (i, j) (Finset.mem_univ _) with h | h
  · left
    refine ⟨h, ⟨0, ?_⟩⟩
    filter_upwards [hσ.tendsto_atTop.eventually ((A.hierarchy i j hij).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))] with q hq
    change A.scale (σ q) j ≤ A.scale (σ q) i
    simpa only [one_mul] using ((div_lt_iff₀ (A.positive (σ q) i)).mp hq).le
  · exact Or.inr (fun N => (h N).mono (fun _ hq => lt_of_not_ge hq))

private theorem background_box_eventually (m : ℕ) (M : ℝ) :
    ∀ᶠ t : ℕ × Space m in Hilbert16.Blueprint.backgroundVariationFilter m M,
      ∀ i, |t.2 i| ≤ M := by
  change ∀ᶠ t : ℕ × Space m in
    (atTop ×ˢ Filter.principal {b : Space m | ∀ i, |b i| ≤ M}),
      ∀ i, |t.2 i| ≤ M
  have h : ∀ᶠ b : Space m in Filter.principal {b | ∀ i, |b i| ≤ M},
      ∀ i, |b i| ≤ M := by
    simp
  exact h.prod_inr (atTop : Filter ℕ)

private theorem background_time_tendsto (m : ℕ) (M : ℝ) :
    Tendsto (Prod.fst : ℕ × Space m → ℕ)
      (Hilbert16.Blueprint.backgroundVariationFilter m M) atTop := by
  exact tendsto_fst

private theorem exp_iterate_mono_count (x : ℝ) {a b : ℕ} (hab : a ≤ b) :
    (Real.exp^[a]) x ≤ (Real.exp^[b]) x := by
  have hx : x ≤ Real.exp x := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
  exact Real.exp_monotone.monotone_iterate_of_le_map hx hab

private theorem eventually_affine_le_exp {ι : Type} {l : Filter ι} {x : ι → ℝ}
    (hx : Tendsto x l atTop) (C M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ t in l, C * x t + M ≤ Real.exp (x t) := by
  have hexp : Tendsto (fun t => Real.exp (x t) / x t) l atTop := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_exp_div_pow_atTop 1).comp hx
  filter_upwards [hx.eventually_ge_atTop 1,
    hexp.eventually_ge_atTop (C + M)] with t ht he
  have hpos : 0 < x t := lt_of_lt_of_le zero_lt_one ht
  have hbound := (le_div_iff₀ hpos).mp he
  have hMbound : M ≤ M * x t := by nlinarith
  nlinarith

private theorem tendsto_exp_iterate {ι : Type} {l : Filter ι} {x : ι → ℝ}
    (hx : Tendsto x l atTop) (N : ℕ) :
    Tendsto (fun t => (Real.exp^[N]) (x t)) l atTop := by
  induction N with
  | zero => simpa using hx
  | succ N ih =>
    have h := Real.tendsto_exp_atTop.comp ih
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using h

private theorem background_exponential_envelope {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (V : RealBackgroundVariation A) (M : ℝ) (hM : 0 ≤ M)
    (i : Fin m) :
    ∀ᶠ t : ℕ × Space m in Hilbert16.Blueprint.backgroundVariationFilter m M,
      V.scale t.1 t.2 i ≤ (Real.exp^[2 * (m - i.val)]) (A.scale t.1 i) := by
  classical
  have aux : ∀ r : ℕ, ∀ i : Fin m, m - i.val = r →
      ∀ᶠ t : ℕ × Space m in Hilbert16.Blueprint.backgroundVariationFilter m M,
        V.scale t.1 t.2 i ≤ (Real.exp^[2 * r]) (A.scale t.1 i) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro i hir
      by_cases hfree : i ∈ Set.range F.freeNode
      · apply Eventually.of_forall
        intro t
        obtain ⟨l, rfl⟩ := hfree
        rw [V.free_fixed]
        simpa only [Function.iterate_zero_apply] using
          exp_iterate_mono_count (A.scale t.1 (F.freeNode l)) (Nat.zero_le (2 * r))
      · have hr : 0 < r := by have hi := i.isLt; omega
        let X : ℕ × Space m → ℝ := fun t =>
          (Real.exp^[2 * (r - 1)]) (A.scale t.1 i)
        have hX : Tendsto X
            (Hilbert16.Blueprint.backgroundVariationFilter m M) atTop :=
          (tendsto_exp_iterate (A.diverges i) (2 * (r - 1))).comp
            (background_time_tendsto m M)
        have htail : ∀ j : Fin m,
            ∀ᶠ t : ℕ × Space m in Hilbert16.Blueprint.backgroundVariationFilter m M,
              i < j → V.scale t.1 t.2 j ≤ X t := by
          intro j
          by_cases hij : i < j
          · have hsmaller : m - j.val < r := by have hj := j.isLt; omega
            have hcount : 2 * (m - j.val) ≤ 2 * (r - 1) := by
              have hcount' : m - j.val ≤ r - 1 := by omega
              exact Nat.mul_le_mul_left 2 hcount'
            have hbound := ih (m - j.val) hsmaller j rfl
            have horderTime : ∀ᶠ q in atTop, A.scale q j ≤ A.scale q i := by
              filter_upwards [(A.hierarchy i j hij).eventually
                (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with q hq
              simpa only [one_mul] using
                ((div_lt_iff₀ (A.positive q i)).mp hq).le
            have horder := (background_time_tendsto m M).eventually horderTime
            filter_upwards [hbound, horder] with t ht hord
            intro _
            exact (ht.trans ((Real.exp_monotone.iterate
              (2 * (m - j.val))) hord)).trans
              (exp_iterate_mono_count (A.scale t.1 i) hcount)
          · exact Eventually.of_forall fun _ h => (hij h).elim
        let C : ℝ := ∑ j, |F.coefficient i j|
        have hlarge := eventually_affine_le_exp hX C M hM
        filter_upwards [Filter.eventually_all.mpr htail, background_box_eventually m M,
          hX.eventually_ge_atTop 1, hlarge] with t ht hb hXt hlarge
        have hsum : (∑ j, F.coefficient i j * V.scale t.1 t.2 j) ≤ C * X t := by
          calc
            (∑ j, F.coefficient i j * V.scale t.1 t.2 j) ≤
                ∑ j, |F.coefficient i j| * X t := by
              apply Finset.sum_le_sum
              intro j _
              by_cases hij : i < j
              · exact (mul_le_mul_of_nonneg_right (le_abs_self _)
                    (V.positive t.1 t.2 j).le).trans
                  (mul_le_mul_of_nonneg_left (ht j hij) (abs_nonneg _))
              · simp only [F.triangular i j (le_of_not_gt hij), abs_zero, zero_mul, le_rfl]
            _ = C * X t := (Finset.sum_mul _ _ _).symm
        have hlog : Real.log (V.scale t.1 t.2 i) ≤ Real.exp (X t) := by
          rw [V.dependent t.1 t.2 i hfree]
          exact (add_le_add hsum ((le_abs_self _).trans (hb i))).trans hlarge
        rw [show 2 * r = 2 + 2 * (r - 1) by omega, Function.iterate_add_apply]
        change V.scale t.1 t.2 i ≤ Real.exp (Real.exp (X t))
        calc
          V.scale t.1 t.2 i = Real.exp (Real.log (V.scale t.1 t.2 i)) :=
            (Real.exp_log (V.positive t.1 t.2 i)).symm
          _ ≤ Real.exp (Real.exp (X t)) := Real.exp_le_exp.mpr hlog
  exact aux (m - i.val) i rfl

private theorem sameHeight_of_mutual_envelopes {m k : ℕ} {F : FlagSignature m k}
    (A B : FlagSequence F)
    (hAB : ∀ i, ∃ N : ℕ, ∀ᶠ q in atTop,
      A.scale q i ≤ (Real.exp^[N]) (B.scale q i))
    (hBA : ∀ i, ∃ N : ℕ, ∀ᶠ q in atTop,
      B.scale q i ≤ (Real.exp^[N]) (A.scale q i))
    (i j : Fin m) (h : SameHeight B i j) : SameHeight A i j := by
  have bound (i j : Fin m)
      (hij : ∃ N : ℕ, ∀ᶠ q in atTop,
        B.scale q i ≤ (Real.exp^[N]) (B.scale q j)) :
      ∃ N : ℕ, ∀ᶠ q in atTop,
        A.scale q i ≤ (Real.exp^[N]) (A.scale q j) := by
    obtain ⟨p, hp⟩ := hAB i
    obtain ⟨r, hr⟩ := hBA j
    obtain ⟨s, hs⟩ := hij
    refine ⟨p + (s + r), ?_⟩
    filter_upwards [hp, hs, hr] with q hqp hqs hqr
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    exact hqp.trans ((Real.exp_monotone.iterate p)
      (hqs.trans ((Real.exp_monotone.iterate s) hqr)))
  exact ⟨bound i j h.1, bound j i h.2⟩

private theorem sameHeight_symm {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {i j : Fin m} (h : SameHeight A i j) :
    SameHeight A j i := ⟨h.2, h.1⟩

private theorem sameHeight_transitive {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {i j l : Fin m}
    (hij : SameHeight A i j) (hjl : SameHeight A j l) : SameHeight A i l := by
  constructor
  · obtain ⟨N, hN⟩ := hij.1
    obtain ⟨M, hM⟩ := hjl.1
    refine ⟨N + M, ?_⟩
    filter_upwards [hN, hM] with q hq hq'
    rw [Function.iterate_add_apply]
    exact hq.trans ((Real.exp_monotone.iterate N) hq')
  · obtain ⟨N, hN⟩ := hjl.2
    obtain ⟨M, hM⟩ := hij.2
    refine ⟨N + M, ?_⟩
    filter_upwards [hN, hM] with q hq hq'
    rw [Function.iterate_add_apply]
    exact hq.trans ((Real.exp_monotone.iterate N) hq')

private theorem background_dependent_log_limit {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (V : RealBackgroundVariation A)
    (H : StableBackgroundScales V) (M : ℝ) (hM : 0 ≤ M)
    (i first : Fin m) (hi : i ∉ Set.range F.freeNode)
    (hpositive : 0 < F.coefficient i first)
    (hbefore : ∀ j, j < first → F.coefficient i j = 0) :
    Tendsto (fun t : ℕ × Space m =>
      Real.log (V.scale t.1 t.2 i) / V.scale t.1 t.2 first)
      (Hilbert16.Blueprint.backgroundVariationFilter m M)
      (𝓝 (F.coefficient i first)) := by
  have h := H.affine M hM (F.coefficient i) first (fun t => t.2 i)
    hpositive.ne' hbefore ⟨M, (background_box_eventually m M).mono fun _ hb => hb i⟩
  have heq (t : ℕ × Space m) :
      ((∑ j, F.coefficient i j * V.scale t.1 t.2 j) + t.2 i) /
        (F.coefficient i first * V.scale t.1 t.2 first) =
      (Real.log (V.scale t.1 t.2 i) / V.scale t.1 t.2 first) /
        F.coefficient i first := by
    rw [V.dependent t.1 t.2 i hi]
    field_simp [(hpositive.ne'), (V.positive t.1 t.2 first).ne']
  have h' := h.congr' (Eventually.of_forall heq)
  have h'' : Tendsto
      (fun t =>
        (Real.log (V.scale t.1 t.2 i) / V.scale t.1 t.2 first) /
          F.coefficient i first * F.coefficient i first)
      (Hilbert16.Blueprint.backgroundVariationFilter m M)
      (𝓝 (F.coefficient i first)) := by
    simpa only [one_mul] using h'.mul_const (F.coefficient i first)
  apply h''.congr' (Eventually.of_forall fun t => ?_)
  field_simp [(hpositive.ne'), (V.positive t.1 t.2 first).ne']

private theorem original_dependent_log_limit {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (V : RealBackgroundVariation A)
    (H : StableBackgroundScales V) (M : ℝ) (hM : 0 ≤ M)
    (hbackground : ∀ q i, |A.background q i| ≤ M)
    (i first : Fin m) (hi : i ∉ Set.range F.freeNode)
    (hpositive : 0 < F.coefficient i first)
    (hbefore : ∀ j, j < first → F.coefficient i j = 0) :
    Tendsto (fun q => Real.log (A.scale q i) / A.scale q first)
      atTop (𝓝 (F.coefficient i first)) := by
  have sampling : Tendsto (fun q : ℕ => (q, A.background q)) atTop
      (Hilbert16.Blueprint.backgroundVariationFilter m M) := by
    exact tendsto_id.prodMk
      (tendsto_principal.mpr (Eventually.of_forall hbackground))
  have hvariation := (background_dependent_log_limit V H M hM i first hi
    hpositive hbefore).comp sampling
  have hreeval (q : ℕ) : A.scale q = V.scale q (A.background q) := by
    apply V.unique_scales q (A.background q) (A.scale q)
    · exact A.positive q
    · intro l
      rfl
    · exact A.exact_dependency q
  apply hvariation.congr' (Eventually.of_forall fun q => ?_)
  change Real.log (V.scale q (A.background q) i) /
      V.scale q (A.background q) first = _
  rw [← congrFun (hreeval q) i, ← congrFun (hreeval q) first]

private theorem dependent_leading_sameHeight {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (i first : Fin m) (hafter : i < first)
    (hlog : Tendsto (fun q => Real.log (A.scale q i) / A.scale q first)
      atTop (𝓝 (F.coefficient i first))) : SameHeight A i first := by
  have hexp : Tendsto (fun q => Real.exp (A.scale q first) / A.scale q first)
      atTop atTop := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_exp_div_pow_atTop 1).comp (A.diverges first)
  constructor
  · refine ⟨2, ?_⟩
    filter_upwards [hlog.eventually (gt_mem_nhds (lt_add_one (F.coefficient i first))),
      hexp.eventually_ge_atTop (F.coefficient i first + 1)] with q hq he
    have hlogbound := (div_lt_iff₀ (A.positive q first)).mp hq
    have hexpbound := (le_div_iff₀ (A.positive q first)).mp he
    change A.scale q i ≤ Real.exp (Real.exp (A.scale q first))
    calc
      A.scale q i = Real.exp (Real.log (A.scale q i)) :=
        (Real.exp_log (A.positive q i)).symm
      _ ≤ Real.exp (Real.exp (A.scale q first)) := Real.exp_le_exp.mpr (by linarith)
  · have hratio := (A.hierarchy i first hafter).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    refine ⟨0, ?_⟩
    filter_upwards [hratio] with q hq
    change A.scale q first ≤ A.scale q i
    simpa only [one_mul] using ((div_lt_iff₀ (A.positive q i)).mp hq).le

private theorem log_ratio_zero_of_scale_ratio {ι : Type} {l : Filter ι}
    {x y : ι → ℝ} (hx : ∀ t, 0 < x t)
    (hdiv : Tendsto x l atTop)
    (hratio : Tendsto (fun t => x t / y t) l (𝓝 0)) :
    Tendsto (fun t => Real.log (x t) / y t) l (𝓝 0) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hdiv
  have h' := h.mul hratio
  simp only [mul_zero] at h'
  apply h'.congr' (Eventually.of_forall fun t => ?_)
  change (Real.log (x t) / x t) * (x t / y t) = Real.log (x t) / y t
  field_simp [hx t]
  rw [mul_comm (Real.log (x t)) (x t), mul_div_mul_left _ _ (hx t).ne']

private theorem divergent_log_div_self {ι : Type} {l : Filter ι} {x : ι → ℝ}
    (hx : Tendsto x l atTop) :
    Tendsto (fun t => Real.log (x t) / x t) l (𝓝 0) := by
  simpa only [Function.comp_def, id_eq] using
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx

private theorem bounded_background_saturation_cut {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (hA : Saturated A) (V : RealBackgroundVariation A)
    (H : StableBackgroundScales V) (B : FlagSequence F) (M : ℝ) (hM : 0 ≤ M)
    (hbackgroundA : ∀ q i, |A.background q i| ≤ M)
    (hbackgroundB : ∀ q i, |B.background q i| ≤ M)
    (hscaleB : ∀ q, B.scale q = V.scale q (B.background q))
    (i j : Fin m) (hi : i ∉ Set.range F.freeNode) (hj : j ∈ Set.range F.freeNode)
    (hclass : SameHeight B i j) :
    i < j ∧ Tendsto (fun q => Real.log (B.scale q j) / Real.log (B.scale q i))
      atTop (𝓝 0) := by
  have hfree : ∀ q l, l ∈ Set.range F.freeNode → B.scale q l = A.scale q l := by
    intro q l hl
    obtain ⟨a, rfl⟩ := hl
    calc
      B.scale q (F.freeNode a) = V.scale q (B.background q) (F.freeNode a) :=
        congrFun (hscaleB q) (F.freeNode a)
      _ = A.scale q (F.freeNode a) := V.free_fixed q (B.background q) a
  let VB := B.backgroundVariation
  have hAreevalB (q : ℕ) : A.scale q = VB.scale q (A.background q) := by
    apply VB.unique_scales q (A.background q) (A.scale q)
    · exact A.positive q
    · intro a
      exact (hfree q (F.freeNode a) ⟨a, rfl⟩).symm
    · exact A.exact_dependency q
  have samplingA : Tendsto (fun q : ℕ => (q, A.background q)) atTop
      (Hilbert16.Blueprint.backgroundVariationFilter m M) := by
    exact tendsto_id.prodMk
      (tendsto_principal.mpr (Eventually.of_forall hbackgroundA))
  have samplingB : Tendsto (fun q : ℕ => (q, B.background q)) atTop
      (Hilbert16.Blueprint.backgroundVariationFilter m M) := by
    exact tendsto_id.prodMk
      (tendsto_principal.mpr (Eventually.of_forall hbackgroundB))
  have hAtoB : ∀ l, ∃ N : ℕ, ∀ᶠ q in atTop,
      A.scale q l ≤ (Real.exp^[N]) (B.scale q l) := by
    intro l
    have hN := background_exponential_envelope B VB M hM l
    let N : ℕ := 2 * (m - l.val)
    refine ⟨N, ?_⟩
    have h := samplingA.eventually hN
    filter_upwards [h] with q hq
    have hscale := congrFun (hAreevalB q) l
    simpa only [Function.comp_def, ← hscale] using hq
  have hBtoA : ∀ l, ∃ N : ℕ, ∀ᶠ q in atTop,
      B.scale q l ≤ (Real.exp^[N]) (A.scale q l) := by
    intro l
    have hN := background_exponential_envelope A V M hM l
    let N : ℕ := 2 * (m - l.val)
    refine ⟨N, ?_⟩
    have h := samplingB.eventually hN
    filter_upwards [h] with q hq
    have hscale := congrFun (hscaleB q) l
    simpa only [Function.comp_def, ← hscale] using hq
  have hclassA : SameHeight A i j :=
    sameHeight_of_mutual_envelopes A B hAtoB hBtoA i j hclass
  have hcutA := hA.2 i j hi hj hclassA
  obtain ⟨first, hafter, hpositive, hbefore⟩ := F.leading i hi
  have hAlead := original_dependent_log_limit A V H M hM hbackgroundA
    i first hi hpositive hbefore
  have hBleadVar := background_dependent_log_limit V H M hM
    i first hi hpositive hbefore
  have hBleadComp := hBleadVar.comp samplingB
  have hBlead : Tendsto (fun q => Real.log (B.scale q i) / B.scale q first)
      atTop (𝓝 (F.coefficient i first)) := by
    apply hBleadComp.congr' (Eventually.of_forall fun q => ?_)
    change Real.log (V.scale q (B.background q) i) /
        V.scale q (B.background q) first = _
    rw [← congrFun (hscaleB q) i, ← congrFun (hscaleB q) first]
  have hAleadSame := dependent_leading_sameHeight A i first hafter hAlead
  have hnum : Tendsto (fun q => Real.log (B.scale q j) / B.scale q first)
      atTop (𝓝 0) := by
    rcases lt_trichotomy first j with hfirstj | heq | hjfirst
    · exact log_ratio_zero_of_scale_ratio (fun q => B.positive q j)
        (B.diverges j) (B.hierarchy first j hfirstj)
    · subst j
      exact divergent_log_div_self (B.diverges first)
    · have hfirstClass := sameHeight_transitive (sameHeight_symm hAleadSame) hclassA
      have hfirstFree : first ∈ Set.range F.freeNode := by
        by_contra hn
        have hbad := (hA.2 first j hn hj hfirstClass).1
        exact (lt_asymm hjfirst hbad)
      have hAlogPositive : ∀ᶠ q in atTop, 0 < Real.log (A.scale q i) := by
        filter_upwards [hAlead.eventually
          (lt_mem_nhds (show F.coefficient i first / 2 < F.coefficient i first by linarith))]
          with q hq
        have hmul := (lt_div_iff₀ (A.positive q first)).mp hq
        nlinarith [A.positive q first]
      have hAfirst : Tendsto (fun q => Real.log (A.scale q j) / A.scale q first)
          atTop (𝓝 0) := by
        have h := hcutA.2.mul hAlead
        simp only [zero_mul] at h
        apply h.congr'
        filter_upwards [hAlogPositive] with q hqi
        field_simp [hqi.ne', (A.positive q first).ne']
      have hBfirst : Tendsto (fun q => Real.log (B.scale q j) / B.scale q first)
          atTop (𝓝 0) := by
        have heq (q : ℕ) :
            Real.log (A.scale q j) / A.scale q first =
              Real.log (B.scale q j) / B.scale q first := by
          rw [← hfree q j hj, ← hfree q first hfirstFree]
        exact hAfirst.congr' (Eventually.of_forall heq)
      exact hBfirst
  have hBlogPositive : ∀ᶠ q in atTop, 0 < Real.log (B.scale q i) := by
    filter_upwards [hBlead.eventually
      (lt_mem_nhds (show F.coefficient i first / 2 < F.coefficient i first by linarith))]
      with q hq
    have hmul := (lt_div_iff₀ (B.positive q first)).mp hq
    nlinarith [B.positive q first]
  have hquot := hnum.div hBlead hpositive.ne'
  simp only [zero_div] at hquot
  have hcutB : Tendsto (fun q => Real.log (B.scale q j) / Real.log (B.scale q i))
      atTop (𝓝 0) := by
    have heq (q : ℕ) (hqi : 0 < Real.log (B.scale q i)) :
        ((Real.log (B.scale q j) / B.scale q first) /
          (Real.log (B.scale q i) / B.scale q first)) =
            Real.log (B.scale q j) / Real.log (B.scale q i) := by
      field_simp [hqi.ne', (B.positive q first).ne']
    exact hquot.congr' (hBlogPositive.mono fun q hqi => heq q hqi)
  exact ⟨hcutA.1, hcutB⟩

theorem exists_fixed_ordinary_regime_targets {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) (A : PacketRegimeWitness C)
    (hfreeScale : ∀ x, x ∈ C.realDomain → ∀ l,
      C.realScaleFunction x (F.freeNode l) = x (Fin.natAdd n l))
    (hdepScale : ∀ x, x ∈ C.realDomain → ∀ i, i ∉ Set.range F.freeNode →
      Real.log (C.realScaleFunction x i) =
        ∑ j, F.coefficient i j * C.realScaleFunction x j + C.realBackgroundFunction x i)
    (R : PacketRequest m n k b) (t : Space n) (ht : t ∈ C.ordinaryDomain)
    (hR : (fun j => (t j : ℂ)) ∈ R.ordinary.smaller) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ T : PacketTargets C R,
      ∀ q, T.point q = Fin.append t (packetFreeInput (A.point (s q))) := by
  let points : ℕ → Space (n + k) := fun q =>
    Fin.append t (packetFreeInput (A.point q))
  have hfree (q : ℕ) (j : Fin k) :
      points q (Fin.natAdd n j) = A.point q (Fin.natAdd n j) := by
    simp [points, packetFreeInput]
  have hadm : ∀ q, points q ∈ C.realDomain := by
    intro q
    apply (C.real_domain_product (points q)).2
    constructor
    · simpa [points, Fin.append_left] using ht
    · have hq := ((C.real_domain_product (A.point q)).mp (A.admissible q)).2
      simpa [points, Fin.append_right, packetFreeInput] using hq
  have hArealScale (q : ℕ) (i : Fin m) :
      C.realScaleFunction (A.point q) i = A.flag.scale q i := by
    calc
      C.realScaleFunction (A.point q) i =
          Real.exp (C.realLogarithm (A.point q) (A.admissible q) i).value.re :=
        C.realScale_identity (A.point q) (A.admissible q) i
      _ = A.flag.scale q i := (A.flag_scale q i).symm
  let V := A.flag.backgroundVariation
  have hreeval (q : ℕ) :
      C.realScaleFunction (points q) =
        V.scale q (C.realBackgroundFunction (points q)) := by
    apply V.unique_scales q (C.realBackgroundFunction (points q))
      (C.realScaleFunction (points q))
    · intro i
      rw [C.realScale_identity (points q) (hadm q) i]
      exact Real.exp_pos _
    · intro j
      calc
        C.realScaleFunction (points q) (F.freeNode j) =
            points q (Fin.natAdd n j) := hfreeScale (points q) (hadm q) j
        _ = A.point q (Fin.natAdd n j) := hfree q j
        _ = C.realScaleFunction (A.point q) (F.freeNode j) :=
          (hfreeScale (A.point q) (A.admissible q) j).symm
        _ = A.flag.scale q (F.freeNode j) := hArealScale q (F.freeNode j)
    · exact hdepScale (points q) (hadm q)
  obtain ⟨M, hM, hbound⟩ := C.real_background_bounded
  let background : ℕ → Space m := fun q => C.realBackgroundFunction (points q)
  have hbackgroundBound : ∀ q i, |background q i| ≤ M := by
    intro q i
    have h := hbound (points q) (hadm q) i
    rw [C.realBackground_identity (points q) (hadm q) i] at h
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h
  have hbackgroundNorm : ∀ q, ‖background q‖ ≤ M := by
    intro q
    apply (pi_norm_le_iff_of_nonneg hM.le).2
    intro i
    have h := hbound (points q) (hadm q) i
    rw [C.realBackground_identity (points q) (hadm q) i] at h
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h
  obtain ⟨v, _, s, hs, hconv⟩ :=
    (isCompact_closedBall (0 : Space m) M).tendsto_subseq
      (fun q => show background q ∈ Metric.closedBall 0 M by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hbackgroundNorm q)
  have sampling : Tendsto (fun q : ℕ => (q, background q)) atTop
      (Hilbert16.Blueprint.backgroundVariationFilter m M) := by
    exact tendsto_id.prodMk
      (tendsto_principal.mpr (Eventually.of_forall hbackgroundBound))
  obtain ⟨H⟩ := Hilbert16.Blueprint.Packages.flag_bounded_background_stability_proof
    A.flag A.flag_saturated V
  have hdiv : ∀ i, Tendsto (fun q => C.realScaleFunction (points q) i) atTop atTop := by
    intro i
    have h := (H.divergent M hM.le i).comp sampling
    simpa only [Function.comp_def, background, ← hreeval] using h
  have hhier : ∀ i j, i < j →
      Tendsto (fun q => C.realScaleFunction (points q) j /
        C.realScaleFunction (points q) i) atTop (𝓝 0) := by
    intro i j hij
    have h := (H.separated M hM.le i j hij).comp sampling
    simpa only [Function.comp_def, background, ← hreeval] using h
  let raw : FlagSequence F := {
    scale := fun q i => C.realScaleFunction (points (s q)) i
    positive := by
      intro q i
      rw [C.realScale_identity (points (s q)) (hadm (s q)) i]
      exact Real.exp_pos _
    diverges := fun i => (hdiv i).comp hs.tendsto_atTop
    hierarchy := fun i j hij => (hhier i j hij).comp hs.tendsto_atTop
    background := fun q i => C.realBackgroundFunction (points (s q)) i
    backgroundLimit := v
    background_converges := by
      simpa only [background, Function.comp_def] using hconv
    exact_dependency := fun q i hi => hdepScale (points (s q)) (hadm (s q)) i hi }
  obtain ⟨σ, hσ, hheight⟩ := exists_heightSeparated_subsequence raw
  let subsequence : ℕ → ℕ := fun q => s (σ q)
  have hsubsequence : StrictMono subsequence := hs.comp hσ
  let selected : ℕ → Space (n + k) := fun q => points (subsequence q)
  have hadmSelected : ∀ q, selected q ∈ C.realDomain :=
    fun q => hadm (subsequence q)
  let B : FlagSequence F := raw.reindex σ hσ
  have hBbound : ∀ q i, |B.background q i| ≤ M := by
    intro q i
    dsimp [B, raw, FlagSequence.reindex, background, subsequence]
    exact hbackgroundBound (subsequence q) i
  let regimeFlag := A.flag.reindex subsequence hsubsequence
  have hregimeSaturated : Saturated regimeFlag :=
    A.flag_saturated.reindex subsequence hsubsequence
  let V' := regimeFlag.backgroundVariation
  have hregimeBackgroundBound : ∀ q i, |regimeFlag.background q i| ≤ M := by
    intro q i
    change |A.flag.background (subsequence q) i| ≤ M
    rw [A.flag_background]
    have h := hbound (A.point (subsequence q)) (A.admissible (subsequence q)) i
    have hcoord : |C.realBackgroundFunction (A.point (subsequence q)) i| ≤ M := by
      rw [C.realBackground_identity (A.point (subsequence q))
        (A.admissible (subsequence q)) i] at h
      simpa only [Complex.norm_real, Real.norm_eq_abs] using h
    have hreal :
        (C.realBackground (A.point (subsequence q)) (A.admissible (subsequence q)) i).value.re =
          C.realBackgroundFunction (A.point (subsequence q)) i := by
      simpa using congrArg Complex.re
        (C.realBackground_identity (A.point (subsequence q))
          (A.admissible (subsequence q)) i)
    rw [hreal]
    exact hcoord
  have hselectedFree (q : ℕ) (j : Fin k) :
      C.realScaleFunction (selected q) (F.freeNode j) =
        regimeFlag.scale q (F.freeNode j) := by
    calc
      C.realScaleFunction (selected q) (F.freeNode j) =
          selected q (Fin.natAdd n j) :=
        hfreeScale (selected q) (hadmSelected q) j
      _ = A.point (subsequence q) (Fin.natAdd n j) := by
        simp [selected, points, packetFreeInput]
      _ = C.realScaleFunction (A.point (subsequence q)) (F.freeNode j) :=
        (hfreeScale (A.point (subsequence q)) (A.admissible (subsequence q)) j).symm
      _ = A.flag.scale (subsequence q) (F.freeNode j) :=
        hArealScale (subsequence q) (F.freeNode j)
      _ = regimeFlag.scale q (F.freeNode j) := rfl
  have hselectedReeval (q : ℕ) :
      C.realScaleFunction (selected q) =
        V'.scale q (C.realBackgroundFunction (selected q)) := by
    apply V'.unique_scales q (C.realBackgroundFunction (selected q))
      (C.realScaleFunction (selected q))
    · intro i
      rw [C.realScale_identity (selected q) (hadmSelected q) i]
      exact Real.exp_pos _
    · exact hselectedFree q
    · exact hdepScale (selected q) (hadmSelected q)
  have hBscale (q : ℕ) : B.scale q = V'.scale q (B.background q) := by
    funext i
    dsimp [B, raw, FlagSequence.reindex, selected, subsequence]
    exact congrFun (hselectedReeval q) i
  obtain ⟨H'⟩ := Hilbert16.Blueprint.Packages.flag_bounded_background_stability_proof
    regimeFlag hregimeSaturated V'
  have hsat : Saturated B := by
    refine ⟨hheight, ?_⟩
    intro i j hi hj hclass
    exact (bounded_background_saturation_cut regimeFlag hregimeSaturated V' H' B M
      hM.le hregimeBackgroundBound hBbound hBscale i j hi hj hclass)
  have hscaleTargets (q : ℕ) (i : Fin m) :
      B.scale q i =
        Real.exp (C.realLogarithm (selected q) (hadmSelected q) i).value.re := by
    dsimp [B, raw, FlagSequence.reindex, selected, subsequence]
    exact C.realScale_identity (selected q) (hadmSelected q) i
  have hbackgroundTargets (q : ℕ) (i : Fin m) :
      B.background q i =
        (C.realBackground (selected q) (hadmSelected q) i).value.re := by
    dsimp [B, raw, FlagSequence.reindex, selected, subsequence]
    have h := congrArg Complex.re
      (C.realBackground_identity (selected q) (hadmSelected q) i)
    simpa using h.symm
  have hfit : ∀ q,
      (fun j => (selected q (Fin.castAdd k j) : ℂ)) ∈ R.ordinary.smaller := by
    intro q
    convert hR using 1
    ext j
    simp [selected, subsequence, points]
  let T : PacketTargets C R := {
    firstBand := C.firstBand
    firstBand_zero := C.firstBand_zero
    point := selected
    point_admissible := hadmSelected
    lift := fun q => C.realLift (selected q)
    lift_real := fun _ => rfl
    central := fun q => C.realCentral (selected q) (hadmSelected q)
    logarithm := fun q i => C.realLogarithm (selected q) (hadmSelected q) i
    background := fun q i => C.realBackground (selected q) (hadmSelected q) i
    logarithm_real := fun q i => C.real_logarithm_values _ _ _
    background_real := fun q i => C.real_background_values _ _ _
    ordinary_range := hfit
    flag := B
    flag_saturated := hsat
    flag_scale := hscaleTargets
    flag_background := hbackgroundTargets }
  refine ⟨subsequence, hsubsequence, ⟨T, ?_⟩⟩
  intro q
  rfl

end Hilbert16.PositivePackets
