import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Numerical readiness on the full forward ray -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Numerical rate and gap thresholds have a sufficient strengthening in
the original logarithms and their differences. Once this strengthening
is met on the worked ray it remains ready throughout the later ray.
Source: `02-flags.tex:366–387`; `04-calculus.tex:46–77`. -/
theorem CommonFar.persistent_logarithm_threshold {A : ControlledPacketTests F b R ι}
    {H : RateThreshold m} (common : CommonFar A H) :
    ∃ K : RateThreshold m, CommonFar A K ∧
      ∀ a s, (A.test a).workingAnchor - R.backstep ≤ s → K.Ready (A.test a).path s →
        ∀ t, s ≤ t → K.Ready (A.test a).path t ∧ H.Ready (A.test a).path t := by
  classical
  have room (a : ι) (i : Fin m) (t : ℝ) (late : (A.test a).workingAnchor - R.backstep < t) :
      ((A.test a).geometry.room true i).start < t :=
    (((A.test a).geometry.common_start true i).trans (A.test a).geometry_backstep).trans_lt late
  have extend {a t : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
      (bound : ∀ u, a < u → f u ≤ g u) (ht : a ≤ t) : f t ≤ g t :=
    closure_minimal (fun u hu => bound u hu) (isClosed_le hf hg)
      (show t ∈ closure (Ioi a) by simpa only [closure_Ioi, mem_Ici] using ht)
  have speedContinuous (a : ι) (i : Fin m) : Continuous ((A.test a).path.rate i) :=
    ((A.test a).path.referenceLog_smooth i).continuous_deriv (by simp)
  have monotoneLog (a : ι) (i : Fin m) :
      MonotoneOn ((A.test a).path.referenceLog i) (Ici ((A.test a).workingAnchor - R.backstep)) := by
    let O := A.test a
    apply StrictMonoOn.monotoneOn
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (O.path.referenceLog_smooth i).continuous.continuousOn ?_
    intro t ht
    rw [interior_Ici] at ht
    exact O.geometry.rates_positive true i t (room a i t ht)
  have monotoneGap (a : ι) {i j : Fin m} (order : i < j) :
      MonotoneOn (fun t => (A.test a).path.referenceLog i t - (A.test a).path.referenceLog j t)
        (Ici ((A.test a).workingAnchor - R.backstep)) := by
    let O := A.test a
    have differentiable (l : Fin m) (t : ℝ) :
        HasDerivAt (O.path.referenceLog l) (O.path.rate l t) t :=
      ((O.path.referenceLog_smooth l).differentiable (by simp) t).hasDerivAt
    apply StrictMonoOn.monotoneOn
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (((O.path.referenceLog_smooth i).continuous.sub (O.path.referenceLog_smooth j).continuous).continuousOn) ?_
    intro t ht
    rw [interior_Ici] at ht
    have gapDerivative : HasDerivAt (fun u => O.path.referenceLog i u - O.path.referenceLog j u)
        (O.path.rate i t - O.path.rate j t) t := (differentiable i t).sub (differentiable j t)
    rw [gapDerivative.deriv]
    exact sub_pos.mpr (O.geometry.real_rate_order true i i j t (room a i t ht) order)
  let persists (e : RateExpression m × ℝ) : Prop :=
    RateGapExpression e.1 ∧ ∀ a s t, (A.test a).workingAnchor - R.backstep ≤ s →
      s ≤ t → e.1.eval (A.test a).path s ≤ e.1.eval (A.test a).path t
  let pays (e k : RateExpression m × ℝ) : Prop :=
    ∀ a t, (A.test a).workingAnchor - R.backstep ≤ t →
      k.2 ≤ k.1.eval (A.test a).path t → e.2 ≤ e.1.eval (A.test a).path t
  have logPersists (i : Fin m) (c : ℝ) : persists (.logarithm i, c) := by
    refine ⟨Or.inl ⟨i, rfl⟩, fun a s t start later => ?_⟩
    exact monotoneLog a i start (start.trans later) later
  let gap (i j : Fin m) : RateExpression m := .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j))
  have gapPersists {i j : Fin m} (order : i < j) (c : ℝ) : persists (gap i j, c) := by
    refine ⟨Or.inr (Or.inr (Or.inl ⟨i, j, order, rfl⟩)), fun a s t start later => ?_⟩
    simpa only [gap, RateExpression.eval, neg_one_mul, sub_eq_add_neg] using
      monotoneGap a order start (start.trans later) later
  have cost (a : ι) (x : ℝ) : x * (A.test a).geometry.constant ≤ A.commonBound * max 0 x := calc
    _ ≤ max 0 x * (A.test a).geometry.constant :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (A.test a).geometry.constant_positive.le
    _ ≤ max 0 x * A.commonBound := mul_le_mul_of_nonneg_left (A.geometry_bound a) (le_max_left _ _)
    _ = _ := mul_comm _ _
  have supply (e : {e // e ∈ H.comparisons}) :
      ∃ k : RateExpression m × ℝ, persists k ∧ pays e.1 k := by
    rcases e with ⟨⟨expression, cutoff⟩, member⟩
    rcases common (expression, cutoff) member with
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, order, rfl⟩ | ⟨i, j, order, rfl⟩
    · exact ⟨_, logPersists i cutoff, fun _ _ _ ready => ready⟩
    · refine ⟨_, logPersists i (A.commonBound * max 0 cutoff), fun a t late ready => ?_⟩
      exact ((le_div_iff₀ (A.test a).geometry.constant_positive).mpr ((cost a cutoff).trans ready)).trans
        (extend (((A.test a).path.referenceLog_smooth i).continuous.div_const _) (speedContinuous a i)
          (fun u hu => ((A.test a).geometry.real_rate_bounds true i i u (room a i u hu)).1) late)
    · exact ⟨_, gapPersists order cutoff, fun _ _ _ ready => ready⟩
    · refine ⟨_, gapPersists order (A.commonBound * max 0 cutoff), fun a t late ready => ?_⟩
      have gapReady : A.commonBound * max 0 cutoff ≤
          (A.test a).path.referenceLog i t - (A.test a).path.referenceLog j t := by
        simpa only [gap, RateExpression.eval, neg_one_mul, sub_eq_add_neg] using ready
      have lower : ((A.test a).path.referenceLog i t - (A.test a).path.referenceLog j t) /
          (A.test a).geometry.constant ≤ (A.test a).path.rate i t - (A.test a).path.rate j t :=
        extend (f := fun u => ((A.test a).path.referenceLog i u - (A.test a).path.referenceLog j u) /
            (A.test a).geometry.constant) ((((A.test a).path.referenceLog_smooth i).continuous.sub
            ((A.test a).path.referenceLog_smooth j).continuous).div_const _)
          ((speedContinuous a i).sub (speedContinuous a j))
          (fun u hu => ((A.test a).geometry.real_gap_bounds true i i j u (room a i u hu) order).1) late
      have speed := ((le_div_iff₀ (A.test a).geometry.constant_positive).mpr
        ((cost a cutoff).trans gapReady)).trans lower
      simpa only [RateExpression.eval, neg_one_mul, sub_eq_add_neg] using speed
  let chosen (e : {e // e ∈ H.comparisons}) := (supply e).choose
  let K : RateThreshold m := ⟨H.comparisons.attach.map chosen⟩
  refine ⟨K, ?_, ?_⟩
  · intro k hk
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
    exact (supply e).choose_spec.1.1
  intro a s start atStart t later
  have onTail : K.Ready (A.test a).path t := by
    intro k hk
    obtain ⟨e, hm, eq⟩ := List.mem_map.mp hk
    subst k
    exact (atStart _ (List.mem_map.mpr ⟨e, hm, rfl⟩)).trans
      ((supply e).choose_spec.1.2 a s t start later)
  refine ⟨onTail, ?_⟩
  intro e he
  let entry : {e // e ∈ H.comparisons} := ⟨e, he⟩
  have mem : chosen entry ∈ K.comparisons :=
    List.mem_map.mpr ⟨entry, List.mem_attach _ _, rfl⟩
  exact (supply entry).choose_spec.2 a t (start.trans later) (onTail _ mem)

/-- On each tested ray the sufficient numerical comparisons choose
a least ready column. Every later column pays the original request's
threshold, with the same comparisons for the whole family.
Source: `04-calculus.tex:46–77`. -/
theorem CommonFar.first_persistent_column {A : ControlledPacketTests F b R ι}
    {H : RateThreshold m} (common : CommonFar A H) :
    ∃ K : RateThreshold m, CommonFar A K ∧
      ∀ a, ∃ s : ℝ, (A.test a).workingAnchor - R.backstep ≤ s ∧ K.Ready (A.test a).path s ∧
        (∀ t, (A.test a).workingAnchor - R.backstep ≤ t → K.Ready (A.test a).path t → s ≤ t) ∧
        ∀ t, s ≤ t → K.Ready (A.test a).path t ∧ H.Ready (A.test a).path t := by
  obtain ⟨K, hK, persistent⟩ := common.persistent_logarithm_threshold
  refine ⟨K, hK, ?_⟩
  intro a
  let T := A.test a
  let first := T.workingAnchor - R.backstep
  let S := {u | first ≤ u ∧ K.Ready T.path u}
  have velocity (i : Fin m) : Continuous (T.path.rate i) :=
    (T.path.referenceLog_smooth i).continuous_deriv (by simp)
  have continuousExpression {e : RateExpression m} (shape : RateGapExpression e) :
      Continuous (e.eval T.path) := by
    rcases shape with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩
    · exact (T.path.referenceLog_smooth i).continuous
    · exact velocity i
    · exact (T.path.referenceLog_smooth i).continuous.add
        (continuous_const.mul (T.path.referenceLog_smooth j).continuous)
    · exact (velocity i).add (continuous_const.mul (velocity j))
  have readyClosed : IsClosed {u | K.Ready T.path u} := by
    have eq : {u | K.Ready T.path u} = ⋂ e ∈ {e | e ∈ K.comparisons}, {u | e.2 ≤ e.1.eval T.path u} := by
      ext u
      simp only [mem_setOf_eq, mem_iInter, RateThreshold.Ready]
    rw [eq]
    exact isClosed_biInter fun e mem => isClosed_le continuous_const (continuousExpression (hK e mem))
  have closed : IsClosed S := isClosed_Ici.inter readyClosed
  have nonempty : S.Nonempty :=
    ((eventually_ge_atTop first).and (hK.eventually_ready a)).exists
  have lower : BddBelow S := ⟨first, fun _ hs => hs.1⟩
  have minimum : sInf S ∈ S := closed.csInf_mem nonempty lower
  exact ⟨sInf S, minimum.1, minimum.2, fun t start ready => csInf_le lower ⟨start, ready⟩,
    persistent a (sInf S) minimum.1 minimum.2⟩

#print axioms CommonFar.persistent_logarithm_threshold
#print axioms CommonFar.first_persistent_column

end Hilbert16.CleanRoom
