import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.Blocks
import Hilbert16.FlagPaths.ConstructionLimits
import Hilbert16.FlagPaths.FamilyCapControl
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.RealCap
import Hilbert16.FlagPaths.RealClasses
import Hilbert16.FlagPaths.RealFree
import Hilbert16.FlagPaths.RealPaths
import Hilbert16.FlagPaths.Rules
/-! # The common cap comparison for families following explicit paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.FamilyCapControl

open Set Filter Hilbert16.FlagPaths
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {T : ι → PacketTest F n b R}
  {A : FlagSequence F} {B : ℝ} {X : ExplicitFlagPaths A B} {q : ι → ℕ}

/-- A fixed earlier construction path has an exponentially small
normalized input on its tail. The threshold is chosen once for every
occurrence of that path in the family.
Source: 02-flags.tex:288–322,470–487 and 04-calculus.tex:46–57. -/
private theorem repeated_input (same : ∀ i, (T i).path.freeLog = (X.path (q i)).freeLog)
    (r : ℕ) (c : Fin k) (x a : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ u in atTop, ∀ i, q i = r → (T i).workingAnchor - R.backstep < u →
      expGap x a u ≤ ε * Real.exp ((T i).path.referenceLog (F.freeNode c) u) := by
  by_cases occurs : ∃ i, q i = r
  · obtain ⟨i₀, hi⟩ := occurs
    let P := (T i₀).path
    have clock : ∀ᶠ u in atTop, Real.exp u ≤ P.referenceLog (F.freeNode c) u := by
      have le : F.freeNode c ≤ P.smallestNode := by
        have h := P.smallest_last
        rw [Fin.le_def]
        omega
      rcases le.eq_or_lt with eq | lt
      · filter_upwards [eventually_gt_atTop P.start] with u hu
        rw [eq, P.smallest_log u hu]
      · filter_upwards [eventually_gt_atTop P.start,
          ((T i₀).geometry.gap_diverges _ _ lt).eventually_ge_atTop 0] with u hu h
        rw [← P.smallest_log u hu]
        exact sub_nonneg.mp h
    filter_upwards [clock, eventually_gt_atTop P.start, Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (x / Real.exp a / ε))] with u hu hp bound
    intro i hi' after
    have later := (T i).geometry.path_start.trans_lt ((T i).geometry_backstep.trans_lt after)
    have lower : Real.exp u ≤ (T i).path.referenceLog (F.freeNode c) u := by
      rw [(T i).path.free_agreement c u later, same i, hi', ← hi, ← same i₀,
        ← P.free_agreement c u hp]
      exact hu
    have base : x / Real.exp a ≤ ε * Real.exp u := by
      rw [mul_comm ε]
      exact (div_le_iff₀ pos).mp bound
    calc
      expGap x a u = (x / Real.exp a) * Real.exp u := by rw [expGap, Real.exp_sub]; ring
      _ ≤ ε * Real.exp u * Real.exp u :=
        mul_le_mul_of_nonneg_right base (Real.exp_pos _).le
      _ = ε * Real.exp u ^ 2 := by ring
      _ ≤ ε * Real.exp (Real.exp u) :=
        mul_le_mul_of_nonneg_left (sq_le_exp (Real.exp_pos _).le) pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr lower) pos.le
  · exact Eventually.of_forall fun _ i hi => (occurs ⟨i, hi⟩).elim

/-- Estimate an individual capped increment on the actual tested path.
The tuning bounds the late members uniformly. A finite maximum suffices
for the initial construction indices, even when they are repeated.
Source: 02-flags.tex:305–322,426–447,470–487 and 04-calculus.tex:46–57. -/
private theorem explicit_pair (same : ∀ i, (T i).path.freeLog = (X.path (q i)).freeLog)
    (early : ∀ i, (X.path (q i)).start < (T i).workingAnchor - R.backstep)
    {l r c : Fin k} {d : Fin m}
    (link : (F.freeNode r).val = (F.freeNode l).val + 1)
    (owner : CapOwner A (F.freeNode l) d c) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ u in atTop, ∀ i, (T i).workingAnchor - R.backstep < u →
      (T i).path.referenceLog (F.freeNode l) u - (T i).path.referenceLog (F.freeNode r) u ≤
        ε * Real.exp ((T i).path.referenceLog (F.freeNode c) u) ∧
      (T i).path.rate (F.freeNode l) u - (T i).path.rate (F.freeNode r) u ≤
        ε * Real.exp ((T i).path.referenceLog (F.freeNode c) u) * (T i).path.rate (F.freeNode c) u := by
  let x (j : ℕ) := capInput (gapAt A (X.subsequence j) (F.freeNode l) (F.freeNode r))
    (X.tuning j l * A.scale (X.subsequence j) (F.freeNode c))
  obtain ⟨N, late⟩ := eventually_atTop.mp ((X.tuning_zero l).eventually (gt_mem_nhds pos))
  have init := eventually_all.mpr fun j : Fin N =>
    repeated_input same j.val c (x j.val) (X.path j.val).anchor pos
  filter_upwards [init, eventually_ge_atTop (0 : ℝ)] with u h hu
  intro i after
  let P := (T i).path
  let Q := X.path (q i)
  let g := capFun (x (q i)) Q.anchor (X.tuning (q i) l) (P.referenceLog (F.freeNode c))
  have rule := rule_capped (X.rules (q i) l) link owner
  have hx : 0 < x (q i) := rule.input_pos
  have room : ((T i).geometry.room true (F.freeNode l)).start < u :=
    ((T i).geometry.common_start true _).trans_lt ((T i).geometry_backstep.trans_lt after)
  have slope : 1 ≤ P.rate (F.freeNode c) u :=
    (Real.one_le_exp_iff.mpr hu).trans ((T i).geometry.rate_ge_exp true _ _ room)
  have old := (early i).trans after
  rw [(T i).geometry.common_start] at room
  have path : P.start < u := (T i).geometry.path_start.trans_lt room
  have eq : P.referenceLog (F.freeNode l) =ᶠ[𝓝 u]
      fun v => P.referenceLog (F.freeNode r) v + g v := by
    filter_upwards [lt_mem_nhds old, lt_mem_nhds path] with v hv hv'
    have real (j : Fin k) : Q.freeLog v j = (P.referenceLog (F.freeNode j) v : ℂ) := by
      change (X.path (q i)).freeLog v j = _
      rw [← same i]
      apply Complex.ext
      · exact (P.free_agreement j v hv').symm
      · exact P.freeLog_real v hv' j
    have H := rule.formula (v : ℂ) (Q.ray _ hv)
    dsimp only at H
    rw [real l, real r, real c] at H
    apply Complex.ofReal_injective
    rw [H]
    unfold g capFun x capInput expGap
    push_cast
    rfl
  have val : g u ≤ ε * Real.exp (P.referenceLog (F.freeNode c) u) := by
    by_cases small : q i < N
    · exact (capFun_le_left hx rule.tuning_pos u).trans (h ⟨q i, small⟩ i rfl after)
    · exact (capFun_le_right hx rule.tuning_pos u).trans
        (mul_le_mul_of_nonneg_right (late (q i) (le_of_not_gt small)).le (Real.exp_pos _).le)
  have sm (j) : Smooth (P.referenceLog j) :=
    fun a => (P.referenceLog_smooth j).of_le (by exact_mod_cast le_top)
  have gs : Smooth g := capFun_smooth hx rule.tuning_pos (sm _)
  have gd : deriv g u ≤ g u * P.rate (F.freeNode c) u :=
    (capFun_deriv_bounds hx rule.tuning_pos (sm _) slope).2
  change P.referenceLog _ _ - P.referenceLog _ _ ≤ _ ∧ P.rate _ _ - P.rate _ _ ≤ _
  constructor
  · rw [eq.self_of_nhds, add_sub_cancel_left]
    exact val
  · unfold FreePath.rate
    rw [eq.deriv_eq, deriv_add_smooth (sm _) gs, add_sub_cancel_left]
    exact gd.trans (mul_le_mul_of_nonneg_right val (zero_le_one.trans slope))

/-- The selected tests follow a reindexing of an explicit construction.
The ordinary determinations may vary. Every free path has already started
at the left endpoint of the prescribed interval.
Source: 02-flags.tex:288–322,470–493, 03-separation.tex:91–112 and
04-calculus.tex:46–57,785–786. -/
theorem of_explicit (sat : Saturated A) (X : ExplicitFlagPaths A B)
    (T : ι → PacketTest F n b R) (q : ι → ℕ)
    (same : ∀ i, (T i).path.freeLog = (X.path (q i)).freeLog)
    (early : ∀ i, (X.path (q i)).start < (T i).workingAnchor - R.backstep) :
    FamilyCapControl T := by
  refine of_gt fun d e j next lt lead run => ?_
  obtain ⟨c, rfl⟩ := run j lt.le le_rfl
  have aux : ∀ t : ℕ, ∀ a : Fin m, e ≤ a → a.val + t = (F.freeNode c).val →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, ∀ i, (T i).workingAnchor - R.backstep < u →
        (T i).path.referenceLog a u - (T i).path.referenceLog (F.freeNode c) u ≤
          ε * Real.exp ((T i).path.referenceLog (F.freeNode c) u) ∧
        (T i).path.rate a u - (T i).path.rate (F.freeNode c) u ≤
          ε * Real.exp ((T i).path.referenceLog (F.freeNode c) u) * (T i).path.rate (F.freeNode c) u := by
    intro t
    induction t with
    | zero =>
      intro a _ h ε pos
      have eq : a = F.freeNode c := Fin.ext (by omega)
      refine Eventually.of_forall fun u i hu => ?_
      have rate := (T i).geometry.rates_positive true (F.freeNode c) u
        (((T i).geometry.common_start true _).trans_lt ((T i).geometry_backstep.trans_lt hu))
      rw [eq, sub_self, sub_self]
      constructor <;> positivity
    | succ t ih =>
      intro a ha h ε pos
      have ac : a < F.freeNode c := Fin.lt_def.mpr (by omega)
      let b' : Fin m := ⟨a.val + 1, by omega⟩
      have hb : b'.val = a.val + 1 := rfl
      have eb : e ≤ b' := ha.trans (Fin.le_def.mpr (by omega))
      have bc : b' ≤ F.freeNode c := Fin.le_def.mpr (by omega)
      obtain ⟨l, hl⟩ := run a ha ac.le
      obtain ⟨r, hr⟩ := run b' eb bc
      have link : (F.freeNode r).val = (F.freeNode l).val + 1 := by rw [hl, hr, hb]
      have owner := capOwner_of_between sat lead.1 next (run e le_rfl lt.le) lead
        (show d < F.freeNode l by rw [hl]; exact lt_of_lt_of_le (Fin.lt_def.mpr (by omega)) ha)
        (by rwa [hl])
      have step := explicit_pair same early link owner (half_pos pos)
      rw [hl, hr] at step
      filter_upwards [step, ih b' eb (by omega) _ (half_pos pos)] with u left right
      intro i hu
      obtain ⟨vl, dl⟩ := left i hu
      obtain ⟨vr, dr⟩ := right i hu
      constructor
      · linarith only [vl, vr]
      · linarith only [dl, dr]
  intro ε pos
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (aux ((F.freeNode c).val - e.val) e le_rfl (by rw [Fin.lt_def] at lt; omega) ε pos)
  exact ⟨U, fun i u hu => hU u hu i⟩

end Hilbert16.Blueprint.FamilyCapControl
