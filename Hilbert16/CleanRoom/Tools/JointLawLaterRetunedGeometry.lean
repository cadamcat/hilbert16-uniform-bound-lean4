import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Tools.JointLawRetunedAngularGeometry
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreePath
import Hilbert16.CleanRoom.Tools.JointLawRetunedFreeRules
/-! # Angular rooms for a later tuning anchor

A free path moved to a later tuning anchor expresses the uncapped amplitudes of its free nodes at the new anchor, as the
free rules force; the other amplitudes stay. Its angular geometry keeps the constant, the rooms and all contours: the
upper exceptional bound only gets weaker, and the lower one follows from the gap of an uncapped free node to a later node,
read with the constant of the geometry, once the new anchor lies at least two past the origin.
Source: `02-flags.tex:288–336,429–487,793–834`; `03-separation.tex:91–112,1092–1103`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

open Classical in
/-- The uncapped amplitudes at a later anchor: those of the free nodes are carried to the new anchor, the others stay.
Source: `02-flags.tex:288–336,429–487`. -/
def FreePath.freeAmplitudes (P : FreePath F) (a : ℝ) : Fin m → Option ℝ := fun j =>
  if j ∈ Set.range F.freeNode then (P.uncappedAnchor j).map (fun c => c * Real.exp (a - P.anchor)) else
    P.uncappedAnchor j

theorem FreePath.freeAmplitudes_positive (P : FreePath F) (a : ℝ) :
    ∀ i c, P.freeAmplitudes a i = some c → 0 < c := by
  classical
  intro j x value
  unfold FreePath.freeAmplitudes at value
  split_ifs at value
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp value
    exact mul_pos (P.uncapped_positive j c hc) (Real.exp_pos _)
  · exact P.uncapped_positive j x value

/-- A free path moved to another tuning anchor, with the uncapped amplitudes of its free nodes expressed there.
Source: `02-flags.tex:288–336,429–487`. -/
def FreePath.retuneFree (P : FreePath F) (a : ℝ) (after : P.start < a) : FreePath F :=
  P.withTuning a after (P.freeAmplitudes a) (P.freeAmplitudes_positive a)

theorem FreePath.retuneFree_uncapped_free (P : FreePath F) (a : ℝ) (after : P.start < a) (l : Fin k) :
    (P.retuneFree a after).uncappedAnchor (F.freeNode l) = (P.retune a after).uncappedAnchor (F.freeNode l) := by
  classical
  change P.freeAmplitudes a (F.freeNode l) = _
  unfold FreePath.freeAmplitudes
  rw [if_pos ⟨l, rfl⟩]
  rfl

theorem FreePath.retuneFree_uncapped_other (P : FreePath F) (a : ℝ) (after : P.start < a) {i : Fin m}
    (other : i ∉ Set.range F.freeNode) : (P.retuneFree a after).uncappedAnchor i = P.uncappedAnchor i := by
  classical
  change P.freeAmplitudes a i = _
  unfold FreePath.freeAmplitudes
  rw [if_neg other]

/-- The free rules do not read the amplitudes of the other nodes. -/
theorem GlobalFreeNodeRule.retuneFree {A : FlagSequence F} {q : ℕ} {B : ℝ} {tuning : Fin k → ℝ} {l : Fin k} {a : ℝ}
    {after : P.start < a} (h : GlobalFreeNodeRule A q (P.retune a after) B tuning l) :
    GlobalFreeNodeRule A q (P.retuneFree a after) B tuning l := by
  have same := P.retuneFree_uncapped_free a after l
  unfold GlobalFreeNodeRule at h ⊢
  rw [same]
  exact h

/-- A later tuning anchor keeps the free rules. Source: `02-flags.tex:288–336,429–487`. -/
theorem FollowsFreeRules.retuneFree (rules : FollowsFreeRules P) (a : ℝ) (after : P.start < a) :
    FollowsFreeRules (P.retuneFree a after) := by
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  obtain ⟨A', B', selected⟩ := exists_retunedRules rule a after
  exact ⟨A', q, B', tuning, fun l => (selected l).retuneFree⟩

/-- A later tuning anchor keeps the tunings. Source: `02-flags.tex:305–336,793–835`. -/
theorem TunedFreeRules.retuneFree (rules : TunedFreeRules P) (a : ℝ) (after : P.start < a) :
    TunedFreeRules (P.retuneFree a after) := by
  obtain ⟨A, q, B, tuning, rule, small⟩ := rules
  obtain ⟨A', B', selected⟩ := exists_retunedRules rule a after
  exact ⟨A', q, B', tuning, fun l => (selected l).retuneFree, small⟩

/-- A later tuning anchor keeps the explicit rules down to the same cut: the column of the tunings moves with the anchor
and stays where it was. Source: `02-flags.tex:288–336,429–487`. -/
theorem ExplicitRulesTo.retuneFree {cut : ℝ} (rules : ExplicitRulesTo P cut) (a : ℝ) (after : P.start < a) :
    ExplicitRulesTo (P.retuneFree a after) cut := by
  obtain ⟨A, q, B, tuning, rule, small, marks, low, column⟩ := rules
  obtain ⟨A', selected⟩ := exists_retunedRules_shift rule a after
  refine ⟨A', q, B + a - P.anchor, tuning, fun l => (selected l).retuneFree, small, fun i other => ?_,
    fun l u later forward => ?_, ?_⟩
  · rw [P.retuneFree_uncapped_other a after other]
    exact marks i other
  · change P.start < u at later
    change a - (B + a - P.anchor) ≤ u at forward
    change P.referenceLog (F.freeNode l) (a - (B + a - P.anchor)) ≤ P.referenceLog (F.freeNode l) u
    rw [show a - (B + a - P.anchor) = P.anchor - B by ring] at forward ⊢
    exact low l u later forward
  · change a - (B + a - P.anchor) ≤ cut
    linarith

theorem FreePath.exceptional_of_none {i : Fin m} (h : P.uncappedAnchor i = none) : P.exceptional i = 1 := by
  unfold FreePath.exceptional
  rw [h]

theorem FreePath.exceptional_of_some {i : Fin m} {c : ℝ} (h : P.uncappedAnchor i = some c) :
    P.exceptional i = Real.log (2 + c) := by
  unfold FreePath.exceptional
  rw [h]

theorem FreePath.retuneFree_exceptional_none (P : FreePath F) (a : ℝ) (after : P.start < a) {i : Fin m}
    (h : P.uncappedAnchor i = none) : (P.retuneFree a after).exceptional i = 1 := by
  classical
  apply FreePath.exceptional_of_none
  change P.freeAmplitudes a i = none
  unfold FreePath.freeAmplitudes
  split_ifs <;> simp [h]

theorem FreePath.retuneFree_exceptional_other (P : FreePath F) (a : ℝ) (after : P.start < a) {i : Fin m}
    (other : i ∉ Set.range F.freeNode) : (P.retuneFree a after).exceptional i = P.exceptional i := by
  unfold FreePath.exceptional
  rw [P.retuneFree_uncapped_other a after other]

theorem FreePath.retuneFree_exceptional_free (P : FreePath F) (a : ℝ) (after : P.start < a) {l : Fin k} {c : ℝ}
    (h : P.uncappedAnchor (F.freeNode l) = some c) :
    (P.retuneFree a after).exceptional (F.freeNode l) = Real.log (2 + c * Real.exp (a - P.anchor)) := by
  apply FreePath.exceptional_of_some
  rw [P.retuneFree_uncapped_free a after l]
  change (P.uncappedAnchor (F.freeNode l)).map (fun c => c * Real.exp (a - P.anchor)) = _
  rw [h]
  rfl

/-- A later tuning anchor does not lower an exceptional height. -/
theorem FreePath.exceptional_le_retuneFree (P : FreePath F) (a : ℝ) (after : P.start < a) (later : P.anchor ≤ a)
    (i : Fin m) : P.exceptional i ≤ (P.retuneFree a after).exceptional i := by
  by_cases free : i ∈ Set.range F.freeNode
  · obtain ⟨l, rfl⟩ := free
    cases h : P.uncappedAnchor (F.freeNode l) with
    | none => rw [FreePath.exceptional_of_none h, P.retuneFree_exceptional_none a after h]
    | some c =>
      rw [FreePath.exceptional_of_some h, P.retuneFree_exceptional_free a after h]
      have c0 := P.uncapped_positive _ c h
      have grow : 1 ≤ Real.exp (a - P.anchor) := Real.one_le_exp (by linarith)
      exact Real.log_le_log (by linarith) (by nlinarith)
  · rw [P.retuneFree_exceptional_other a after free]

theorem FreePath.rate_smallest_eq (P : FreePath F) {u : ℝ} (hu : P.start < u) :
    P.rate P.smallestNode u = Real.exp u := by
  have heq : P.referenceLog P.smallestNode =ᶠ[nhds u] Real.exp := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact P.smallest_log v hv
  simpa only [FreePath.rate, Real.deriv_exp] using heq.deriv_eq

theorem iterate_complex_exp_ofReal (n : ℕ) (y : ℝ) : (Complex.exp^[n]) (y : ℂ) = ((Real.exp^[n] y : ℝ) : ℂ) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← Complex.ofReal_exp]
    exact ih _

theorem le_iterate_exp (n : ℕ) (y : ℝ) : y ≤ (Real.exp^[n]) y := by
  induction n generalizing y with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (by linarith [Real.add_one_le_exp y] : y ≤ Real.exp y).trans (ih _)

/-- At a free node with an uncapped amplitude, the rate is at least the clock plus the amplitude term read with the
constant of the geometry. Source: `02-flags.tex:288–336,429–487`. -/
theorem AngularGeometry.uncapped_rate_lower (G : AngularGeometry P) (rules : FollowsFreeRules P) {l : Fin k} {c : ℝ}
    (h : P.uncappedAnchor (F.freeNode l) = some c) {sign : Bool} {j : Fin m} {u : ℝ}
    (past : (G.room sign j).start < u) :
    Real.exp u + c * Real.exp (u - P.anchor) / G.constant ≤ P.rate (F.freeNode l) u := by
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  have start : P.start < u := by
    have := G.common_start sign j
    have := G.path_start
    linarith
  have real (z : ℝ) (hz : P.start < z) (l' : Fin k) :
      P.freeLog (z : ℂ) l' = ((P.referenceLog (F.freeNode l') z : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, P.free_agreement l' z hz]
    · rw [Complex.ofReal_im, P.freeLog_real z hz l']
  have expTerm (x : ℝ) : ((x : ℂ) * Complex.exp ((u : ℂ) - (P.anchor : ℂ))).re = x * Real.exp (u - P.anchor) := by
    rw [show (u : ℂ) - (P.anchor : ℂ) = ((u - P.anchor : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  obtain ⟨t, later, gap⟩ : ∃ t : Fin m, F.freeNode l < t ∧
      c * Real.exp (u - P.anchor) ≤ P.referenceLog (F.freeNode l) u - P.referenceLog t u := by
    rcases rule l with ⟨_, last⟩ | ⟨next, succ, ⟨_, _, uncapped, formula⟩ | ⟨_, _, _, _, _, _, uncapped, _⟩⟩ |
        ⟨length, chain, terminal, _, first, final, steps, _, uncapped, formula⟩
    · rw [(last 0).2] at h
      exact absurd h (by simp)
    · rw [uncapped] at h
      have cc := Option.some.inj h
      refine ⟨F.freeNode next, Fin.lt_iff_val_lt_val.mpr (by omega), le_of_eq ?_⟩
      have f := congrArg Complex.re (formula (u : ℂ))
      simp only [real u start l, real u start next, Complex.add_re, Complex.ofReal_re, expTerm] at f
      rw [f, ← cc]
      ring
    · rw [uncapped] at h
      exact absurd h (by simp)
    · rw [uncapped] at h
      have cc := Option.some.inj h
      have mono : ∀ n (hn : n < length + 1), (chain 0).val ≤ (chain ⟨n, hn⟩).val := by
        intro n
        induction n with
        | zero => intro _; exact le_rfl
        | succ n ih =>
          intro hn
          have step : chain ⟨n, by omega⟩ < chain ⟨n + 1, hn⟩ := (steps ⟨n, by omega⟩).2.1
          exact (ih (by omega)).trans (Fin.lt_iff_val_lt_val.mp step).le
      have top := mono length (Nat.lt_succ_self length)
      have lastEq : chain ⟨length, Nat.lt_succ_self length⟩ = F.freeNode terminal := final
      refine ⟨F.freeNode terminal, Fin.lt_iff_val_lt_val.mpr (by rw [← lastEq]; omega), ?_⟩
      have f := congrArg Complex.re (formula (u : ℂ))
      rw [real u start l, real u start terminal, ← Complex.ofReal_exp, ← Complex.ofReal_pow,
        iterate_complex_exp_ofReal, ← Complex.ofReal_pow] at f
      simp only [Complex.add_re, Complex.ofReal_re, expTerm] at f
      rw [f, ← cc]
      set y := P.referenceLog (F.freeNode terminal) u
      have positive : 1 < y := G.reference_positive sign j _ u past
      set X := (Real.exp^[length - 1]) (Real.exp y ^ 2)
      have one : 1 ≤ Real.exp y := Real.one_le_exp (by linarith)
      have square : Real.exp y ≤ Real.exp y ^ 2 := by nlinarith
      have big : Real.exp y ^ 2 ≤ X := le_iterate_exp _ _
      have grow : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
      have X1 : 1 ≤ X := by linarith
      have Xsq : X ≤ X ^ 2 := by nlinarith
      linarith
  have gapRates := (G.real_gap_bounds sign j (F.freeNode l) t u past later).1
  have rateT : Real.exp u ≤ P.rate t u := by
    by_cases same : t = P.smallestNode
    · rw [same]
      exact (P.rate_smallest_eq start).ge
    · have lt : t < P.smallestNode := by
        have last := P.smallest_last
        have bound := t.isLt
        have differ : t.val ≠ P.smallestNode.val := fun e => same (Fin.ext e)
        exact Fin.lt_iff_val_lt_val.mpr (by omega)
      rw [← P.rate_smallest_eq start]
      exact (G.real_rate_order sign j t P.smallestNode u past lt).le
  have K0 := G.constant_positive
  have scaled := div_le_div_of_nonneg_right gap K0.le
  linarith

/-- The exceptional bounds of an angular geometry hold for its free path moved to a later tuning anchor, at least two
past the origin, with the same constant. Source: `02-flags.tex:288–305,793–834`; `03-separation.tex:1092–1103`. -/
theorem AngularGeometry.retuneLater_bounds (G : AngularGeometry P) (rules : FollowsFreeRules P) (a : ℝ)
    (after : P.start < a) (later : P.anchor ≤ a) (far : 2 ≤ a) :
    (∀ sign (j : Fin m) (hj : 0 < j.val) z, z ∈ (G.room sign j).domain →
      Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
        G.constant * (P.retuneFree a after).enteringExceptional j +
          G.error.value z.re * ((G.determination sign j).scale j z).re) ∧
    (∀ sign (j : Fin m) (hj : 0 < j.val) u, (G.room sign j).start < u →
      G.constant < (P.retuneFree a after).enteringExceptional j →
      Real.exp ((P.retuneFree a after).enteringExceptional j) * Real.exp (u - a) / G.constant ≤
        P.rate ⟨j.val - 1, by omega⟩ u) := by
  have K0 := G.constant_positive
  have entering (Q : FreePath F) (j : Fin m) (hj : 0 < j.val) :
      Q.enteringExceptional j = Q.exceptional ⟨j.val - 1, by omega⟩ := by
    simp only [FreePath.enteringExceptional, dif_pos hj]
  have upper : ∀ sign (j : Fin m) (hj : 0 < j.val) z, z ∈ (G.room sign j).domain →
      Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
        G.constant * (P.retuneFree a after).enteringExceptional j +
          G.error.value z.re * ((G.determination sign j).scale j z).re := by
    intro sign j hj z hz
    have bound := G.exceptional_speed_bound sign j hj z hz
    have more : G.constant * P.enteringExceptional j ≤ G.constant * (P.retuneFree a after).enteringExceptional j := by
      rw [entering P j hj, entering (P.retuneFree a after) j hj]
      exact mul_le_mul_of_nonneg_left (P.exceptional_le_retuneFree a after later _) K0.le
    linarith
  have lower : ∀ sign (j : Fin m) (hj : 0 < j.val) u, (G.room sign j).start < u →
      G.constant < (P.retuneFree a after).enteringExceptional j →
      Real.exp ((P.retuneFree a after).enteringExceptional j) * Real.exp (u - a) / G.constant ≤
        P.rate ⟨j.val - 1, by omega⟩ u := by
    intro sign j hj u past large
    have old : G.constant < P.exceptional ⟨j.val - 1, by omega⟩ →
        Real.exp (P.exceptional ⟨j.val - 1, by omega⟩) * Real.exp (u - P.anchor) / G.constant ≤
          P.rate ⟨j.val - 1, by omega⟩ u := fun lt => by
      have h := G.exceptional_large_speed sign j hj u past (by rw [entering P j hj]; exact lt)
      rwa [entering P j hj] at h
    have shift : Real.exp (u - a) ≤ Real.exp (u - P.anchor) := Real.exp_le_exp.mpr (by linarith)
    have keep (same : (P.retuneFree a after).exceptional ⟨j.val - 1, by omega⟩ = P.exceptional ⟨j.val - 1, by omega⟩) :
        Real.exp ((P.retuneFree a after).enteringExceptional j) * Real.exp (u - a) / G.constant ≤
          P.rate ⟨j.val - 1, by omega⟩ u := by
      rw [entering (P.retuneFree a after) j hj] at large ⊢
      rw [same] at large ⊢
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left shift (Real.exp_pos _).le) K0.le).trans (old large)
    by_cases free : (⟨j.val - 1, by omega⟩ : Fin m) ∈ Set.range F.freeNode
    · obtain ⟨l, hl⟩ := free
      cases h : P.uncappedAnchor (F.freeNode l) with
      | none =>
        apply keep
        rw [← hl, FreePath.exceptional_of_none h, P.retuneFree_exceptional_none a after h]
      | some c =>
        have c0 := P.uncapped_positive _ c h
        have eQ := P.retuneFree_exceptional_free a after h
        have eP := FreePath.exceptional_of_some h
        rw [hl] at eQ eP
        rw [entering (P.retuneFree a after) j hj, eQ,
          Real.exp_log (add_pos two_pos (mul_pos c0 (Real.exp_pos _)))]
        have split : (2 + c * Real.exp (a - P.anchor)) * Real.exp (u - a) =
            2 * Real.exp (u - a) + c * Real.exp (u - P.anchor) := by
          have sum : a - P.anchor + (u - a) = u - P.anchor := by ring
          rw [add_mul, mul_assoc, ← Real.exp_add, sum]
        rw [split]
        by_cases lt : G.constant < P.exceptional ⟨j.val - 1, by omega⟩
        · have h' := old lt
          rw [eP, Real.exp_log (by linarith)] at h'
          refine le_trans (div_le_div_of_nonneg_right ?_ K0.le) h'
          nlinarith [Real.exp_pos (u - P.anchor)]
        · rw [eP] at lt
          push_neg at lt
          have rate := G.uncapped_rate_lower rules h past
          rw [hl] at rate
          refine le_trans ?_ rate
          rw [add_div]
          have log2 := Real.log_two_gt_d9
          have logle : Real.log 2 ≤ Real.log (2 + c) := Real.log_le_log (by norm_num) (by linarith)
          have exp2 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
          have expa : Real.exp 2 ≤ Real.exp a := Real.exp_le_exp.mpr far
          have whole : Real.exp (u - a) * Real.exp a = Real.exp u := by rw [← Real.exp_add, sub_add_cancel]
          have ePos := Real.exp_pos (u - a)
          have prod : 2 ≤ Real.exp a * G.constant := by nlinarith
          have small : 2 * Real.exp (u - a) / G.constant ≤ Real.exp u := by
            rw [div_le_iff₀ K0]
            nlinarith
          linarith
    · exact keep (P.retuneFree_exceptional_other a after free)
  exact ⟨upper, lower⟩

/-- The angular geometry of a free path moved to a later tuning anchor, at least two past the origin: the same rooms,
contours, determinations and constants. Source: `02-flags.tex:288–305,581–630,793–834`;
`03-separation.tex:91–112,142–172,1092–1103`. -/
def AngularGeometry.retuneLater (G : AngularGeometry P) (rules : FollowsFreeRules P) (a : ℝ)
    (after : P.start < a) (later : P.anchor ≤ a) (far : 2 ≤ a) : AngularGeometry (P.retuneFree a after) :=
  G.retuneOfExceptionalBounds a after (P.freeAmplitudes a) (P.freeAmplitudes_positive a)
    (G.retuneLater_bounds rules a after later far).1 (G.retuneLater_bounds rules a after later far).2

/-- The angular geometry of a free path moved to a later tuning anchor, at least two past the origin: the constant, the
rooms, the contours and the determinations stay. Source: `02-flags.tex:288–305,581–630,793–834`;
`03-separation.tex:91–112,142–172,1092–1103`. -/
theorem AngularGeometry.exists_retuneLater (G : AngularGeometry P) (rules : FollowsFreeRules P) (a : ℝ)
    (after : P.start < a) (later : P.anchor ≤ a) (far : 2 ≤ a) :
    ∃ B : AngularGeometry (P.retuneFree a after),
      B.room = G.room ∧ B.commonStart = G.commonStart ∧ B.constant = G.constant ∧ B.sideWeight = G.sideWeight ∧
      B.sidePower = G.sidePower ∧ B.epsilon = G.epsilon ∧ B.error = G.error ∧ B.jetOrder = G.jetOrder ∧
      B.polylogPower = G.polylogPower ∧ B.bufferPower = G.bufferPower ∧ B.sideDefining = G.sideDefining ∧
      ∀ sign j, (B.determination sign j).logarithm = (G.determination sign j).logarithm ∧
        (B.determination sign j).background = (G.determination sign j).background :=
  ⟨G.retuneLater rules a after later far, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

#print axioms FreePath.freeAmplitudes_positive
#print axioms FreePath.retuneFree_uncapped_free
#print axioms FreePath.retuneFree_uncapped_other
#print axioms GlobalFreeNodeRule.retuneFree
#print axioms FollowsFreeRules.retuneFree
#print axioms TunedFreeRules.retuneFree
#print axioms ExplicitRulesTo.retuneFree
#print axioms FreePath.exceptional_le_retuneFree
#print axioms FreePath.rate_smallest_eq
#print axioms AngularGeometry.uncapped_rate_lower
#print axioms AngularGeometry.retuneLater_bounds
#print axioms AngularGeometry.retuneLater
#print axioms AngularGeometry.exists_retuneLater

end Hilbert16.Blueprint
