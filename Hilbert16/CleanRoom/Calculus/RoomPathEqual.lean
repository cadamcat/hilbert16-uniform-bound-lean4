import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.EntireFreePath
import Hilbert16.CleanRoom.Calculus.NearPathsEqual
import Hilbert16.CleanRoom.Calculus.SegmentExtrapolation
import Hilbert16.CleanRoom.Calculus.SheetRules
/-! # Explicit free paths which stay extremely near at complex times are equal

The free nodes are compared from the last one, as at real times, now at complex times of a band where the time has a
small imaginary part and the scales of the later nodes are large. The last free input fixes the time. The logarithms
then agree up to multiples of `2 π i`, and their real parts agree, which reads the amplitudes; the gaps are small, so
they agree without multiples, which reads the caps.
Source: `02-flags.tex:288–336`; `04-calculus.tex:223–241,927–939,998–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-! ## A logarithm near the integers -/

/-- A number whose exponential is near one is near a multiple of `2 π i`. -/
theorem exists_int_near_of_exp {x : ℂ} {δ : ℝ} (h : ‖Complex.exp x - 1‖ ≤ δ) (small : δ ≤ 1 / 2) :
    ∃ N : ℤ, ‖x - N * (2 * Real.pi * Complex.I)‖ ≤ 3 / 2 * δ := by
  have ne : Complex.exp x ≠ 0 := Complex.exp_ne_zero x
  have back : Complex.exp (Complex.log (Complex.exp x)) = Complex.exp x := Complex.exp_log ne
  obtain ⟨N, hN⟩ := Complex.exp_eq_exp_iff_exists_int.mp back.symm
  refine ⟨N, ?_⟩
  have read : x - N * (2 * Real.pi * Complex.I) = Complex.log (1 + (Complex.exp x - 1)) := by
    rw [add_sub_cancel, sub_eq_iff_eq_add]
    exact hN
  rw [read]
  exact (Complex.norm_log_one_add_half_le_self (h.trans small)).trans (by linarith only [h])

/-- The second-order expansion of a capped gap in the inverse cap. -/
theorem capTerm_expand {c t : ℝ} (hc : 0 < c) (ht : 0 < t) {w E : ℂ} (hE : E ≠ 0)
    (small : ‖(c : ℂ) * w / ((t : ℂ) * E)‖ ≤ 1) :
    ‖(t : ℂ) * E * (1 - Complex.exp (-((c : ℂ) * w / ((t : ℂ) * E)))) -
        ((c : ℂ) * w - (c : ℂ) ^ 2 * w ^ 2 / (2 * ((t : ℂ) * E)))‖ ≤
      t * ‖E‖ * ‖(c : ℂ) * w / ((t : ℂ) * E)‖ ^ 3 := by
  set σ : ℂ := (c : ℂ) * w / ((t : ℂ) * E) with hσ
  have tne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have tE : (t : ℂ) * E ≠ 0 := mul_ne_zero tne hE
  have bound := Complex.exp_bound (x := -σ) (by rwa [norm_neg]) (n := 3) (by norm_num)
  have sum : ∑ i ∈ Finset.range 3, (-σ) ^ i / (i.factorial : ℂ) = 1 - σ + σ ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  rw [sum, norm_neg] at bound
  have form : (t : ℂ) * E * (1 - Complex.exp (-σ)) - ((c : ℂ) * w - (c : ℂ) ^ 2 * w ^ 2 / (2 * ((t : ℂ) * E))) =
      -((t : ℂ) * E) * (Complex.exp (-σ) - (1 - σ + σ ^ 2 / 2)) := by
    rw [hσ]
    field_simp
    ring
  rw [form, norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have const : ((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹ ≤ 1 := by norm_num [Nat.factorial]
  calc t * ‖E‖ * ‖Complex.exp (-σ) - (1 - σ + σ ^ 2 / 2)‖
      ≤ t * ‖E‖ * (‖σ‖ ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left bound (by positivity)
    _ ≤ t * ‖E‖ * (‖σ‖ ^ 3 * 1) := by gcongr
    _ = t * ‖E‖ * ‖σ‖ ^ 3 := by ring

/-- The tolerance of the marks beats twice the bound of the logarithms. -/
theorem tolerance_tiny {S : ℝ} (hS : 0 ≤ S) :
    3 * (1 + S) * Real.exp (-Real.exp (Real.exp S)) ≤ Real.exp (-(2 * S)) := by
  set t := Real.exp S with ht
  have q1 := Real.quadratic_le_exp_of_nonneg hS
  have t0 : 0 ≤ t := (Real.exp_pos S).le
  have q2 := Real.quadratic_le_exp_of_nonneg t0
  have big : 5 / 2 + 2 * S + S ^ 2 ≤ Real.exp t := by nlinarith only [q1, q2, hS, t0]
  have e25 : (6 : ℝ) ≤ Real.exp (5 / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 2 by norm_num)
    linarith
  have sq : 1 + S ^ 2 ≤ Real.exp (S ^ 2) := by linarith only [Real.add_one_le_exp (S ^ 2)]
  have split : Real.exp (5 / 2 + 2 * S + S ^ 2) = Real.exp (5 / 2) * Real.exp (2 * S) * Real.exp (S ^ 2) := by
    rw [Real.exp_add, Real.exp_add]
  have key : 3 * (1 + S) * Real.exp (2 * S) ≤ Real.exp (Real.exp t) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr big)
    rw [split]
    have e2 := Real.exp_pos (2 * S)
    have prod : 3 * (1 + S) ≤ Real.exp (5 / 2) * Real.exp (S ^ 2) := by
      nlinarith only [e25, sq, sq_nonneg S, hS, mul_le_mul e25 sq (by positivity) (by positivity)]
    nlinarith only [prod, e2]
  have one : Real.exp (2 * S) * Real.exp (-(2 * S)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have one' : Real.exp (Real.exp t) * Real.exp (-Real.exp t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc 3 * (1 + S) * Real.exp (-Real.exp t)
      = 3 * (1 + S) * Real.exp (2 * S) * Real.exp (-Real.exp t) * Real.exp (-(2 * S)) := by
        rw [mul_assoc (3 * (1 + S) * Real.exp (2 * S)), mul_comm (Real.exp (-Real.exp t)), ← mul_assoc,
          mul_assoc (3 * (1 + S)), one, mul_one]
    _ ≤ Real.exp (Real.exp t) * Real.exp (-Real.exp t) * Real.exp (-(2 * S)) := by gcongr
    _ = Real.exp (-(2 * S)) := by rw [one', one_mul]


/-! ## The rules of the free nodes (as at real times) -/

private theorem leadingChild_unique {i j j' : Fin m} (h : LeadingChild F i j) (h' : LeadingChild F i j') : j = j' := by
  rcases lt_trichotomy j j' with less | equal | less
  · exact (h.2.2.1.ne' (h'.2.2.2 j less)).elim
  · exact equal
  · exact (h'.2.2.1.ne' (h.2.2.2 j' less)).elim

/-- The chain of leading children to a free node is fixed by its start. Source: `02-flags.tex:322–336`. -/
private theorem leadingChain_unique {L L' : ℕ} {chain : Fin (L + 1) → Fin m} {chain' : Fin (L' + 1) → Fin m}
    {e e' : Fin k} (start : chain 0 = chain' 0) (last : chain (Fin.last L) = F.freeNode e)
    (last' : chain' (Fin.last L') = F.freeNode e')
    (steps : ∀ a : Fin L, LeadingChild F (chain a.castSucc) (chain a.succ))
    (steps' : ∀ a : Fin L', LeadingChild F (chain' a.castSucc) (chain' a.succ)) : L = L' ∧ e = e' := by
  have same : ∀ i (h : i < L + 1) (h' : i < L' + 1), chain ⟨i, h⟩ = chain' ⟨i, h'⟩ := by
    intro i
    induction i with
    | zero => exact fun _ _ => start
    | succ i ih =>
      intro h h'
      have p : LeadingChild F (chain ⟨i, by omega⟩) (chain ⟨i + 1, h⟩) := steps ⟨i, by omega⟩
      have p' : LeadingChild F (chain' ⟨i, by omega⟩) (chain' ⟨i + 1, h'⟩) := steps' ⟨i, by omega⟩
      rw [ih (by omega) (by omega)] at p
      exact leadingChild_unique p p'
  have length : L = L' := by
    rcases lt_trichotomy L L' with less | equal | less
    · have p : LeadingChild F (chain' ⟨L, by omega⟩) (chain' ⟨L + 1, by omega⟩) := steps' ⟨L, less⟩
      exact (p.1 ⟨e, last.symm.trans (same L (by omega) (by omega))⟩).elim
    · exact equal
    · have p : LeadingChild F (chain ⟨L', by omega⟩) (chain ⟨L' + 1, by omega⟩) := steps ⟨L', less⟩
      exact (p.1 ⟨e', last'.symm.trans (same L' (by omega) (by omega)).symm⟩).elim
  subst length
  exact ⟨rfl, F.freeNode.injective (last.symm.trans ((same L (by omega) (by omega)).trans last'))⟩

private theorem shifted (c a : ℝ) (z : ℂ) :
    (c : ℂ) * Complex.exp (z - (a : ℂ)) = ((c * Real.exp (-a) : ℝ) : ℂ) * Complex.exp z := by
  push_cast
  rw [sub_eq_add_neg, Complex.exp_add]
  ring

/-- The rule of a free node: the last one, a gap over the next node, or a tower below a dependent node.
Source: `02-flags.tex:288–336`. -/
private theorem freeRule_form {A : FlagSequence F} {q : ℕ} {P : FreePath F} {B : ℝ} {tuning : Fin k → ℝ} {l : Fin k}
    (rule : GlobalFreeNodeRule A q P B tuning l) :
    ((F.freeNode l).val + 1 = m ∧ ∀ z, P.freeLog z l = Complex.exp z) ∨
    (∃ (next : Fin k) (c : ℝ) (cap : Option (Fin k × ℝ)), (F.freeNode next).val = (F.freeNode l).val + 1 ∧ 0 < c ∧
      (∀ e ∈ cap, l < e.1 ∧ 0 < e.2) ∧ ∀ z, P.freeLog z l = P.freeLog z next + gapTerm P.freeLog c cap z) ∨
    ∃ (length : ℕ) (chain : Fin (length + 1) → Fin m) (terminal : Fin k) (c : ℝ), 0 < length ∧
      (chain 0).val = (F.freeNode l).val + 1 ∧ chain (Fin.last length) = F.freeNode terminal ∧
      (∀ a : Fin length, LeadingChild F (chain a.castSucc) (chain a.succ)) ∧
      ∀ z, P.freeLog z l = ((Complex.exp^[length - 1]) (Complex.exp (P.freeLog z terminal) ^ 2)) ^ 2 +
        (c : ℂ) * Complex.exp z := by
  rcases rule with ⟨last, formula⟩ | ⟨next, connected, uncapped | capped⟩ | tower
  · exact .inl ⟨last, fun z => (formula z).1⟩
  · obtain ⟨_, positive, _, formula⟩ := uncapped
    refine .inr (.inl ⟨next, _ * Real.exp (-P.anchor), none, connected, mul_pos positive (Real.exp_pos _),
      fun e h => (Option.not_mem_none e h).elim, fun z => ?_⟩)
    rw [formula z, shifted]
    rfl
  · obtain ⟨d, child, owner, tuned, _, _, _, _, positive, formula⟩ := capped
    refine .inr (.inl ⟨next, _ * Real.exp (-P.anchor), some (child, tuning l), connected,
      mul_pos positive (Real.exp_pos _), fun e h => ?_, fun z => ?_⟩)
    · obtain rfl := Option.mem_some_iff.mp h
      exact ⟨F.freeNode.lt_iff_lt.mp owner.2.2.1, tuned⟩
    · have read := formula z
      dsimp only at read
      rw [shifted] at read
      exact read
  · obtain ⟨length, chain, terminal, nonzero, first, last, links, _, _, formula⟩ := tower
    refine .inr (.inr ⟨length, chain, terminal, (Real.log (A.scale q (F.freeNode l)) -
      ((Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2) * Real.exp (-P.anchor),
      nonzero, first, last, links, fun z => ?_⟩)
    rw [formula z, shifted]

/-- The last free logarithm is the exponential. -/
private theorem last_freeLog {P : FreePath F} (rules : FollowsFreeRules P) {l : Fin k}
    (last : (F.freeNode l).val + 1 = m) (z : ℂ) : P.freeLog z l = Complex.exp z := by
  obtain ⟨A, q, B, tuning, rule⟩ := rules
  rcases freeRule_form (rule l) with ⟨_, formula⟩ | ⟨next, _, _, connected, _⟩ | ⟨_, chain, _, _, _, first, _⟩
  · exact formula z
  · have := (F.freeNode next).isLt
    omega
  · have := (chain 0).isLt
    omega


/-! ## One node at real times (as for the whole path) -/

private theorem gapValue_expand {x σ : ℝ} (hx : 0 ≤ x) (hσ : 0 ≤ σ) (small : x * σ ≤ 1) :
    |gapValue x σ - (x - x ^ 2 * σ / 2)| ≤ x ^ 3 * σ ^ 2 := by
  unfold gapValue
  split_ifs with zero
  · simp [zero]
  · have pos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm zero)
    have r0 : 0 ≤ x * σ := mul_nonneg hx hσ
    have h := Real.exp_bound (x := -(x * σ)) (by rwa [abs_neg, abs_of_nonneg r0]) (n := 3) (by norm_num)
    have sum : ∑ i ∈ Finset.range 3, (-(x * σ)) ^ i / (i.factorial : ℝ) = 1 - x * σ + (x * σ) ^ 2 / 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
      ring
    rw [sum, abs_neg, abs_of_nonneg r0] at h
    have upper : |Real.exp (-(x * σ)) - (1 - x * σ + (x * σ) ^ 2 / 2)| ≤ (x * σ) ^ 3 := by
      refine h.trans ?_
      norm_num [Nat.factorial]
      nlinarith only [pow_nonneg r0 3]
    have split : (1 - Real.exp (-(x * σ))) / σ - (x - x ^ 2 * σ / 2) =
        -(Real.exp (-(x * σ)) - (1 - x * σ + (x * σ) ^ 2 / 2)) / σ := by
      field_simp
      ring
    rw [split, abs_div, abs_neg, abs_of_pos pos, div_le_iff₀ pos]
    exact upper.trans_eq (by ring)

private theorem gapValue_linear {c e s : ℝ} (hc : 0 < c) (he : 1 ≤ e) (hs : 0 ≤ s) (small : c * (e ^ 2 * s) ≤ 1) :
    |gapValue (c * e) s - c * e| ≤ c ^ 2 * (e ^ 2 * s) + c ^ 3 * (e ^ 2 * s) ^ 2 := by
  have e0 : 0 ≤ e := zero_le_one.trans he
  have less : e * s ≤ e ^ 2 * s := mul_le_mul_of_nonneg_right (by nlinarith only [he]) hs
  have h := gapValue_expand (mul_nonneg hc.le e0) hs
    ((by nlinarith only [mul_le_mul_of_nonneg_left less hc.le] : c * e * s ≤ c * (e ^ 2 * s)).trans small)
  have cube : (c * e) ^ 3 * s ^ 2 ≤ c ^ 3 * (e ^ 2 * s) ^ 2 := by
    have : e ^ 3 * s ^ 2 ≤ e ^ 4 * s ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ he (by norm_num)) (sq_nonneg s)
    calc (c * e) ^ 3 * s ^ 2 = c ^ 3 * (e ^ 3 * s ^ 2) := by ring
      _ ≤ c ^ 3 * (e ^ 4 * s ^ 2) := mul_le_mul_of_nonneg_left this (pow_pos hc 3).le
      _ = _ := by ring
  have half : 0 ≤ c ^ 2 * (e ^ 2 * s) := by positivity
  rw [abs_le] at h ⊢
  constructor <;> nlinarith only [h.1, h.2, cube, half]

private theorem capInverse_nonneg {a : Fin k → ℝ → ℝ} {cap : Option (Fin k × ℝ)} (pos : ∀ e ∈ cap, 0 < e.2)
    (u : ℝ) : 0 ≤ capInverse a cap u := by
  cases cap with
  | none => exact le_rfl
  | some e => exact (div_pos (Real.exp_pos _) (pos e rfl)).le

private theorem capInverse_small {a : Fin k → ℝ → ℝ} (floor : ∀ᶠ u in atTop, ∀ j, Real.exp u ≤ a j u)
    {cap : Option (Fin k × ℝ)} (pos : ∀ e ∈ cap, 0 < e.2) :
    Tendsto (fun u => Real.exp u ^ 2 * capInverse a cap u) atTop (𝓝 0) := by
  cases cap with
  | none => simp only [capInverse, mul_zero, tendsto_const_nhds]
  | some e =>
    have te : 0 < e.2 := pos e rfl
    have bound : ∀ᶠ u : ℝ in atTop, Real.exp u ^ 2 * capInverse a (some e) u ≤ Real.exp (-u) / e.2 := by
      filter_upwards [floor, eventually_ge_atTop 4] with u low four
      have q := Real.quadratic_le_exp_of_nonneg (by linarith only [four] : 0 ≤ u)
      have h := low e.1
      change Real.exp u ^ 2 * (Real.exp (-(a e.1 u)) / e.2) ≤ _
      rw [← mul_div_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) te.le
      push_cast
      nlinarith only [q, h, four]
    have zero : Tendsto (fun u : ℝ => Real.exp (-u) / e.2) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).div_const e.2
    exact squeeze_zero' (Eventually.of_forall fun u => mul_nonneg (sq_nonneg _) (capInverse_nonneg pos u)) bound zero

/-- The inverses of two different caps stay apart by a fixed part of their sum. -/
private theorem capInverse_apart {a : Fin k → ℝ → ℝ} {l : Fin k}
    (gaps : ∀ i j, i < j → Tendsto (fun u => a i u - a j u) atTop atTop)
    {cap cap' : Option (Fin k × ℝ)} (pos : ∀ e ∈ cap, 0 < e.2) (pos' : ∀ e ∈ cap', 0 < e.2)
    (above : ∀ e ∈ cap, l < e.1) (above' : ∀ e ∈ cap', l < e.1) (other : cap ≠ cap') :
    ∃ κ > 0, ∃ τ > 0, ∃ j, l < j ∧ ∀ᶠ u in atTop,
      κ * (capInverse a cap u + capInverse a cap' u) ≤ |capInverse a cap u - capInverse a cap' u| ∧
        τ * Real.exp (-(a j u)) ≤ capInverse a cap u + capInverse a cap' u := by
  have ordered (e e' : Fin k × ℝ) (te : 0 < e.2) (te' : 0 < e'.2) (less : e.1 < e'.1) : ∀ᶠ u in atTop,
      1 / 2 * (capInverse a (some e) u + capInverse a (some e') u) ≤
          |capInverse a (some e) u - capInverse a (some e') u| ∧
        1 / e'.2 * Real.exp (-(a e'.1 u)) ≤ capInverse a (some e) u + capInverse a (some e') u := by
    have zero : Tendsto (fun u => Real.exp (-(a e.1 u - a e'.1 u))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (gaps _ _ less)
    filter_upwards [zero.eventually (eventually_le_nhds (show 0 < e.2 / (3 * e'.2) by positivity))] with u h
    have p : 0 < capInverse a (some e) u := div_pos (Real.exp_pos _) te
    have p' : 0 < capInverse a (some e') u := div_pos (Real.exp_pos _) te'
    have third : capInverse a (some e) u ≤ capInverse a (some e') u / 3 := by
      change Real.exp (-(a e.1 u)) / e.2 ≤ Real.exp (-(a e'.1 u)) / e'.2 / 3
      have shift : Real.exp (-(a e.1 u)) = Real.exp (-(a e.1 u - a e'.1 u)) * Real.exp (-(a e'.1 u)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [shift, div_le_iff₀ te]
      refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
      field_simp
    constructor
    · rw [abs_sub_comm, abs_of_nonneg (by linarith only [third, p'])]
      linarith only [third, p']
    · have same : 1 / e'.2 * Real.exp (-(a e'.1 u)) = capInverse a (some e') u := by
        change _ = Real.exp (-(a e'.1 u)) / e'.2
        ring
      rw [same]
      linarith only [p]
  rcases cap with _ | e <;> rcases cap' with _ | e'
  · exact (other rfl).elim
  · have te := pos' e' rfl
    refine ⟨1, one_pos, 1 / e'.2, by positivity, e'.1, above' e' rfl, Eventually.of_forall fun u => ?_⟩
    have p : 0 < capInverse a (some e') u := div_pos (Real.exp_pos _) te
    have same : 1 / e'.2 * Real.exp (-(a e'.1 u)) = capInverse a (some e') u := by
      change _ = Real.exp (-(a e'.1 u)) / e'.2
      ring
    change 1 * (0 + _) ≤ |0 - _| ∧ _ ≤ 0 + _
    rw [same, zero_sub, abs_neg, abs_of_pos p]
    constructor <;> linarith only
  · have te := pos e rfl
    refine ⟨1, one_pos, 1 / e.2, by positivity, e.1, above e rfl, Eventually.of_forall fun u => ?_⟩
    have p : 0 < capInverse a (some e) u := div_pos (Real.exp_pos _) te
    have same : 1 / e.2 * Real.exp (-(a e.1 u)) = capInverse a (some e) u := by
      change _ = Real.exp (-(a e.1 u)) / e.2
      ring
    change 1 * (_ + 0) ≤ |_ - 0| ∧ _ ≤ _ + 0
    rw [same, sub_zero, abs_of_pos p]
    constructor <;> linarith only
  · have te := pos e rfl
    have te' := pos' e' rfl
    rcases lt_trichotomy e.1 e'.1 with less | equal | less
    · exact ⟨1 / 2, by norm_num, 1 / e'.2, by positivity, e'.1, above' e' rfl, ordered e e' te te' less⟩
    · have lj := above e rfl
      obtain ⟨j, t⟩ := e
      obtain ⟨j', t'⟩ := e'
      dsimp only at te te' equal lj
      subst equal
      have apart : 1 / t - 1 / t' ≠ 0 := fun h => other (by
        have : t = t' := by
          rw [one_div, one_div] at h
          exact inv_injective (sub_eq_zero.mp h)
        rw [this])
      have total : 0 < 1 / t + 1 / t' := by positivity
      refine ⟨|1 / t - 1 / t'| / (1 / t + 1 / t'), div_pos (abs_pos.mpr apart) total, 1 / t, by positivity, j, lj,
        Eventually.of_forall fun u => ?_⟩
      have p := Real.exp_pos (-(a j u))
      change _ * (Real.exp (-(a j u)) / t + Real.exp (-(a j u)) / t') ≤
        |Real.exp (-(a j u)) / t - Real.exp (-(a j u)) / t'| ∧
          _ ≤ Real.exp (-(a j u)) / t + Real.exp (-(a j u)) / t'
      have sum : Real.exp (-(a j u)) / t + Real.exp (-(a j u)) / t' = Real.exp (-(a j u)) * (1 / t + 1 / t') := by ring
      have diff : Real.exp (-(a j u)) / t - Real.exp (-(a j u)) / t' = Real.exp (-(a j u)) * (1 / t - 1 / t') := by ring
      rw [sum, diff, abs_mul, abs_of_pos p]
      constructor
      · refine le_of_eq ?_
        field_simp
      · rw [mul_comm (1 / t)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) p.le
    · refine ⟨1 / 2, by norm_num, 1 / e.2, by positivity, e.1, above e rfl, (ordered e' e te' te less).mono fun u h => ?_⟩
      rw [abs_sub_comm, add_comm (capInverse a (some e) u)]
      exact h

/-- Two gaps which stay near compared with every free scale have one amplitude and one cap.
Source: `02-flags.tex:305–336`. -/
private theorem gap_data_eq {a : Fin k → ℝ → ℝ} (l : Fin k) (floor : ∀ᶠ u in atTop, ∀ j, Real.exp u ≤ a j u)
    (gaps : ∀ i j, i < j → Tendsto (fun u => a i u - a j u) atTop atTop) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    {cap cap' : Option (Fin k × ℝ)} (pos : ∀ e ∈ cap, 0 < e.2) (pos' : ∀ e ∈ cap', 0 < e.2)
    (above : ∀ e ∈ cap, l < e.1) (above' : ∀ e ∈ cap', l < e.1)
    (near : ∀ᶠ u in atTop, ∀ j, l ≤ j → |gapValue (c * Real.exp u) (capInverse a cap u) -
      gapValue (c' * Real.exp u) (capInverse a cap' u)| ≤ Real.exp (-(a j u))) : c = c' ∧ cap = cap' := by
  have w := capInverse_small floor pos
  have w' := capInverse_small floor pos'
  have amplitude : c = c' := by
    by_contra different
    have gap : 0 < |c - c'| := abs_pos.mpr (sub_ne_zero.mpr different)
    have large : ∀ᶠ u in atTop, 3 / |c - c'| < Real.exp u := Real.tendsto_exp_atTop.eventually_gt_atTop _
    have rest (d : ℝ) (e : Option (Fin k × ℝ)) (h : Tendsto (fun u => Real.exp u ^ 2 * capInverse a e u) atTop (𝓝 0)) :
        ∀ᶠ u in atTop, d * (Real.exp u ^ 2 * capInverse a e u) ≤ 1 ∧
          d ^ 2 * (Real.exp u ^ 2 * capInverse a e u) + d ^ 3 * (Real.exp u ^ 2 * capInverse a e u) ^ 2 ≤ 1 := by
      have one : Tendsto (fun u => d * (Real.exp u ^ 2 * capInverse a e u)) atTop (𝓝 0) := by
        simpa using h.const_mul d
      have two : Tendsto (fun u => d ^ 2 * (Real.exp u ^ 2 * capInverse a e u) +
          d ^ 3 * (Real.exp u ^ 2 * capInverse a e u) ^ 2) atTop (𝓝 0) := by
        simpa using (h.const_mul (d ^ 2)).add ((h.pow 2).const_mul (d ^ 3))
      exact (one.eventually (eventually_le_nhds one_pos)).and (two.eventually (eventually_le_nhds one_pos))
    obtain ⟨u, ⟨small, bound⟩, ⟨small', bound'⟩, big, close, low, nonneg⟩ :=
      ((rest c cap w).and ((rest c' cap' w').and (large.and (near.and (floor.and (eventually_ge_atTop 0)))))).exists
    have e1 : 1 ≤ Real.exp u := Real.one_le_exp nonneg
    have h := (gapValue_linear hc e1 (capInverse_nonneg pos u) small).trans bound
    have h' := (gapValue_linear hc' e1 (capInverse_nonneg pos' u) small').trans bound'
    have d := (close l le_rfl).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((Real.exp_pos u).le.trans (low l))))
    rw [div_lt_iff₀ gap] at big
    have total : |c - c'| * Real.exp u ≤ 3 := by
      rw [show |c - c'| * Real.exp u = |(c - c') * Real.exp u| by rw [abs_mul, abs_of_pos (Real.exp_pos u)]]
      rw [abs_le] at h h' d ⊢
      constructor <;> nlinarith only [h.1, h.2, h'.1, h'.2, d.1, d.2]
    linarith only [big, total, mul_comm (Real.exp u) |c - c'|]
  subst amplitude
  refine ⟨rfl, ?_⟩
  by_contra other
  obtain ⟨κ, hκ, τ, hτ, j, lj, apart⟩ := capInverse_apart gaps pos pos' above above' other
  have total : Tendsto (fun u => c * (Real.exp u ^ 2 * capInverse a cap u + Real.exp u ^ 2 * capInverse a cap' u))
      atTop (𝓝 0) := by simpa using (w.add w').const_mul c
  have large : ∀ᶠ u in atTop, 4 / (c ^ 2 * τ * κ) < Real.exp u := Real.tendsto_exp_atTop.eventually_gt_atTop _
  obtain ⟨u, ⟨far, lower⟩, part, one, big, close, nonneg⟩ := (apart.and
    ((total.eventually (eventually_le_nhds (show 0 < κ / 4 by positivity))).and
      ((total.eventually (eventually_le_nhds one_pos)).and (large.and (near.and (eventually_ge_atTop 0)))))).exists
  have e1 : 1 ≤ Real.exp u := Real.one_le_exp nonneg
  have E := close j lj.le
  set s := capInverse a cap u
  set s' := capInverse a cap' u
  have s0 : 0 ≤ s := capInverse_nonneg pos u
  have s0' : 0 ≤ s' := capInverse_nonneg pos' u
  set e := Real.exp u
  have e0 : 0 ≤ e := zero_le_one.trans e1
  have x0 : 0 < c * e := mul_pos hc (zero_lt_one.trans_le e1)
  have scale : c * e * (s + s') ≤ c * (e ^ 2 * s + e ^ 2 * s') := by
    have : e * (s + s') ≤ e ^ 2 * (s + s') := mul_le_mul_of_nonneg_right (by nlinarith only [e1]) (add_nonneg s0 s0')
    nlinarith only [mul_le_mul_of_nonneg_left this hc.le]
  have less : c * e * s ≤ 1 := by nlinarith only [scale, one, mul_nonneg x0.le s0']
  have less' : c * e * s' ≤ 1 := by nlinarith only [scale, one, mul_nonneg x0.le s0]
  have h := gapValue_expand x0.le s0 less
  have h' := gapValue_expand x0.le s0' less'
  -- the difference of the two gaps from below
  have squares : (c * e) ^ 3 * s ^ 2 + (c * e) ^ 3 * s' ^ 2 ≤ (c * e) ^ 2 * (s + s') * (κ / 4) := by
    have : (c * e) ^ 2 * (s + s') * (c * e * (s + s')) ≤ (c * e) ^ 2 * (s + s') * (κ / 4) :=
      mul_le_mul_of_nonneg_left (scale.trans part) (by positivity)
    nlinarith only [this, mul_nonneg (pow_pos x0 3).le (mul_nonneg s0 s0')]
  have main : (c * e) ^ 2 / 2 * |s - s'| ≤ |gapValue (c * e) s - gapValue (c * e) s'| +
      ((c * e) ^ 3 * s ^ 2 + (c * e) ^ 3 * s' ^ 2) := by
    rw [show (c * e) ^ 2 / 2 * |s - s'| = |(c * e) ^ 2 / 2 * (s - s')| by
      rw [abs_mul, abs_of_pos (show 0 < (c * e) ^ 2 / 2 by positivity)]]
    have t := le_abs_self (gapValue (c * e) s - gapValue (c * e) s')
    have t' := neg_abs_le (gapValue (c * e) s - gapValue (c * e) s')
    rw [abs_le] at h h' ⊢
    constructor <;> nlinarith only [h.1, h.2, h'.1, h'.2, t, t']
  have grow : (c * e) ^ 2 / 2 * (κ * (s + s')) ≤ (c * e) ^ 2 / 2 * |s - s'| :=
    mul_le_mul_of_nonneg_left far (by positivity)
  have least : (c * e) ^ 2 * (κ / 4) * (τ * Real.exp (-(a j u))) ≤ (c * e) ^ 2 * (κ / 4) * (s + s') :=
    mul_le_mul_of_nonneg_left lower (by positivity)
  have final : (c ^ 2 * τ * κ / 4 * e ^ 2) * Real.exp (-(a j u)) ≤ 1 * Real.exp (-(a j u)) := by
    nlinarith only [least, grow, main, squares, E]
  have one' : c ^ 2 * τ * κ / 4 * e ^ 2 ≤ 1 := le_of_mul_le_mul_right final (Real.exp_pos _)
  rw [div_lt_iff₀ (by positivity)] at big
  nlinarith only [big, one', e1, mul_le_mul_of_nonneg_left (show e ≤ e ^ 2 by nlinarith only [e1])
    (show 0 ≤ c ^ 2 * τ * κ by positivity)]

/-- A gap at a real time is the gap with a cap on the reals. -/
private theorem gapTerm_real {log : ℂ → Fin k → ℂ} {a : Fin k → ℝ → ℝ} {c u : ℝ} {cap : Option (Fin k × ℝ)}
    (pos : ∀ e ∈ cap, 0 < e.2) (real : ∀ e ∈ cap, log u e.1 = (a e.1 u : ℂ)) :
    gapTerm log c cap u = (gapValue (c * Real.exp u) (capInverse a cap u) : ℂ) := by
  cases cap with
  | none =>
    simp only [gapTerm, gapValue, capInverse, ite_true]
    push_cast
    rfl
  | some e =>
    have te := pos e rfl
    have ne : capInverse a (some e) u ≠ 0 := (div_pos (Real.exp_pos _) te).ne'
    have inverse : capInverse a (some e) u = 1 / (e.2 * Real.exp (a e.1 u)) := by
      change Real.exp (-(a e.1 u)) / e.2 = _
      rw [Real.exp_neg]
      field_simp
    simp only [gapTerm, gapValue, ite_eq_right ne]
    rw [real e rfl, inverse]
    push_cast
    rw [mul_one_div, div_div_eq_mul_div, div_one, mul_comm (1 - _)]

/-- **One free node at far real times.** When the later nodes of two explicit free paths are equal and the node
differs at far real times by less than the inverse scale of itself and of every later node, the node is equal.
Source: `02-flags.tex:288–336`; `04-calculus.tex:223–241`. -/
theorem node_eq_of_real {P Q : FreePath F} (rulesP : FollowsFreeRules P) (rulesQ : FollowsFreeRules Q)
    (gaps : ∀ i j : Fin k, i < j → Tendsto (fun u => P.referenceLog (F.freeNode i) u - P.referenceLog (F.freeNode j) u)
      atTop atTop)
    (l : Fin k) (later : ∀ r, l < r → ∀ z, Q.freeLog z r = P.freeLog z r)
    (near : ∀ᶠ u : ℝ in atTop, ∀ j, l ≤ j →
      ‖Q.freeLog u l - P.freeLog u l‖ ≤ Real.exp (-(P.referenceLog (F.freeNode j) u))) :
    ∀ z, Q.freeLog z l = P.freeLog z l := by
  obtain ⟨A, q, B, tuning, rules⟩ := rulesP
  obtain ⟨A', q', B', tuning', rules'⟩ := rulesQ
  let a (j : Fin k) (u : ℝ) : ℝ := P.referenceLog (F.freeNode j) u
  have real : ∀ᶠ u : ℝ in atTop, ∀ j, P.freeLog u j = (a j u : ℂ) := by
    filter_upwards [eventually_gt_atTop P.start] with u hu j
    refine Complex.ext ?_ ?_
    · rw [Complex.ofReal_re]
      exact (P.free_agreement j u hu).symm
    · rw [Complex.ofReal_im]
      exact P.freeLog_real u hu j
  obtain ⟨least, hleast⟩ := P.smallest_free
  have floor : ∀ᶠ u in atTop, ∀ j, Real.exp u ≤ a j u := by
    refine eventually_all.mpr fun j => ?_
    have order : j ≤ least := F.freeNode.le_iff_le.mp (by
      rw [hleast, Fin.le_def]
      have := P.smallest_last
      have := (F.freeNode j).isLt
      omega)
    have base (u : ℝ) (hu : P.start < u) : a least u = Real.exp u := by
      change P.referenceLog (F.freeNode least) u = _
      rw [hleast]
      exact P.smallest_log u hu
    rcases order.lt_or_eq with less | rfl
    · filter_upwards [(gaps j least less).eventually_ge_atTop 0, eventually_gt_atTop P.start] with u gap hu
      rw [← base u hu]
      exact sub_nonneg.mp gap
    · filter_upwards [eventually_gt_atTop P.start] with u hu
      exact (base u hu).ge
  have beyond {r : Fin k} (h : (F.freeNode l).val < (F.freeNode r).val) : ∀ z, Q.freeLog z r = P.freeLog z r :=
    later r (F.freeNode.lt_iff_lt.mp h)
  rcases freeRule_form (rules l) with ⟨last, formula⟩ | ⟨next, c, cap, connected, hc, caps, formula⟩ |
      ⟨length, chain, terminal, c, nonzero, first, last, links, formula⟩ <;>
    rcases freeRule_form (rules' l) with ⟨last', formula'⟩ | ⟨next', c', cap', connected', hc', caps', formula'⟩ |
      ⟨length', chain', terminal', c', nonzero', first', last', links', formula'⟩
  · exact fun z => (formula' z).trans (formula z).symm
  · have := (F.freeNode next').isLt
    omega
  · have := (chain' 0).isLt
    omega
  · have := (F.freeNode next).isLt
    omega
  · -- two gaps over the same node
    obtain rfl : next' = next := F.freeNode.injective (Fin.ext (connected'.trans connected.symm))
    have same := beyond (r := next') (by omega)
    have term : gapTerm Q.freeLog c' cap' = gapTerm P.freeLog c' cap' := by
      funext z
      cases cap' with
      | none => rfl
      | some e => simp only [gapTerm, later e.1 (caps' e rfl).1 z]
    have close : ∀ᶠ u in atTop, ∀ j, l ≤ j → |gapValue (c * Real.exp u) (capInverse a cap u) -
        gapValue (c' * Real.exp u) (capInverse a cap' u)| ≤ Real.exp (-(a j u)) := by
      filter_upwards [near, real] with u h re j hj
      have d := h j hj
      rw [formula u, formula' u, same u, add_sub_add_left_eq_sub, term,
        gapTerm_real (fun e h => (caps e h).2) fun e _ => re e.1,
        gapTerm_real (fun e h => (caps' e h).2) fun e _ => re e.1, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm] at d
      exact d
    obtain ⟨rfl, rfl⟩ := gap_data_eq l floor gaps hc hc' (fun e h => (caps e h).2) (fun e h => (caps' e h).2)
      (fun e h => (caps e h).1) (fun e h => (caps' e h).1) close
    intro z
    rw [formula' z, formula z, same z, term]
  · have link := links' ⟨0, nonzero'⟩
    exact (link.1 ⟨next, Fin.ext (connected.trans first'.symm)⟩).elim
  · have := (chain 0).isLt
    omega
  · have link := links ⟨0, nonzero⟩
    exact (link.1 ⟨next', Fin.ext (connected'.trans first.symm)⟩).elim
  · -- two towers in the same terminal node
    obtain ⟨rfl, rfl⟩ := leadingChain_unique (Fin.ext (first.trans first'.symm)) last last' links links'
    have order : StrictMono chain := Fin.strictMono_iff_lt_succ.mpr fun i => (links i).2.1
    have same := beyond (r := terminal) (by
      have bound := order.monotone (Fin.zero_le (Fin.last length))
      rw [last, Fin.le_def] at bound
      omega)
    have amplitude : c' = c := by
      by_contra different
      have gap : 0 < |c' - c| := abs_pos.mpr (sub_ne_zero.mpr different)
      obtain ⟨u, h, low, big⟩ := (near.and (floor.and
        (Real.tendsto_exp_atTop.eventually_gt_atTop (1 / |c' - c|)))).exists
      have d := (h l le_rfl).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((Real.exp_pos u).le.trans (low l))))
      rw [formula u, formula' u, same u, add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal] at d
      rw [div_lt_iff₀ gap] at big
      linarith only [d, big, mul_comm (Real.exp u) |c' - c|]
    intro z
    rw [formula' z, formula z, same z, amplitude]

/-! ## One point of a band -/

theorem int_twoPiI_im (N : ℤ) : ((N : ℂ) * (2 * Real.pi * Complex.I)).im = N * (2 * Real.pi) := by
  simp [Complex.mul_im, Complex.mul_re]

theorem int_twoPiI_re (N : ℤ) : ((N : ℂ) * (2 * Real.pi * Complex.I)).re = 0 := by
  simp [Complex.mul_im, Complex.mul_re]

/-- The bound of the logarithms of a path near one time bounds each logarithm on the ball. -/
theorem norm_le_pathSize {Q : FreePath F} (rules : FollowsFreeRules Q) {z' v : ℂ} (hv : v ∈ closedBall z' 2) (l : Fin k) :
    ‖Q.freeLog v l‖ ≤ pathSize Q.freeLog z' := by
  have cont : Continuous fun x => ∑ l, ‖Q.freeLog x l‖ :=
    continuous_finset_sum _ fun l _ => ((continuous_apply l).comp rules.freeLog_entire.continuous).norm
  have bdd : BddAbove ((fun x => ∑ l, ‖Q.freeLog x l‖) '' closedBall z' 2) :=
    ((isCompact_closedBall z' 2).image cont).bddAbove
  have single : ‖Q.freeLog v l‖ ≤ ∑ l, ‖Q.freeLog v l‖ :=
    Finset.single_le_sum (f := fun l => ‖Q.freeLog v l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  exact single.trans (le_csSup bdd ⟨v, hv, rfl⟩)

/-- At a point of small height whose last scale has imaginary part below `π - 1`, free inputs of one path extremely
near to those of another path at some time below the first period give that time, and then the logarithms of the two
paths at the point agree up to multiples of `2 π i`, within the inverse square exponential of the bound of the second
path near its time, which also bounds the real logarithms of the first.
Source: `02-flags.tex:288–336`; `04-calculus.tex:223–241,998–1004`. -/
theorem room_point_close {P Q : FreePath F} (rulesP : FollowsFreeRules P) (rulesQ : FollowsFreeRules Q) {z z' : ℂ}
    (re0 : 0 ≤ z.re) (im1 : |z.im| ≤ 1) (imExp : |(Complex.exp z).im| ≤ Real.pi - 1)
    (low' : |z'.im| < Real.pi) (inner' : |(Complex.exp z').im| < Real.pi)
    (close : ∀ l, ‖Complex.exp (P.freeLog z l) - Complex.exp (Q.freeLog z' l)‖ <
      ‖Complex.exp (Q.freeLog z' l)‖ * Real.exp (-Real.exp (Real.exp (pathSize Q.freeLog z')))) :
    ∃ S : ℝ, 0 ≤ S ∧ S = pathSize Q.freeLog z' ∧ ‖z' - z‖ ≤ 9 / 4 * Real.exp (-Real.exp (Real.exp S)) ∧
      (∀ l, (P.freeLog z l).re ≤ S + 1) ∧
      ∀ l, ∃ N : ℤ, ‖Q.freeLog z l - P.freeLog z l - N * (2 * Real.pi * Complex.I)‖ ≤
        3 * (1 + S) * Real.exp (-Real.exp (Real.exp S)) := by
  set S := pathSize Q.freeLog z' with hS
  have centre : z' ∈ closedBall z' 2 := mem_closedBall_self zero_le_two
  have bound (v : ℂ) (hv : v ∈ closedBall z' 2) (l : Fin k) : ‖Q.freeLog v l‖ ≤ S := norm_le_pathSize rulesQ hv l
  obtain ⟨least, hleast⟩ := P.smallest_free
  have lastNode : (F.freeNode least).val + 1 = m := by rw [hleast]; exact P.smallest_last
  have S0 : 0 ≤ S := (norm_nonneg _).trans (bound z' centre least)
  set ε := Real.exp (-Real.exp (Real.exp S)) with hε
  have ε0 : 0 < ε := Real.exp_pos _
  have tiny := tolerance_tiny S0
  have third : ε ≤ 1 / 3 := by
    have h1 : Real.exp (-(2 * S)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith only [tiny, h1, S0, ε0]
  have ratio (l : Fin k) : ‖Complex.exp (P.freeLog z l - Q.freeLog z' l) - 1‖ ≤ ε := by
    have h := close l
    have ne := Complex.exp_ne_zero (Q.freeLog z' l)
    rw [Complex.exp_sub, ← div_self ne, ← sub_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr ne), mul_comm]
    exact h.le
  -- the time
  have clock : ‖Complex.exp z - Complex.exp z'‖ ≤ 3 / 2 * ε := by
    have h := ratio least
    rw [last_freeLog rulesP lastNode, last_freeLog rulesQ lastNode] at h
    obtain ⟨N, hN⟩ := exists_int_near_of_exp h (by linarith only [third])
    have imN := (Complex.abs_im_le_norm _).trans hN
    have zero : N = 0 := by
      by_contra ne
      have one : (1 : ℝ) ≤ |(N : ℝ)| := by
        have := Int.one_le_abs ne
        exact_mod_cast this
      rw [Complex.sub_im, Complex.sub_im, int_twoPiI_im] at imN
      have e1 := abs_le.mp imExp
      have e2 := abs_lt.mp inner'
      have big : 2 * Real.pi ≤ |(N : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith only [one, Real.pi_pos]
      have triangle := abs_sub_abs_le_abs_sub ((N : ℝ) * (2 * Real.pi))
        ((Complex.exp z).im - (Complex.exp z').im)
      have h' : |(Complex.exp z).im - (Complex.exp z').im - (N : ℝ) * (2 * Real.pi)| ≤ 3 / 2 * ε := imN
      rw [abs_sub_comm] at h'
      have diff : |(Complex.exp z).im - (Complex.exp z').im| < 2 * Real.pi - 1 := by
        rw [abs_lt]; constructor <;> linarith
      linarith only [triangle, h', diff, big, third]
    rw [zero] at hN
    simpa using hN
  have expz : 1 ≤ ‖Complex.exp z‖ := by
    rw [Complex.norm_exp]
    exact Real.one_le_exp re0
  have time : ‖z' - z‖ ≤ 9 / 4 * ε := by
    have h : ‖Complex.exp (z' - z) - 1‖ ≤ 3 / 2 * ε := by
      have ne := Complex.exp_ne_zero z
      rw [Complex.exp_sub, ← div_self ne, ← sub_div, norm_div, norm_sub_rev]
      exact (div_le_self (norm_nonneg _) expz).trans clock
    obtain ⟨N, hN⟩ := exists_int_near_of_exp h (by linarith only [third])
    have imN := (Complex.abs_im_le_norm _).trans hN
    have zero : N = 0 := by
      by_contra ne
      have one : (1 : ℝ) ≤ |(N : ℝ)| := by
        have := Int.one_le_abs ne
        exact_mod_cast this
      rw [Complex.sub_im, Complex.sub_im, int_twoPiI_im] at imN
      have e1 := abs_le.mp im1
      have e2 := abs_lt.mp low'
      have big : 2 * Real.pi ≤ |(N : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith only [one, Real.pi_pos]
      have triangle := abs_sub_abs_le_abs_sub ((N : ℝ) * (2 * Real.pi)) (z'.im - z.im)
      have h' : |z'.im - z.im - (N : ℝ) * (2 * Real.pi)| ≤ 3 / 2 * (3 / 2 * ε) := imN
      rw [abs_sub_comm] at h'
      have diff : |z'.im - z.im| < Real.pi + 1 := by
        rw [abs_lt]; constructor <;> linarith
      have pi3 := Real.pi_gt_three
      linarith only [triangle, h', diff, big, third, pi3]
    rw [zero] at hN
    have : ‖z' - z‖ ≤ 3 / 2 * (3 / 2 * ε) := by simpa using hN
    linarith only [this]
  have inside : z ∈ ball z' 2 := by
    rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub]
    linarith only [time, third]
  have move (l : Fin k) : ‖Q.freeLog z l - Q.freeLog z' l‖ ≤ S * (9 / 4 * ε) := by
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun v => Q.freeLog v l) (c := z') (R₁ := 2)
      (R₂ := 2 * S) (differentiable_pi.mp rulesQ.freeLog_entire l).differentiableOn (fun v hv => by
        rw [mem_closedBall, dist_eq_norm]
        linarith only [norm_sub_le (Q.freeLog v l) (Q.freeLog z' l), bound v (ball_subset_closedBall hv) l,
          bound z' centre l]) inside
    rw [dist_eq_norm, dist_eq_norm, mul_div_cancel_left₀ S two_ne_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ S0)
    rw [← norm_neg, neg_sub]
    exact time
  refine ⟨S, S0, hS, time, fun l => ?_, fun l => ?_⟩
  · obtain ⟨N, hN⟩ := exists_int_near_of_exp (ratio l) (by linarith only [third])
    have re := (Complex.abs_re_le_norm _).trans hN
    rw [Complex.sub_re, Complex.sub_re, int_twoPiI_re, sub_zero] at re
    have q := (Complex.re_le_norm (Q.freeLog z' l)).trans (bound z' centre l)
    have r' := (abs_le.mp re).2
    nlinarith only [r', q, third, ε0]
  · obtain ⟨N, hN⟩ := exists_int_near_of_exp (ratio l) (by linarith only [third])
    refine ⟨-N, ?_⟩
    have split : Q.freeLog z l - P.freeLog z l - ((-N : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
        (Q.freeLog z l - Q.freeLog z' l) - (P.freeLog z l - Q.freeLog z' l - N * (2 * Real.pi * Complex.I)) := by
      push_cast
      ring
    rw [split]
    refine (norm_sub_le _ _).trans ?_
    have total : S * (9 / 4 * ε) + 3 / 2 * ε ≤ 3 * (1 + S) * ε := by nlinarith only [S0, ε0]
    linarith only [move l, hN, total]

/-! ## A segment of points of a band -/

/-- The tolerance of the marks lies below the square root of the inverse double exponential. -/
theorem tolerance_half {S : ℝ} (hS : 0 ≤ S) :
    3 * (1 + S) * Real.exp (-Real.exp (Real.exp S)) ≤ Real.exp (-(Real.exp (Real.exp S) / 2)) := by
  set x := Real.exp (Real.exp S) with hx
  have q1 := Real.quadratic_le_exp_of_nonneg (Real.exp_pos S).le
  have q2 : 1 + S ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
  have e2 : 1 + 2 * S ≤ Real.exp S ^ 2 := by nlinarith
  have big : 5 / 4 + S ≤ x / 2 := by rw [hx]; nlinarith
  have e125 : (3 : ℝ) ≤ Real.exp (5 / 4) := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 4 by norm_num)
    nlinarith
  have key : 3 * (1 + S) ≤ Real.exp (x / 2) := by
    calc 3 * (1 + S) ≤ Real.exp (5 / 4) * Real.exp S := mul_le_mul e125 q2 (by linarith) (Real.exp_pos _).le
      _ = Real.exp (5 / 4 + S) := by rw [Real.exp_add]
      _ ≤ Real.exp (x / 2) := Real.exp_le_exp.mpr big
  have split : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by rw [← Real.exp_add]; ring_nf
  have inv : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [split]
  calc 3 * (1 + S) * (Real.exp (-(x / 2)) * Real.exp (-(x / 2)))
      ≤ Real.exp (x / 2) * (Real.exp (-(x / 2)) * Real.exp (-(x / 2))) :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = Real.exp (-(x / 2)) := by rw [← mul_assoc, inv, one_mul]

theorem norm_int_twoPiI (N : ℤ) : ‖(N : ℂ) * (2 * Real.pi * Complex.I)‖ = |(N : ℝ)| * (2 * Real.pi) := by
  rw [norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]

/-- Along a segment, a continuous function near the multiples of `2 π i` is near one of them. -/
theorem exists_int_on_segment {g : ℝ → ℂ} {H η : ℝ} (cont : Continuous g) (H0 : 0 ≤ H) (small : η ≤ 1 / 6)
    (each : ∀ t ∈ Set.Icc (0 : ℝ) H, ∃ N : ℤ, ‖g t - N * (2 * Real.pi * Complex.I)‖ ≤ η) :
    ∃ N : ℤ, ∀ t ∈ Set.Icc (0 : ℝ) H, ‖g t - N * (2 * Real.pi * Complex.I)‖ ≤ η := by
  obtain ⟨N, hN⟩ := each 0 ⟨le_rfl, H0⟩
  have apart (M : ℤ) (ne : M ≠ N) (t : ℝ) :
      2 * Real.pi ≤ ‖g t - N * (2 * Real.pi * Complex.I)‖ + ‖g t - M * (2 * Real.pi * Complex.I)‖ := by
    have one : (1 : ℝ) ≤ |((M - N : ℤ) : ℝ)| := by
      have := Int.one_le_abs (sub_ne_zero.mpr ne)
      exact_mod_cast this
    have form : ((M - N : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
        (g t - N * (2 * Real.pi * Complex.I)) - (g t - M * (2 * Real.pi * Complex.I)) := by push_cast; ring
    have tri := norm_sub_le (g t - N * (2 * Real.pi * Complex.I)) (g t - M * (2 * Real.pi * Complex.I))
    rw [← form, norm_int_twoPiI] at tri
    nlinarith [Real.pi_pos]
  set U := {t : ℝ | ‖g t - N * (2 * Real.pi * Complex.I)‖ < 1 / 3}
  set V := {t : ℝ | 1 / 2 < ‖g t - N * (2 * Real.pi * Complex.I)‖}
  have hU : IsOpen U := isOpen_lt (cont.sub continuous_const).norm continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const (cont.sub continuous_const).norm
  have disj : Disjoint U V := Set.disjoint_left.mpr fun t hu hv => by
    simp only [U, V, Set.mem_setOf_eq] at hu hv
    linarith
  have cover : Set.Icc 0 H ⊆ U ∪ V := by
    intro t ht
    obtain ⟨M, hM⟩ := each t ht
    by_cases same : M = N
    · left
      subst same
      simp only [U, Set.mem_setOf_eq]
      linarith
    · right
      simp only [V, Set.mem_setOf_eq]
      have := apart M same t
      linarith [Real.pi_gt_three]
  have start : (0 : ℝ) ∈ U := by
    simp only [U, Set.mem_setOf_eq]
    linarith
  have sub := IsPreconnected.subset_left_of_subset_union hU hV disj cover ⟨0, ⟨le_rfl, H0⟩, start⟩
    isPreconnected_Icc
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨M, hM⟩ := each t ht
  by_cases same : M = N
  · subst same
    exact hM
  · have inU : ‖g t - N * (2 * Real.pi * Complex.I)‖ < 1 / 3 := by
      have := sub ht
      simpa only [U, Set.mem_setOf_eq] using this
    have := apart M same t
    linarith [Real.pi_gt_three]

/-- A weight of a free gap: its amplitude and its cap. -/
def gapWeight (c : ℝ) : Option (Fin k × ℝ) → ℝ
  | none => c + 1
  | some e => 2 * e.2 + 1 + c / e.2

/-- A gap is bounded by an exponential of the bounds of its cap node and of its exponential. -/
theorem norm_gapTerm_le {log : ℂ → Fin k → ℂ} {c S W : ℝ} {cap : Option (Fin k × ℝ)} (hc : 0 < c)
    (pos : ∀ e ∈ cap, 0 < e.2) {w : ℂ} (hS : ∀ e ∈ cap, ‖log w e.1‖ ≤ S) (hW : ‖Complex.exp w‖ ≤ W) (S0 : 0 ≤ S) :
    ‖gapTerm log c cap w‖ ≤ Real.exp (gapWeight c cap * (1 + W) * Real.exp S) := by
  have W0 : 0 ≤ W := (norm_nonneg _).trans hW
  have eS : 1 ≤ Real.exp S := Real.one_le_exp S0
  cases cap with
  | none =>
    simp only [gapTerm, gapWeight]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    calc c * ‖Complex.exp w‖ ≤ c * W := mul_le_mul_of_nonneg_left hW hc.le
      _ ≤ (c + 1) * (1 + W) * Real.exp S := by
          have := mul_le_mul_of_nonneg_left eS (show 0 ≤ (c + 1) * (1 + W) by positivity)
          nlinarith
      _ ≤ Real.exp ((c + 1) * (1 + W) * Real.exp S) := by linarith [Real.add_one_le_exp ((c + 1) * (1 + W) * Real.exp S)]
  | some e =>
    obtain ⟨node, t⟩ := e
    have ht : 0 < t := pos _ rfl
    have hE := hS _ rfl
    simp only [gapTerm, gapWeight] at hE ⊢
    set E := Complex.exp (log w node) with hEdef
    have Enorm : ‖E‖ ≤ Real.exp S := by
      rw [hEdef, Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hE)
    have Einv : (‖E‖)⁻¹ ≤ Real.exp S := by
      rw [hEdef, Complex.norm_exp, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith [(neg_le_abs (log w node).re).trans (Complex.abs_re_le_norm _)])
    have E0 : 0 < ‖E‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have σ : ‖(c : ℂ) * Complex.exp w / ((t : ℂ) * E)‖ ≤ c / t * W * Real.exp S := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hc, abs_of_pos ht, div_eq_mul_inv, mul_inv]
      calc c * ‖Complex.exp w‖ * (t⁻¹ * ‖E‖⁻¹) ≤ c * W * (t⁻¹ * Real.exp S) := by gcongr
        _ = c / t * W * Real.exp S := by ring
    have expσ : ‖Complex.exp (-((c : ℂ) * Complex.exp w / ((t : ℂ) * E)))‖ ≤ Real.exp (c / t * W * Real.exp S) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [norm_neg]
      exact σ
    have one : ‖1 - Complex.exp (-((c : ℂ) * Complex.exp w / ((t : ℂ) * E)))‖ ≤ 2 * Real.exp (c / t * W * Real.exp S) := by
      have e1 : 1 ≤ Real.exp (c / t * W * Real.exp S) := Real.one_le_exp (by positivity)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have t2 : 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    calc t * ‖E‖ * ‖1 - Complex.exp (-((c : ℂ) * Complex.exp w / ((t : ℂ) * E)))‖
        ≤ t * Real.exp S * (2 * Real.exp (c / t * W * Real.exp S)) := by gcongr
      _ = (2 * t) * Real.exp (S + c / t * W * Real.exp S) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (2 * t) * Real.exp (S + c / t * W * Real.exp S) :=
          mul_le_mul_of_nonneg_right t2 (Real.exp_pos _).le
      _ = Real.exp (2 * t + S + c / t * W * Real.exp S) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((2 * t + 1 + c / t) * (1 + W) * Real.exp S) := by
          refine Real.exp_le_exp.mpr ?_
          have sS : S ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
          have ct : 0 ≤ c / t := by positivity
          nlinarith [mul_nonneg ct W0, mul_nonneg ht.le W0]

/-- Far out a double exponential beats a fixed multiple of an exponential. -/
theorem exists_double_exp_large (C a : ℝ) (C0 : 0 ≤ C) (a0 : 0 ≤ a) : ∃ S₀ : ℝ, 5 ≤ S₀ ∧ ∀ S, S₀ ≤ S →
    2 * (C * Real.exp (2 * S) + (Real.log 4 + (S + 2))) * (3 + a) + (Real.log 2 + (S + 2)) ≤
      Real.exp (Real.exp S) / 2 := by
  set D := 2 * (C + 5) * (3 + a) + 5 with hD
  have D0 : 0 < D := by positivity
  refine ⟨max 5 (Real.log (2 * D)), le_max_left _ _, fun S hS => ?_⟩
  have S5 : 5 ≤ S := (le_max_left _ _).trans hS
  have SD : Real.log (2 * D) ≤ S := (le_max_right _ _).trans hS
  have eD : 2 * D ≤ Real.exp S := by
    calc 2 * D = Real.exp (Real.log (2 * D)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp S := Real.exp_le_exp.mpr SD
  have e2 : Real.exp (2 * S) = Real.exp S * Real.exp S := by rw [← Real.exp_add]; ring_nf
  have eS1 : 1 ≤ Real.exp S := Real.one_le_exp (by linarith)
  have sS : S ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
  have l2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have l4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have l20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have l40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have small1 : Real.log 4 + (S + 2) ≤ 5 * Real.exp (2 * S) := by rw [e2]; nlinarith
  have small2 : Real.log 2 + (S + 2) ≤ 5 * Real.exp (2 * S) := by rw [e2]; nlinarith
  have left : 2 * (C * Real.exp (2 * S) + (Real.log 4 + (S + 2))) * (3 + a) + (Real.log 2 + (S + 2)) ≤
      D * Real.exp (2 * S) := by
    rw [hD]
    have e2p : 0 ≤ Real.exp (2 * S) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right small1 (show 0 ≤ 2 * (3 + a) by positivity)]
  have cube := Real.pow_div_factorial_le_exp (x := S) (by linarith) 3
  have four : 4 * S ≤ Real.exp S := by
    have sq : 25 ≤ S ^ 2 := by nlinarith
    have cubic : 24 * S ≤ S ^ 3 := by
      have : S ^ 3 = S * S ^ 2 := by ring
      rw [this]
      nlinarith
    norm_num [Nat.factorial] at cube
    linarith
  have right : Real.exp (4 * S) ≤ Real.exp (Real.exp S) := Real.exp_le_exp.mpr four
  have e4 : Real.exp (4 * S) = Real.exp (2 * S) * (Real.exp S * Real.exp S) := by
    rw [← e2, ← Real.exp_add]; ring_nf
  have : D * Real.exp (2 * S) ≤ Real.exp (4 * S) / 2 := by
    rw [e4, ← e2]
    have : 2 * D ≤ Real.exp (2 * S) := by rw [e2]; nlinarith
    nlinarith [Real.exp_pos (2 * S)]
  linarith

private theorem exp_add_exp_le {x y z : ℝ} (hx : x ≤ z) (hy : y ≤ z) : Real.exp x + Real.exp y ≤ Real.exp (z + 1) := by
  have e1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  have := Real.exp_le_exp.mpr hx
  have := Real.exp_le_exp.mpr hy
  nlinarith [Real.exp_pos z]

private theorem gapWeight_pos {c : ℝ} (hc : 0 < c) {cap : Option (Fin k × ℝ)} (pos : ∀ e ∈ cap, 0 < e.2) :
    0 < gapWeight c cap := by
  cases cap with
  | none => simp only [gapWeight]; linarith
  | some e =>
    have := pos e rfl
    simp only [gapWeight]
    positivity

/-- **The size of one node.** With the later nodes equal, the difference of two explicit free paths at one node is
bounded by an exponential of a multiple of the square exponential of a bound of the later nodes and the time. -/
theorem node_size {P Q : FreePath F} (rulesP : FollowsFreeRules P) (rulesQ : FollowsFreeRules Q) (l : Fin k)
    (later : ∀ r, l < r → ∀ z, Q.freeLog z r = P.freeLog z r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℂ) (S : ℝ), 1 ≤ S → (∀ r, l < r → ‖P.freeLog w r‖ ≤ S) →
      ‖Complex.exp w‖ ≤ Real.exp 1 * S → ‖Q.freeLog w l - P.freeLog w l‖ ≤ Real.exp (C * Real.exp (2 * S)) := by
  obtain ⟨A, q, B, tuning, rules⟩ := rulesP
  obtain ⟨A', q', B', tuning', rules'⟩ := rulesQ
  have beyond {r : Fin k} (h : (F.freeNode l).val < (F.freeNode r).val) : ∀ z, Q.freeLog z r = P.freeLog z r :=
    later r (F.freeNode.lt_iff_lt.mp h)
  have square (S : ℝ) (S1 : 1 ≤ S) : (1 + Real.exp 1 * S) * Real.exp S ≤ (1 + Real.exp 1) * Real.exp (2 * S) := by
    have sS : S ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
    have e2 : Real.exp (2 * S) = Real.exp S * Real.exp S := by rw [← Real.exp_add]; ring_nf
    have eS := Real.one_le_exp (show (0 : ℝ) ≤ S by linarith)
    have e0 := Real.exp_pos (1 : ℝ)
    rw [e2]
    nlinarith [mul_le_mul_of_nonneg_left sS (show 0 ≤ Real.exp 1 * Real.exp S by positivity)]
  rcases freeRule_form (rules l) with ⟨last, formula⟩ | ⟨next, c, cap, connected, hc, caps, formula⟩ |
      ⟨length, chain, terminal, c, nonzero, first, last, links, formula⟩ <;>
    rcases freeRule_form (rules' l) with ⟨last', formula'⟩ | ⟨next', c', cap', connected', hc', caps', formula'⟩ |
      ⟨length', chain', terminal', c', nonzero', first', last', links', formula'⟩
  · refine ⟨0, le_rfl, fun w S _ _ _ => ?_⟩
    rw [formula' w, formula w, sub_self, norm_zero]
    exact (Real.exp_pos _).le
  · have := (F.freeNode next').isLt
    omega
  · have := (chain' 0).isLt
    omega
  · have := (F.freeNode next).isLt
    omega
  · obtain rfl : next' = next := F.freeNode.injective (Fin.ext (connected'.trans connected.symm))
    have same := beyond (r := next') (by omega)
    have term : gapTerm Q.freeLog c' cap' = gapTerm P.freeLog c' cap' := by
      funext z
      cases cap' with
      | none => rfl
      | some e => simp only [gapTerm, later e.1 (caps' e rfl).1 z]
    have wt := gapWeight_pos hc fun e h => (caps e h).2
    have wt' := gapWeight_pos hc' fun e h => (caps' e h).2
    refine ⟨(gapWeight c cap + gapWeight c' cap' + 1) * (1 + Real.exp 1), by positivity, fun w S S1 hS hW => ?_⟩
    rw [formula' w, formula w, same w, add_sub_add_left_eq_sub, term]
    have g := norm_gapTerm_le hc (fun e h => (caps e h).2) (fun e h => hS e.1 (caps e h).1) hW (by linarith)
    have g' := norm_gapTerm_le hc' (fun e h => (caps' e h).2) (fun e h => hS e.1 (caps' e h).1) hW (by linarith)
    have sq := square S S1
    have bound (x : ℝ) (x0 : 0 ≤ x) (hx : x ≤ gapWeight c cap + gapWeight c' cap') :
        x * (1 + Real.exp 1 * S) * Real.exp S ≤ (gapWeight c cap + gapWeight c' cap') * (1 + Real.exp 1) * Real.exp (2 * S) := by
      calc x * (1 + Real.exp 1 * S) * Real.exp S = x * ((1 + Real.exp 1 * S) * Real.exp S) := by ring
        _ ≤ (gapWeight c cap + gapWeight c' cap') * ((1 + Real.exp 1) * Real.exp (2 * S)) := by
          refine mul_le_mul hx sq (by positivity) (by linarith)
        _ = _ := by ring
    have total := exp_add_exp_le (bound _ wt'.le (by linarith)) (bound _ wt.le (by linarith))
    refine (norm_sub_le _ _).trans ((add_le_add g' g).trans (total.trans (Real.exp_le_exp.mpr ?_)))
    have e2 : 1 ≤ Real.exp (2 * S) := Real.one_le_exp (by linarith)
    have e1 : 1 ≤ (1 + Real.exp 1) * Real.exp (2 * S) := by nlinarith only [e2, Real.exp_pos (1 : ℝ)]
    have expand : (gapWeight c cap + gapWeight c' cap' + 1) * (1 + Real.exp 1) * Real.exp (2 * S) =
        (gapWeight c cap + gapWeight c' cap') * (1 + Real.exp 1) * Real.exp (2 * S) +
          (1 + Real.exp 1) * Real.exp (2 * S) := by ring
    linarith
  · have link := links' ⟨0, nonzero'⟩
    exact (link.1 ⟨next, Fin.ext (connected.trans first'.symm)⟩).elim
  · have := (chain 0).isLt
    omega
  · have link := links ⟨0, nonzero⟩
    exact (link.1 ⟨next', Fin.ext (connected'.trans first.symm)⟩).elim
  · obtain ⟨rfl, rfl⟩ := leadingChain_unique (Fin.ext (first.trans first'.symm)) last last' links links'
    have order : StrictMono chain := Fin.strictMono_iff_lt_succ.mpr fun i => (links i).2.1
    have same := beyond (r := terminal) (by
      have bound := order.monotone (Fin.zero_le (Fin.last length))
      rw [last, Fin.le_def] at bound
      omega)
    refine ⟨|c' - c| * Real.exp 1, by positivity, fun w S S1 _ hW => ?_⟩
    rw [formula' w, formula w, same w, add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have sS : S ≤ Real.exp (2 * S) := by linarith [Real.add_one_le_exp (2 * S)]
    calc |c' - c| * ‖Complex.exp w‖ ≤ |c' - c| * (Real.exp 1 * S) := mul_le_mul_of_nonneg_left hW (abs_nonneg _)
      _ ≤ |c' - c| * Real.exp 1 * Real.exp (2 * S) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sS (Real.exp_pos _).le) (abs_nonneg _)
      _ ≤ Real.exp (|c' - c| * Real.exp 1 * Real.exp (2 * S)) := by
          linarith [Real.add_one_le_exp (|c' - c| * Real.exp 1 * Real.exp (2 * S))]

/-- A point of a band for two paths: small height, last scale below `π - 1`, and free inputs of the first path
extremely near to those of the second at some time below the first period. -/
def BandPoint (P Q : FreePath F) (v : ℂ) : Prop :=
  0 ≤ v.re ∧ |v.im| ≤ 1 ∧ |(Complex.exp v).im| ≤ Real.pi - 1 ∧ ∃ z' : ℂ, |z'.im| < Real.pi ∧
    |(Complex.exp z').im| < Real.pi ∧ ∀ l, ‖Complex.exp (P.freeLog v l) - Complex.exp (Q.freeLog z' l)‖ <
      ‖Complex.exp (Q.freeLog z' l)‖ * Real.exp (-Real.exp (Real.exp (pathSize Q.freeLog z')))

/-- The bound of the logarithms of a path on a closed ball. -/
def ballSize (path : ℂ → Fin k → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
  sSup ((fun x => ∑ l, ‖path x l‖) '' closedBall c r)

theorem ballSize_bdd {Q : FreePath F} (rules : FollowsFreeRules Q) (c : ℂ) (r : ℝ) :
    BddAbove ((fun x => ∑ l, ‖Q.freeLog x l‖) '' closedBall c r) := by
  have cont : Continuous fun x => ∑ l, ‖Q.freeLog x l‖ :=
    continuous_finsetSum _ fun l _ => ((continuous_apply l).comp rules.freeLog_entire.continuous).norm
  exact ((isCompact_closedBall c r).image cont).bddAbove

theorem norm_le_ballSize {Q : FreePath F} (rules : FollowsFreeRules Q) {c v : ℂ} {r : ℝ} (hv : v ∈ closedBall c r)
    (l : Fin k) : ‖Q.freeLog v l‖ ≤ ballSize Q.freeLog c r := by
  have single : ‖Q.freeLog v l‖ ≤ ∑ l, ‖Q.freeLog v l‖ :=
    Finset.single_le_sum (f := fun l => ‖Q.freeLog v l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  exact single.trans (le_csSup (ballSize_bdd rules c r) ⟨v, hv, rfl⟩)

theorem ballSize_le_pathSize {Q : FreePath F} (rules : FollowsFreeRules Q) {c z' : ℂ} (hc : ‖z' - c‖ ≤ 1) :
    ballSize Q.freeLog c 1 ≤ pathSize Q.freeLog z' := by
  refine csSup_le_csSup (ballSize_bdd rules z' 2) ⟨_, c, mem_closedBall_self zero_le_one, rfl⟩
    (Set.image_mono fun v hv => ?_)
  rw [mem_closedBall, dist_eq_norm] at hv ⊢
  calc ‖v - z'‖ = ‖(v - c) - (z' - c)‖ := by ring_nf
    _ ≤ ‖v - c‖ + ‖z' - c‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith

/-- **Two explicit free paths are equal when at every far real time there is a short segment of points of a band
nearby**, along which the free inputs of the first lie extremely near to those of the second. Node by node from the
last one: with the later nodes equal, the difference at a node is entire, within the tolerance of one multiple of
`2 π i` along the segment and bounded on the unit circle, so it is small at the real time; there it is real, so the
multiple vanishes, and the node is read at real times.
Source: `02-flags.tex:288–336`; `04-calculus.tex:223–241,927–939,998–1004`. -/
theorem freeLog_eq_of_segments {P Q : FreePath F} (rulesP : FollowsFreeRules P) (rulesQ : FollowsFreeRules Q)
    (gaps : ∀ i j : Fin k, i < j → Tendsto (fun u => P.referenceLog (F.freeNode i) u - P.referenceLog (F.freeNode j) u)
      atTop atTop)
    {κ : ℝ} (κ0 : 0 < κ) (κ1 : κ ≤ 1)
    (segments : ∀ᶠ u : ℝ in atTop, ∃ (c ω : ℂ) (y H : ℝ), ‖ω‖ = 1 ∧ ‖(u : ℂ) - c‖ ≤ y ∧ 0 < H ∧
      κ * (y + H) ^ 2 ≤ H ∧ 2 * Real.exp 1 * (y + H) ≤ Real.exp (-1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) H, BandPoint P Q (c + (t : ℂ) * ω)) :
    Q.freeLog = P.freeLog := by
  obtain ⟨least, hleast⟩ := P.smallest_free
  have lastNode : (F.freeNode least).val + 1 = m := by rw [hleast]; exact P.smallest_last
  have entireP := rulesP.freeLog_entire
  have entireQ := rulesQ.freeLog_entire
  suffices all : ∀ l : Fin k, ∀ z, Q.freeLog z l = P.freeLog z l from funext fun z => funext fun l => all l z
  intro l
  induction l using WellFoundedGT.induction with
  | ind l later =>
  refine node_eq_of_real rulesP rulesQ gaps l later ?_
  obtain ⟨C, C0, size⟩ := node_size rulesP rulesQ l later
  set a := Real.log (2 * Real.exp 1 / κ) with ha
  have a0 : 0 ≤ a := Real.log_nonneg (by
    rw [le_div_iff₀ κ0]
    nlinarith [Real.one_le_exp (zero_le_one (α := ℝ))])
  obtain ⟨S₀, S₀5, large⟩ := exists_double_exp_large (C + 3) a (by linarith) a0
  filter_upwards [segments, eventually_gt_atTop P.start, eventually_gt_atTop Q.start,
    eventually_ge_atTop (Real.log S₀ + 1)] with u ⟨c, ω, y, H, hω, hx, H0, thick, small, points⟩ uP uQ uS j lj
  -- the sizes
  have e0 : 0 < Real.exp 1 := Real.exp_pos 1
  have e1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have em1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have y0 : 0 ≤ y := (norm_nonneg _).trans hx
  have e2' : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have yH : y + H ≤ 1 / 4 := by nlinarith only [small, em1, e2', y0, H0]
  set D : ℂ → ℂ := fun z => Q.freeLog z l - P.freeLog z l with hD
  have Ddiff : Differentiable ℂ D :=
    ((differentiable_pi.mp entireQ) l).sub ((differentiable_pi.mp entireP) l)
  set Sb := ballSize Q.freeLog c 1 with hSb
  have inBall (v : ℂ) (hv : ‖v - c‖ ≤ 1) (r : Fin k) : ‖Q.freeLog v r‖ ≤ Sb :=
    norm_le_ballSize rulesQ (by rw [mem_closedBall, dist_eq_norm]; exact hv) r
  have uc : ‖(u : ℂ) - c‖ ≤ 1 := by linarith
  have expc : Real.exp (c.re) ≤ Sb := by
    have h := inBall c (by simp) least
    rwa [last_freeLog rulesQ lastNode, Complex.norm_exp] at h
  have cre : u - 1 ≤ c.re := by
    have := (Complex.abs_re_le_norm ((u : ℂ) - c)).trans hx
    rw [Complex.sub_re, Complex.ofReal_re] at this
    linarith [(abs_le.mp this).2]
  have SbS₀ : S₀ ≤ Sb := by
    have : Real.exp (Real.log S₀) ≤ Real.exp c.re := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_log (by linarith)] at this
    linarith
  have Sb1 : 1 ≤ Sb := by linarith
  -- each point of the segment
  set A := Real.exp (Real.exp Sb) / 2 with hA
  have pointwise : ∀ t ∈ Set.Icc (0 : ℝ) H, ∃ N : ℤ,
      ‖D (c + (t : ℂ) * ω) - N * (2 * Real.pi * Complex.I)‖ ≤ Real.exp (-A) := by
    intro t ht
    obtain ⟨re0, im1, imExp, z', low', inner', close⟩ := points t ht
    obtain ⟨S, S0, hS, time, -, near⟩ := room_point_close rulesP rulesQ re0 im1 imExp low' inner' close
    have tiny := tolerance_tiny S0
    have ε3 : Real.exp (-Real.exp (Real.exp S)) ≤ 1 / 3 := by
      have : Real.exp (-(2 * S)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith only [tiny, this, S0, Real.exp_pos (-Real.exp (Real.exp S))]
    have tc : ‖(t : ℂ) * ω‖ = t := by
      rw [norm_mul, hω, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have close' : ‖z' - c‖ ≤ 1 := by
      calc ‖z' - c‖ = ‖(z' - (c + (t : ℂ) * ω)) + (t : ℂ) * ω‖ := by ring_nf
        _ ≤ ‖z' - (c + (t : ℂ) * ω)‖ + ‖(t : ℂ) * ω‖ := norm_add_le _ _
        _ ≤ 1 := by rw [tc]; linarith [ht.2, time]
    have le : Sb ≤ S := by rw [hS]; exact ballSize_le_pathSize rulesQ close'
    obtain ⟨N, hN⟩ := near l
    refine ⟨N, hN.trans ((tolerance_half S0).trans (Real.exp_le_exp.mpr ?_))⟩
    have : Real.exp (Real.exp Sb) ≤ Real.exp (Real.exp S) := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr le)
    rw [hA]
    linarith
  -- the tolerance is small
  have A2 : 5 / 2 ≤ A := by
    have h1 : Sb ≤ Real.exp Sb := by linarith [Real.add_one_le_exp Sb]
    have h2 : Real.exp Sb ≤ Real.exp (Real.exp Sb) := by linarith [Real.add_one_le_exp (Real.exp Sb)]
    rw [hA]
    linarith
  have η6 : Real.exp (-A) ≤ 1 / 6 := by
    have q := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 / 2 by norm_num)
    have : Real.exp (5 / 2) ≤ Real.exp A := Real.exp_le_exp.mpr A2
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    nlinarith only [q, this]
  obtain ⟨N, hN⟩ := exists_int_on_segment (g := fun t : ℝ => D (c + (t : ℂ) * ω))
    (Ddiff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))) H0.le η6 pointwise
  set f : ℂ → ℂ := fun z => D z - N * (2 * Real.pi * Complex.I) with hf
  have fdiff : Differentiable ℂ f := Ddiff.sub (differentiable_const _)
  -- the bound on the unit circle
  have Dbound (w : ℂ) (hw : ‖w - c‖ ≤ 1) : ‖D w‖ ≤ Real.exp (C * Real.exp (2 * Sb)) := by
    refine size w Sb Sb1 (fun r hr => ?_) ?_
    · rw [← later r hr w]
      exact inBall w hw r
    · rw [Complex.norm_exp]
      have wre : w.re ≤ c.re + 1 := by
        have := (Complex.abs_re_le_norm (w - c)).trans hw
        rw [Complex.sub_re] at this
        linarith [(abs_le.mp this).2]
      calc Real.exp w.re ≤ Real.exp (c.re + 1) := Real.exp_le_exp.mpr wre
        _ = Real.exp 1 * Real.exp c.re := by rw [Real.exp_add, mul_comm]
        _ ≤ Real.exp 1 * Sb := mul_le_mul_of_nonneg_left expc e0.le
  have Nbound : ‖(N : ℂ) * (2 * Real.pi * Complex.I)‖ ≤ Real.exp (C * Real.exp (2 * Sb)) + 1 := by
    have h0 : ‖D c - N * (2 * Real.pi * Complex.I)‖ ≤ Real.exp (-A) := by
      have := hN 0 ⟨le_rfl, H0.le⟩
      simpa only [Complex.ofReal_zero, zero_mul, add_zero] using this
    have tri := norm_sub_le (D c) (D c - N * (2 * Real.pi * Complex.I))
    rw [sub_sub_cancel] at tri
    have dc := Dbound c (by simp)
    linarith
  set Bm := (C + 3) * Real.exp (2 * Sb) with hBm
  have e2Sb : 1 ≤ Real.exp (2 * Sb) := Real.one_le_exp (by linarith)
  have bound : ∀ w ∈ sphere c 1, ‖f w‖ ≤ Real.exp Bm := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have dw := Dbound w hw.le
    have x0 : 0 ≤ C * Real.exp (2 * Sb) := by positivity
    have step : 2 * Real.exp (C * Real.exp (2 * Sb)) + 1 ≤ Real.exp (C * Real.exp (2 * Sb) + 2) := by
      rw [Real.exp_add]
      have q := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      have one := Real.one_le_exp x0
      nlinarith only [q, one]
    calc ‖f w‖ ≤ ‖D w‖ + ‖(N : ℂ) * (2 * Real.pi * Complex.I)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.exp (C * Real.exp (2 * Sb)) + 1 := by linarith
      _ ≤ Real.exp (C * Real.exp (2 * Sb) + 2) := step
      _ ≤ Real.exp Bm := Real.exp_le_exp.mpr (by rw [hBm]; nlinarith only [e2Sb, C0])
  have line : ∀ t ∈ Set.Icc (0 : ℝ) H, ‖f (c + (t : ℂ) * ω)‖ ≤ Real.exp (-A) := hN
  set T := Real.exp (-(Sb + 2)) with hT
  have T0 : 0 < T := Real.exp_pos _
  have T1 : T ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have logs4 : Real.log (4 / T) = Real.log 4 + (Sb + 2) := by
    rw [hT, Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have logs2 : Real.log (2 / T) = Real.log 2 + (Sb + 2) := by
    rw [hT, Real.log_div (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have big : 2 * (Bm + Real.log (4 / T)) * (3 + Real.log (2 * Real.exp 1 / κ)) + Real.log (2 / T) ≤ A := by
    rw [logs4, logs2, ← ha, hBm, hA]
    exact large Sb SbS₀
  have fu := norm_le_of_segment_small fdiff hω bound line hx H0 κ0 κ1 thick small T0 T1 (by positivity) big
  -- at the real time the multiple vanishes
  have Dre : (D u).im = 0 := by
    simp only [hD, Complex.sub_im, Q.freeLog_real u uQ l, P.freeLog_real u uP l, sub_self]
  have N0 : N = 0 := by
    by_contra ne
    have im := (Complex.abs_im_le_norm (f u)).trans fu
    simp only [hf, Complex.sub_im, Dre, int_twoPiI_im, zero_sub, abs_neg] at im
    have one : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs ne
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at im
    have h6 : 2 * Real.pi ≤ |(N : ℝ)| * (2 * Real.pi) := le_mul_of_one_le_left (by positivity) one
    linarith [Real.pi_gt_three]
  have Du : ‖D u‖ ≤ T := by
    have e : f u = D u - (N : ℂ) * (2 * Real.pi * Complex.I) := rfl
    rw [e, N0, Int.cast_zero, zero_mul, sub_zero] at fu
    exact fu
  -- the scales of the node and of the later nodes
  have scale : P.referenceLog (F.freeNode j) u ≤ Sb + 1 := by
    rw [P.free_agreement j u uP]
    refine (Complex.re_le_norm _).trans ?_
    rcases lj.lt_or_eq with lt | eq
    · rw [← later j lt u]
      linarith [inBall u uc j]
    · subst eq
      have tri : ‖P.freeLog u l‖ ≤ ‖Q.freeLog u l‖ + ‖D u‖ := by
        have := norm_sub_le (Q.freeLog (u : ℂ) l) (D u)
        simpa only [hD, sub_sub_cancel] using this
      have := inBall u uc l
      linarith
  calc ‖Q.freeLog u l - P.freeLog u l‖ = ‖D u‖ := rfl
    _ ≤ T := Du
    _ ≤ Real.exp (-(P.referenceLog (F.freeNode j) u)) := Real.exp_le_exp.mpr (by linarith)

#print axioms tolerance_half
#print axioms exists_int_on_segment
#print axioms norm_gapTerm_le
#print axioms exists_double_exp_large
#print axioms node_size
#print axioms norm_le_ballSize
#print axioms ballSize_le_pathSize
#print axioms freeLog_eq_of_segments
#print axioms node_eq_of_real
#print axioms norm_le_pathSize
#print axioms room_point_close

#print axioms exists_int_near_of_exp
#print axioms capTerm_expand
#print axioms tolerance_tiny

end Hilbert16.CleanRoom
