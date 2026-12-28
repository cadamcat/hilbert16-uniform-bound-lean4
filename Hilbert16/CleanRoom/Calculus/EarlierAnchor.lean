import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # A free path read about an earlier anchor

The free rules of a path are homogeneous in the exponential clock. The same free logarithms therefore
follow the rules about every earlier anchor after the start, with the same tunings, once the values of the
path there are taken as the selected scales. The angular rooms keep all their estimates with a larger
constant. A family with a long backstep is in this way a family with any given short one, on the same
paths and with the same first columns.
Source: `02-flags.tex:288–336,429–487,793–805`; `03-separation.tex:959–980`; `04-calculus.tex:36–57`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

section Paths

variable {m k : ℕ} {F : FlagSignature m k}

/-- The same path about another anchor. The marks are read at the new anchor. -/
def earlierPath (P : FreePath F) {a : ℝ} (late : P.start < a) : FreePath F where
  domain := P.domain
  domain_open := P.domain_open
  start := P.start
  ray := P.ray
  anchor := a
  anchor_after_start := late
  freeLog := P.freeLog
  freeLog_analytic := P.freeLog_analytic
  freeLog_real := P.freeLog_real
  referenceBackground := P.referenceBackground
  referenceBackground_smooth := P.referenceBackground_smooth
  referenceLog := P.referenceLog
  referenceLog_smooth := P.referenceLog_smooth
  free_agreement := P.free_agreement
  dependent_agreement := P.dependent_agreement
  smallestNode := P.smallestNode
  smallest_last := P.smallest_last
  smallest_free := P.smallest_free
  smallest_log := P.smallest_log
  uncappedAnchor i := (P.uncappedAnchor i).map fun x => x * Real.exp (a - P.anchor)
  uncapped_positive i x h := by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
    exact mul_pos (P.uncapped_positive i y hy) (Real.exp_pos _)

/-- The selected sequence with the values of a path at one column in place of one term. -/
def columnSequence (A : FlagSequence F) (q : ℕ) (P : FreePath F) {a : ℝ} (late : P.start < a) : FlagSequence F where
  scale := Function.update A.scale q fun i => P.scale i a
  positive r i := by
    by_cases h : r = q
    · subst h
      rw [Function.update_self]
      exact Real.exp_pos _
    · rw [Function.update_of_ne h]
      exact A.positive r i
  diverges i := (A.diverges i).congr' (by
    filter_upwards [eventually_gt_atTop q] with r h
    rw [Function.update_of_ne h.ne'])
  hierarchy i j order := (A.hierarchy i j order).congr' (by
    filter_upwards [eventually_gt_atTop q] with r h
    rw [Function.update_of_ne h.ne'])
  background := Function.update A.background q (P.referenceBackground a)
  backgroundLimit := A.backgroundLimit
  background_converges := A.background_converges.congr' (by
    filter_upwards [eventually_gt_atTop q] with r h
    rw [Function.update_of_ne h.ne'])
  exact_dependency r i dependent := by
    by_cases h : r = q
    · subst h
      simp only [Function.update_self, FreePath.scale, Real.log_exp]
      exact P.dependent_agreement i a late dependent
    · simp only [Function.update_of_ne h]
      exact A.exact_dependency r i dependent

theorem columnSequence_scale (A : FlagSequence F) (q : ℕ) (P : FreePath F) {a : ℝ} (late : P.start < a) (i : Fin m) :
    (columnSequence A q P late).scale q i = P.scale i a := by
  change Function.update A.scale q (fun i => P.scale i a) q i = _
  rw [Function.update_self]

private theorem sameHeight_iff {A A' : FlagSequence F} (same : ∀ᶠ r in atTop, A'.scale r = A.scale r) (i j : Fin m) :
    SameHeight A' i j ↔ SameHeight A i j := by
  have one (i j : Fin m) (N : ℕ) : (∀ᶠ r in atTop, A'.scale r i ≤ (Real.exp^[N]) (A'.scale r j)) ↔
      ∀ᶠ r in atTop, A.scale r i ≤ (Real.exp^[N]) (A.scale r j) :=
    eventually_congr (same.mono fun r h => by rw [h])
  unfold SameHeight
  simp only [one]

theorem columnSequence_capOwner (A : FlagSequence F) (q : ℕ) (P : FreePath F) {a : ℝ} (late : P.start < a)
    (i d : Fin m) (child : Fin k) : CapOwner (columnSequence A q P late) i d child ↔ CapOwner A i d child := by
  have same : ∀ᶠ r in atTop, (columnSequence A q P late).scale r = A.scale r := by
    filter_upwards [eventually_gt_atTop q] with r h
    exact Function.update_of_ne h.ne' _ _
  unfold CapOwner
  simp only [sameHeight_iff same]

private theorem iterate_exp_real (N : ℕ) (x : ℝ) :
    (Complex.exp^[N]) (x : ℂ) = ((Real.exp^[N] x : ℝ) : ℂ) := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← Complex.ofReal_exp, ih]

/-- A rule of a free node, read about an earlier column: it holds for every selected sequence whose term at some index
has the free scales of the path at the column and whose cap owners are those of the old sequence, with the same tuning.
Source: `02-flags.tex:288–336,429–487`; `03-separation.tex:959–980`. -/
theorem globalFreeNodeRule_earlier {A : FlagSequence F} {q : ℕ} {P : FreePath F} {B : ℝ} {tuning : Fin k → ℝ}
    {l : Fin k} (rule : GlobalFreeNodeRule A q P B tuning l) {a : ℝ} (late : P.start < a) (A' : FlagSequence F)
    (q' : ℕ) (scaleAt : ∀ r, A'.scale q' (F.freeNode r) = P.scale (F.freeNode r) a)
    (owners : ∀ i d child, CapOwner A' i d child ↔ CapOwner A i d child) :
    GlobalFreeNodeRule A' q' (earlierPath P late) (B + (a - P.anchor)) tuning l := by
  have rules : ∀ l', l' = l → GlobalFreeNodeRule A q P B tuning l' := fun l' h => h ▸ rule
  let ρ := Real.exp (a - P.anchor)
  have ρPositive : 0 < ρ := Real.exp_pos _
  let L (r : Fin k) : ℝ := (P.freeLog a r).re
  have real (r : Fin k) : P.freeLog a r = (L r : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]; exact P.freeLog_real a late r
  have scale (r : Fin k) : A'.scale q' (F.freeNode r) = Real.exp (L r) := by
    rw [scaleAt, FreePath.scale, P.free_agreement r a late]
  have log (r : Fin k) : Real.log (A'.scale q' (F.freeNode r)) = L r := by
    rw [scale, Real.log_exp]
  have clock (z : ℂ) : Complex.exp (z - (P.anchor : ℂ)) = (ρ : ℂ) * Complex.exp (z - (a : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have here : Complex.exp ((a : ℂ) - (P.anchor : ℂ)) = (ρ : ℂ) := by
    rw [clock, sub_self, Complex.exp_zero, mul_one]
  rcases rules l rfl with ⟨last, formula⟩ | ⟨next, succ, cases⟩ | tower
  · refine .inl ⟨last, fun z => ⟨(formula z).1, ?_⟩⟩
    change (P.uncappedAnchor (F.freeNode l)).map _ = none
    rw [(formula z).2]
    rfl
  · refine .inr (.inl ⟨next, succ, ?_⟩)
    dsimp only at cases ⊢
    rw [log, log]
    rcases cases with ⟨noCap, gapPositive, mark, formula⟩ | ⟨d, child, owner, tuned, gapSmall, floor, unmarked, gapPositive, xPositive, formula⟩
    · have value : L l - L next = (Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next))) * ρ := by
        have h := formula a
        rw [here, real, real] at h
        have h' : L l = L next + (Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next))) * ρ := by
          exact_mod_cast h
        linarith
      refine .inl ⟨?_, ?_, ?_, fun z => ?_⟩
      · rintro ⟨d, child, owner⟩
        exact noCap ⟨d, child, (owners _ _ _).mp owner⟩
      · rw [value]; exact mul_pos gapPositive ρPositive
      · change (P.uncappedAnchor (F.freeNode l)).map _ = _
        rw [mark, value]
        rfl
      · change P.freeLog z l = P.freeLog z next + ((L l - L next : ℝ) : ℂ) * Complex.exp (z - (a : ℂ))
        rw [formula z, clock, value]
        push_cast
        ring
    · set gap := Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next)) with gapDef
      set y₀ := tuning l * A.scale q (F.freeNode child) with y₀Def
      set x₀ := y₀ * Real.log (y₀ / (y₀ - gap)) with x₀Def
      let y := tuning l * Real.exp (L child)
      have yPositive : 0 < y := mul_pos tuned (Real.exp_pos _)
      have value : L l - L next = y * (1 - Real.exp (-(x₀ * ρ / y))) := by
        have h := formula a
        rw [here, real, real, real] at h
        have h' : L l = L next + y * (1 - Real.exp (-(x₀ * ρ / y))) := by
          have cast : ((L l : ℝ) : ℂ) = ((L next + y * (1 - Real.exp (-(x₀ * ρ / y))) : ℝ) : ℂ) := by
            rw [h]
            simp only [y, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
              Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_div]
          exact_mod_cast cast
        linarith
      have ratio : 0 < x₀ * ρ / y := by positivity
      have expSmall : Real.exp (-(x₀ * ρ / y)) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by linarith)
      have rest : y - (L l - L next) = y * Real.exp (-(x₀ * ρ / y)) := by rw [value]; ring
      have newX : y * Real.log (y / (y - (L l - L next))) = x₀ * ρ := by
        rw [rest]
        have quotient : y / (y * Real.exp (-(x₀ * ρ / y))) = Real.exp (x₀ * ρ / y) := by
          rw [Real.exp_neg]
          field_simp
        rw [quotient, Real.log_exp]
        field_simp
      refine .inr ⟨d, child, (owners _ _ _).mpr owner, tuned, ?_, ?_, ?_, ?_⟩
      · rw [scale]
        change L l - L next < y
        rw [value]
        have := Real.exp_pos (-(x₀ * ρ / y))
        nlinarith
      · change Real.rpow (P.scale (F.freeNode child) (a - (B + (a - P.anchor)))) (-(1 / 4 : ℝ)) ≤ tuning l
        rw [show a - (B + (a - P.anchor)) = P.anchor - B by ring]
        exact floor
      · change (P.uncappedAnchor (F.freeNode l)).map _ = none
        rw [unmarked]
        rfl
      · rw [scale]
        change 0 < L l - L next ∧ 0 < y * Real.log (y / (y - (L l - L next))) ∧ ∀ z : ℂ,
          P.freeLog z l = P.freeLog z next + (tuning l : ℂ) * Complex.exp (P.freeLog z child) *
            (1 - Complex.exp (-(((y * Real.log (y / (y - (L l - L next))) : ℝ) : ℂ) * Complex.exp (z - (a : ℂ)) /
              ((tuning l : ℂ) * Complex.exp (P.freeLog z child)))))
        rw [newX]
        refine ⟨?_, by positivity, fun z => ?_⟩
        · rw [value]
          exact mul_pos yPositive (by linarith)
        · have h := formula z
          rw [clock] at h
          have g (w : ℂ) : ((x₀ * ρ : ℝ) : ℂ) * w = (x₀ : ℂ) * ((ρ : ℂ) * w) := by
            rw [Complex.ofReal_mul x₀ ρ, mul_assoc]
          rw [g]
          exact h
  · obtain ⟨length, chain, terminal, positive, first, last, edges, xPositive, mark, formula⟩ := tower
    refine .inr (.inr ⟨length, chain, terminal, positive, first, last, edges, ?_⟩)
    dsimp only at xPositive mark formula ⊢
    set x₀ := Real.log (A.scale q (F.freeNode l)) - ((Real.exp^[length - 1]) (A.scale q (F.freeNode terminal) ^ 2)) ^ 2
    have value : L l - ((Real.exp^[length - 1]) (Real.exp (L terminal) ^ 2)) ^ 2 = x₀ * ρ := by
      have h := formula a
      rw [here, real, real, ← Complex.ofReal_exp, ← Complex.ofReal_pow, iterate_exp_real] at h
      have h' : L l = ((Real.exp^[length - 1]) (Real.exp (L terminal) ^ 2)) ^ 2 + x₀ * ρ := by exact_mod_cast h
      linarith
    rw [log, scale, value]
    refine ⟨by positivity, ?_, fun z => ?_⟩
    · change (P.uncappedAnchor (F.freeNode l)).map _ = _
      rw [mark]
      rfl
    · change P.freeLog z l = ((Complex.exp^[length - 1]) (Complex.exp (P.freeLog z terminal) ^ 2)) ^ 2 +
        ((x₀ * ρ : ℝ) : ℂ) * Complex.exp (z - (a : ℂ))
      rw [formula z, clock, Complex.ofReal_mul x₀ ρ]
      ring

/-- The free logarithms of a tuned path follow the rules about every column after the start.
Source: `02-flags.tex:288–336,429–487`; `03-separation.tex:959–980`. -/
theorem TunedFreeRules.earlier {P : FreePath F} (h : TunedFreeRules P) {a : ℝ} (late : P.start < a) :
    TunedFreeRules (earlierPath P late) := by
  obtain ⟨A, q, B, tuning, rules, small⟩ := h
  exact ⟨columnSequence A q P late, q, B + (a - P.anchor), tuning, fun l => globalFreeNodeRule_earlier (rules l) late
    (columnSequence A q P late) q (fun r => columnSequence_scale A q P late _)
    (fun i d child => columnSequence_capOwner A q P late i d child), small⟩

/-- A path explicit from a column is explicit from the same column about an earlier anchor. -/
theorem ExplicitPath.earlier {P : FreePath F} {cut : ℝ} (h : ExplicitPath P cut) {a : ℝ} (late : P.start < a) :
    ExplicitPath (earlierPath P late) cut := by
  obtain ⟨A, q, B, tuning, rules, small, marks, start, column⟩ := h
  refine ⟨columnSequence A q P late, q, B + (a - P.anchor), tuning, fun l => globalFreeNodeRule_earlier (rules l) late
    (columnSequence A q P late) q (fun r => columnSequence_scale A q P late _)
    (fun i d child => columnSequence_capOwner A q P late i d child), small, fun i dependent => ?_, ?_, ?_⟩
  · change (P.uncappedAnchor i).map _ = none
    simp [marks i dependent]
  · intro l u later forward
    change P.start < u at later
    change a - (B + (a - P.anchor)) ≤ u at forward
    change P.referenceLog (F.freeNode l) (a - (B + (a - P.anchor))) ≤ P.referenceLog (F.freeNode l) u
    rw [show a - (B + (a - P.anchor)) = P.anchor - B by ring] at forward ⊢
    exact start l u later forward
  · change a - (B + (a - P.anchor)) ≤ cut
    linarith

/-- The marks at an earlier column are comparable with the given ones. -/
theorem earlierPath_exceptional (P : FreePath F) {a D : ℝ} (late : P.start < a) (earlier : a ≤ P.anchor)
    (close : P.anchor - a ≤ D) (j : Fin m) (h : 0 < j.val) :
    (earlierPath P late).enteringExceptional j ≤ P.enteringExceptional j ∧
      P.enteringExceptional j ≤ (1 + 2 * D) * (earlierPath P late).enteringExceptional j ∧
      0 ≤ (earlierPath P late).enteringExceptional j ∧
      ∀ u, Real.exp ((earlierPath P late).enteringExceptional j) * Real.exp (u - a) ≤
        Real.exp D * (Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor)) := by
  have D0 : 0 ≤ D := by linarith
  have shift (u : ℝ) : Real.exp (u - a) = Real.exp (P.anchor - a) * Real.exp (u - P.anchor) := by
    rw [← Real.exp_add]; congr 1; ring
  have grow : Real.exp (P.anchor - a) ≤ Real.exp D := Real.exp_le_exp.mpr close
  let i : Fin m := ⟨j.val - 1, by omega⟩
  have new : (earlierPath P late).enteringExceptional j = (earlierPath P late).exceptional i := by
    unfold FreePath.enteringExceptional; rw [dif_pos h]
  have old : P.enteringExceptional j = P.exceptional i := by
    unfold FreePath.enteringExceptional; rw [dif_pos h]
  rw [new, old]
  have unfoldNew : (earlierPath P late).exceptional i =
      match (P.uncappedAnchor i).map (fun x => x * Real.exp (a - P.anchor)) with
      | none => 1
      | some x => Real.log (2 + x) := rfl
  rw [unfoldNew, FreePath.exceptional]
  cases mark : P.uncappedAnchor i with
  | none =>
    simp only [Option.map_none]
    refine ⟨le_rfl, by linarith, zero_le_one, fun u => ?_⟩
    rw [shift]
    calc Real.exp 1 * (Real.exp (P.anchor - a) * Real.exp (u - P.anchor))
        = Real.exp (P.anchor - a) * (Real.exp 1 * Real.exp (u - P.anchor)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right grow (by positivity)
  | some x =>
    simp only [Option.map_some]
    have xPositive := P.uncapped_positive i x mark
    let s := Real.exp (a - P.anchor)
    have sPositive : 0 < s := Real.exp_pos _
    have sOne : s ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have inverse : Real.exp (P.anchor - a) * s = 1 := by
      rw [← Real.exp_add]; simp
    have eOne : 1 ≤ Real.exp (P.anchor - a) := Real.one_le_exp (by linarith)
    have small : x * s ≤ x := mul_le_of_le_one_right xPositive.le sOne
    have base : (1 : ℝ) / 2 ≤ Real.log (2 + x * s) := by
      have two : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact two.trans (Real.log_le_log two_pos (by have := mul_pos xPositive sPositive; linarith))
    have newPositive : 0 < 2 + x * s := by positivity
    refine ⟨Real.log_le_log newPositive (by linarith), ?_, by linarith, fun u => ?_⟩
    · have bound : 2 + x ≤ Real.exp (P.anchor - a) * (2 + x * s) := by
        have expand : Real.exp (P.anchor - a) * (2 + x * s) = 2 * Real.exp (P.anchor - a) + x * (Real.exp (P.anchor - a) * s) := by ring
        rw [expand, inverse]
        linarith
      have logs := Real.log_le_log (by positivity) bound
      rw [Real.log_mul (Real.exp_pos _).ne' newPositive.ne', Real.log_exp] at logs
      have extra : D ≤ 2 * D * Real.log (2 + x * s) := by nlinarith
      linarith
    · rw [Real.exp_log newPositive, Real.exp_log (by positivity), shift]
      have product : (2 + x * s) * Real.exp (P.anchor - a) ≤ Real.exp D * (2 + x) := by
        have expand : (2 + x * s) * Real.exp (P.anchor - a) = 2 * Real.exp (P.anchor - a) + x * (Real.exp (P.anchor - a) * s) := by ring
        rw [expand, inverse]
        have dOne : 1 ≤ Real.exp D := eOne.trans grow
        nlinarith
      calc (2 + x * s) * (Real.exp (P.anchor - a) * Real.exp (u - P.anchor))
          = ((2 + x * s) * Real.exp (P.anchor - a)) * Real.exp (u - P.anchor) := by ring
        _ ≤ (Real.exp D * (2 + x)) * Real.exp (u - P.anchor) :=
            mul_le_mul_of_nonneg_right product (Real.exp_pos _).le
        _ = _ := by ring

/-- A determination does not read the anchor. -/
def earlierDetermination {P : FreePath F} {a : ℝ} (late : P.start < a) (D : BandDetermination P) :
    BandDetermination (earlierPath P late) where
  domain := D.domain
  domain_open := D.domain_open
  background := D.background
  background_smooth := D.background_smooth
  logarithm := D.logarithm
  logarithm_smooth := D.logarithm_smooth
  free_identity := D.free_identity
  dependency_identity := D.dependency_identity

/-- The factor of the geometric constant at an earlier anchor. -/
def earlierFactor (D : ℝ) : ℝ := Real.exp D * (1 + 2 * D)

private theorem scaled_upper {a c κ x y : ℝ} (ha : 0 ≤ a) (hκ : 1 ≤ κ) (h : a ≤ c * x * y) :
    a ≤ (c * κ) * x * y := by
  calc a ≤ c * x * y := h
    _ ≤ κ * (c * x * y) := le_mul_of_one_le_left (ha.trans h) hκ
    _ = _ := by ring

private theorem scaled_denominator {a c c' x : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hx : 0 < x) (h : c ≤ c') :
    a / (c' * x) ≤ a / (c * x) :=
  div_le_div_of_nonneg_left ha (mul_pos hc hx) (mul_le_mul_of_nonneg_right h hx.le)

/-- The angular rooms of a path about an earlier anchor. Only the marks change, and the constant pays for
them. Source: `02-flags.tex:288–336,581–774,793–805`. -/
def earlierGeometry {P : FreePath F} (G : AngularGeometry P) {a D : ℝ} (late : P.start < a) (earlier : a ≤ P.anchor)
    (close : P.anchor - a ≤ D) : AngularGeometry (earlierPath P late) := by
  have D0 : 0 ≤ D := by linarith
  let κ := earlierFactor D
  have expOne : 1 ≤ Real.exp D := Real.one_le_exp D0
  have expκ : Real.exp D ≤ κ := le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)
  have linearκ : 1 + 2 * D ≤ κ := le_mul_of_one_le_left (by linarith) expOne
  have κOne : 1 ≤ κ := expOne.trans expκ
  have positive := G.constant_positive
  have larger : G.constant ≤ G.constant * κ := le_mul_of_one_le_right positive.le κOne
  have rate (sign : Bool) (j i : Fin m) {u : ℝ} (h : (G.room sign j).start < u) : 0 < P.rate i u :=
    G.rates_positive sign i u (by rw [G.common_start] at h ⊢; exact h)
  have refLog (sign : Bool) (j i : Fin m) {u : ℝ} (h : (G.room sign j).start < u) : 0 < P.referenceLog i u :=
    zero_lt_one.trans (G.reference_positive sign j i u h)
  exact {
    room := G.room
    commonStart := G.commonStart
    common_start := G.common_start
    path_start := G.path_start
    determination := fun s j => earlierDetermination late (G.determination s j)
    domain_inside := G.domain_inside
    path_domain := G.path_domain
    sideWeight := G.sideWeight
    sideWeight_positive := G.sideWeight_positive
    sideWeight_large := G.sideWeight_large
    dependency_dominance := G.dependency_dominance
    sidePower := G.sidePower
    sidePower_lower := G.sidePower_lower
    sidePower_upper := G.sidePower_upper
    epsilon := G.epsilon
    epsilon_positive := G.epsilon_positive
    constant := G.constant * κ
    constant_positive := by positivity
    bufferPower := G.bufferPower
    error := G.error
    jetOrder := G.jetOrder
    polylogPower := G.polylogPower
    reference_diverges := G.reference_diverges
    rate_diverges := G.rate_diverges
    gap_diverges := G.gap_diverges
    reference_positive := G.reference_positive
    real_rate_bounds := fun s j i u h => by
      obtain ⟨low, high⟩ := G.real_rate_bounds s j i u h
      exact ⟨(div_le_div_of_nonneg_left (refLog s j i h).le positive larger).trans low,
        scaled_upper (rate s j i h).le κOne high⟩
    real_rate_order := G.real_rate_order
    real_gap_bounds := fun s j i l u h il => by
      obtain ⟨low, high⟩ := G.real_gap_bounds s j i l u h il
      have speed : 0 < P.rate i u - P.rate l u := sub_pos.mpr (G.real_rate_order s j i l u h il)
      refine ⟨?_, scaled_upper speed.le κOne high⟩
      by_cases gap : 0 ≤ P.referenceLog i u - P.referenceLog l u
      · exact (div_le_div_of_nonneg_left gap positive larger).trans low
      · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge gap) (by positivity)).trans speed.le
    relative_gap_speed := fun s j i hi u h =>
      (G.relative_gap_speed s j i hi u h).trans (mul_le_mul_of_nonneg_right larger (rate s j _ h).le)
    reference_jet_bounds := fun s j i r u hr hjet h =>
      scaled_upper (norm_nonneg _) κOne (G.reference_jet_bounds s j i r u hr hjet h)
    gap_jet_bounds := fun s j i l r u il hr hjet h =>
      scaled_upper (norm_nonneg _) κOne (G.gap_jet_bounds s j i l r u il hr hjet h)
    second_rate_small := G.second_rate_small
    angular_width := fun s j z hz => (G.angular_width s j z hz).trans
      (div_le_div_of_nonneg_right larger (rate s j j hz.1).le)
    angular_real := G.angular_real
    angular_imaginary := G.angular_imaginary
    angular_gap := G.angular_gap
    angular_speed := G.angular_speed
    vertical_real_speed := G.vertical_real_speed
    horizontal_phase := G.horizontal_phase
    free_path_jets := fun s j l r z jl hr hz => (G.free_path_jets s j l r z jl hr hz).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right larger (refLog s j _ hz.1).le))
    collar_width_lower := fun s j u h => (scaled_denominator (G.epsilon_positive j).le positive
      (pow_pos (rate s j j h) 2) larger).trans (G.collar_width_lower s j u h)
    collar_width_upper := fun s j u h => (G.collar_width_upper s j u h).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right larger (G.epsilon_positive j).le) (sq_nonneg _))
    collar_width_quarter := G.collar_width_quarter
    side_width_lower := fun s j u h => by
      have hp : 0 < P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower :=
        mul_pos (rate s j j h) (pow_pos (by linarith [refLog s j j h]) _)
      have step := scaled_denominator zero_le_one positive hp larger
      simp only [← mul_assoc] at step
      exact step.trans (G.side_width_lower s j u h)
    rates_positive := G.rates_positive
    good_equation := G.good_equation
    good_phase := G.good_phase
    sideDefining := G.sideDefining
    side_equation := G.side_equation
    side_approximation := G.side_approximation
    good_cost := fun s j z hz => (G.good_cost s j z hz).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right larger (G.epsilon_positive j).le)
        (div_nonneg (Real.exp_pos _).le (rate s j j hz.1.1).le))
    retained_buffer := G.retained_buffer
    side_buffer := fun s j z hz => by
      have hpow : 0 < Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
        Real.rpow_pos_of_pos (refLog s j j hz.1.1) _
      have step := scaled_denominator (Real.exp_pos (P.referenceLog j z.re)).le positive hpow larger
      have old := G.side_buffer s j z hz
      change _ + Real.exp (P.referenceLog j z.re) / _ ≤ _
      change _ + Real.exp (P.referenceLog j z.re) / _ ≤ _ at old
      exact (add_le_add le_rfl step).trans old
    later_ratio := G.later_ratio
    later_join_cost := G.later_join_cost
    exceptional_speed_bound := fun s j h z hz => by
      obtain ⟨_, lower, nonneg, _⟩ := earlierPath_exceptional P late earlier close j h
      refine (G.exceptional_speed_bound s j h z hz).trans (add_le_add ?_ le_rfl)
      calc G.constant * P.enteringExceptional j
          ≤ G.constant * ((1 + 2 * D) * (earlierPath P late).enteringExceptional j) :=
            mul_le_mul_of_nonneg_left lower positive.le
        _ ≤ G.constant * (κ * (earlierPath P late).enteringExceptional j) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right linearκ nonneg) positive.le
        _ = _ := by ring
    exceptional_large_speed := fun s j h u start cap => by
      obtain ⟨upper, _, _, growth⟩ := earlierPath_exceptional P late earlier close j h
      have old := G.exceptional_large_speed s j h u start (larger.trans_lt (cap.trans_le upper))
      refine le_trans ?_ old
      change Real.exp ((earlierPath P late).enteringExceptional j) * Real.exp (u - a) / (G.constant * κ) ≤ _
      rw [div_le_div_iff₀ (by positivity) positive]
      have factor : 0 ≤ Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) := by positivity
      calc Real.exp ((earlierPath P late).enteringExceptional j) * Real.exp (u - a) * G.constant
          ≤ (Real.exp D * (Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor))) * G.constant :=
            mul_le_mul_of_nonneg_right (growth u) positive.le
        _ ≤ (κ * (Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor))) * G.constant :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right expκ factor) positive.le
        _ = _ := by ring
    entering_boundary := G.entering_boundary
    contours_nested := G.contours_nested
    inward_positive := G.inward_positive
    inward_buffer := fun s j z hz below => by
      have hpow : 0 < Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
        Real.rpow_pos_of_pos (refLog s j j hz.1) _
      have step := scaled_denominator (Real.exp_pos (P.referenceLog j z.re)).le positive hpow larger
      have old := G.inward_buffer s j z hz below
      change _ + Real.exp (P.referenceLog j z.re) / _ ≤ _
      change _ + Real.exp (P.referenceLog j z.re) / _ ≤ _ at old
      exact (add_le_add le_rfl step).trans old
    entering_overlap := G.entering_overlap
    fringe_overlap := G.fringe_overlap
    root_ray := G.root_ray
    first_lower := G.first_lower }

end Paths

section Families

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- Constant strip tests at the ordinary point. -/
def constantStrips (b : Space n) {w : ℝ} (positive : 0 < w) (start : ι → ℝ) : StripTests n b ι where
  width := w
  width_positive := positive
  value _ _ := Blueprint.complexify b
  reference _ _ := b
  start := start
  test N i := {
    domain := interpolationStrip w
    domain_open := isOpen_lt (Complex.continuous_im.abs) continuous_const
    value := fun _ => Blueprint.complexify b
    holomorphic := analyticOnNhd_const
    real_symmetric := fun _ _ _ => by funext j; simp [Blueprint.complexify]
    start := start i
    halfWidth := w
    halfWidth_positive := positive
    forward_domain := fun _ _ h => h
    real_reference := fun _ => b
    real_agreement := fun _ _ => rfl
    return_to_germ := tendsto_const_nhds
    slow_jets := fun j a low _ => by
      have zero : realJet a (fun _ : ℝ => (b j : ℂ)) = fun _ => 0 := by
        funext u
        simp only [realJet, ← iteratedDeriv_eq_iterate]
        rw [iteratedDeriv_const, if_neg low.ne']
      rw [zero]
      exact tendsto_const_nhds }
  test_value _ _ := rfl
  test_reference _ _ := rfl
  test_start _ _ := rfl
  test_domain _ _ := rfl
  test_width _ _ := rfl
  bound := ‖Blueprint.complexify b‖ + 1
  bound_positive := by positivity
  value_bound _ _ _ := by linarith
  slope_bound _ z _ := by
    rw [deriv_const, norm_zero]
    positivity
  jetBound a := ‖Blueprint.complexify b‖
  jet_bound _ j a u := by
    simp only [realJet, ← iteratedDeriv_eq_iterate]
    rw [iteratedDeriv_const]
    split
    · exact norm_le_pi_norm (Blueprint.complexify b) j
    · rw [norm_zero]; exact norm_nonneg _

theorem constantStrips_slow (b : Space n) {w : ℝ} (positive : 0 < w) (start centre start' : ι → ℝ) :
    (constantStrips b positive start).SlowAbout centre start' := by
  intro L a low
  refine ⟨⟨fun _ => 0, fun _ => le_rfl, tendsto_const_nhds⟩, fun i j u _ _ => ?_⟩
  change ‖realJet a (fun _ : ℝ => (b j : ℂ)) u‖ ≤ 0
  simp only [realJet, ← iteratedDeriv_eq_iterate]
  rw [iteratedDeriv_const, if_neg low.ne', norm_zero]

/-- The request with another backstep. -/
def withBackstep (R : PacketRequest m n k b) {back : ℝ} (positive : 0 < back) : PacketRequest m n k b :=
  { R with backstep := back, backstep_positive := positive }

/-- The paths, the rooms and the first columns of a controlled family of tuned paths form a controlled
family with any given backstep, about anchors which are at most the old backstep earlier.
Source: `02-flags.tex:288–336,793–805`; `04-calculus.tex:36–57`. -/
theorem exists_earlierFamily (A : ControlledPacketTests F b R ι) (tuned : ∀ i, TunedFreeRules (A.test i).path)
    {back : ℝ} (positive : 0 < back) :
    ∃ B : ControlledPacketTests F b (withBackstep R positive) ι, ∀ i,
      (B.test i).path.freeLog = (A.test i).path.freeLog ∧ (B.test i).path.referenceLog = (A.test i).path.referenceLog ∧
      (B.test i).workingAnchor - back = (A.test i).workingAnchor - R.backstep ∧ TunedFreeRules (B.test i).path ∧
      (B.test i).path.anchor ≤ (A.test i).path.anchor ∧
      (A.test i).path.anchor - R.backstep ≤ (B.test i).path.anchor ∧
      (ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep) →
        ExplicitPath (B.test i).path ((B.test i).workingAnchor - back)) := by
  have backPositive := R.backstep_positive
  let cut (i : ι) := (A.test i).workingAnchor - R.backstep
  let anchor (i : ι) := min (A.test i).path.anchor (cut i + back)
  have late (i : ι) : (A.test i).path.start < anchor i :=
    lt_min (A.test i).path.anchor_after_start (by have := (A.test i).path_backstep; dsimp only [cut]; linarith)
  have earlier (i : ι) : anchor i ≤ (A.test i).path.anchor := min_le_left _ _
  have close (i : ι) : (A.test i).path.anchor - anchor i ≤ R.backstep := by
    have := (A.test i).working_anchor_after_tuning
    rcases min_choice (A.test i).path.anchor (cut i + back) with h | h <;> dsimp only [anchor] <;> rw [h]
    · linarith
    · dsimp only [cut]; linarith
  -- the constant ordinary tests are read on one strip around all rooms
  let w := 2 * (A.commonBound * A.commonBound) + 2
  have wPositive : 0 < w := by have := mul_self_nonneg A.commonBound; dsimp only [w]; linarith
  have thin (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
      |z.im| < w / 2 := by
    let G := (A.test i).geometry
    have constant := A.geometry_bound i
    have cPositive := G.constant_positive
    have low := (G.real_rate_bounds sign j j z.re hz.1).1
    have one := G.reference_positive sign j j z.re hz.1
    have ratePositive := G.rates_positive sign j z.re hz.1
    have floor : 1 / G.constant ≤ (A.test i).path.rate j z.re :=
      (div_le_div_of_nonneg_right one.le cPositive.le).trans low
    have height : G.constant / (A.test i).path.rate j z.re ≤ G.constant * G.constant := by
      rw [div_le_iff₀ ratePositive]
      rw [div_le_iff₀ cPositive] at floor
      nlinarith
    have square : G.constant * G.constant ≤ A.commonBound * A.commonBound :=
      mul_le_mul constant constant cPositive.le (cPositive.le.trans constant)
    have := (G.angular_width sign j z hz).trans (height.trans square)
    dsimp only [w]
    linarith
  let O : StripTests n b ι := constantStrips b wPositive cut
  let T (i : ι) : PacketTest F n b (withBackstep R positive) := {
    path := earlierPath (A.test i).path (late i)
    ordinary := O.test R.jetOrder i
    workingAnchor := cut i + back
    working_anchor_after_tuning := min_le_right _ _
    geometry := earlierGeometry (A.test i).geometry (late i) (earlier i) (close i)
    geometry_order := (A.test i).geometry_order
    side_weight_guard := (A.test i).side_weight_guard
    join_epsilon_guard := (A.test i).join_epsilon_guard
    full_ordinary_range := fun sign j z hz _ =>
      ⟨(thin i sign j z hz).trans (half_lt_self wPositive),
        R.ordinary.closure_inside (subset_closure R.ordinary.contains_germ)⟩
    backstep_room := by
      change cut i ≤ cut i + back - back
      linarith
    path_backstep := by
      change (A.test i).path.start ≤ cut i + back - back
      have := (A.test i).path_backstep
      dsimp only [cut]
      linarith
    geometry_backstep := by
      change (A.test i).geometry.commonStart = cut i + back - back
      rw [(A.test i).geometry_backstep]
      dsimp only [cut]
      ring }
  have cutT (i : ι) : (T i).workingAnchor - back = cut i := by
    change cut i + back - back = cut i
    ring
  have factor : 0 < earlierFactor R.backstep := mul_pos (Real.exp_pos _) (by linarith)
  obtain ⟨B, tests, _, _⟩ := exists_stripFamily (R := withBackstep R positive) O T (fun _ => rfl)
    (constantStrips_slow b wPositive cut _ _) (fun i sign j z hz => thin i sign j z hz) (rateGapThreshold A)
    (fun _ h => (rateGapThreshold_shape A h).1) (fun _ h => rateGapThreshold_complete A h)
    (anchorFloor := A.anchorFloor + R.backstep)
    (fun i => by
      change -(A.anchorFloor + R.backstep) ≤ anchor i
      have := A.anchor_floor i
      have := close i
      linarith)
    (fun i => ((tuned i).earlier (late i)).follows)
    (capControl_of_free A.cap_control T id (fun _ _ => rfl) fun i => (cutT i).ge)
    (constant := A.commonBound * earlierFactor R.backstep) A.commonBound_positive
    A.geometry_error
    (fun i => ⟨mul_le_mul_of_nonneg_right (A.geometry_bound i) factor.le, A.polylog_bound i, A.buffer_bound i,
      fun u past => A.geometry_error_bound i u ((cutT i).symm.le.trans past)⟩)
    A.backgroundControl (fun i sign j l => ⟨A.background_bound i sign j l, A.background_reference i sign j l,
      fun z hz => ⟨A.background_domain i sign j l ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩,
        A.background_value i sign j l hz⟩⟩)
  refine ⟨B, fun i => ?_⟩
  rw [congrFun tests i]
  refine ⟨rfl, rfl, cutT i, (tuned i).earlier (late i), earlier i, ?_, fun explicit => ?_⟩
  · have := close i
    change (A.test i).path.anchor - R.backstep ≤ anchor i
    linarith
  · change ExplicitPath (earlierPath (A.test i).path (late i)) (cut i + back - back)
    rw [show cut i + back - back = cut i by ring]
    exact explicit.earlier (late i)

end Families

#print axioms globalFreeNodeRule_earlier
#print axioms TunedFreeRules.earlier
#print axioms ExplicitPath.earlier
#print axioms earlierGeometry
#print axioms exists_earlierFamily

end Hilbert16.CleanRoom
