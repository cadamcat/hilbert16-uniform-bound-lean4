import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# The largest anchor-clock value of a threshold

A threshold's comparisons of the anchor clock `sinceAnchor` ask for positions a fixed distance after the path's
anchor. Their largest value, `clockValue`, is one such distance: past the working anchor by this distance every
clock comparison of the threshold is met. Forward readiness of a coupled family therefore holds past the member's
own start, past one far position, and past this fixed distance after the working anchor.
Source: `04-calculus.tex:40–43,59–68`; `03-separation.tex:91–112,1380–1392`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

/-- Whether an expression is the anchor clock itself. -/
def isClock {m : ℕ} : RateExpression m → Bool
  | .sinceAnchor => true
  | _ => false

theorem isClock_of_eq {m : ℕ} {e : RateExpression m} (h : e = .sinceAnchor) : isClock e = true := by
  subst h
  rfl

/-- The largest value of the anchor-clock comparisons of a threshold, or zero. -/
def clockValue {m : ℕ} (H : RateThreshold m) : ℝ :=
  ((H.comparisons.filter fun e => isClock e.1).map Prod.snd).foldr max 0

private theorem le_foldr_max_zero {l : List ℝ} {x : ℝ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih hx) (le_max_right _ _)

private theorem foldr_max_zero_nonneg (l : List ℝ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact le_trans ih (le_max_right _ _)

theorem clockValue_nonneg {m : ℕ} (H : RateThreshold m) : 0 ≤ clockValue H :=
  foldr_max_zero_nonneg _

theorem le_clockValue {m : ℕ} {H : RateThreshold m} {e : RateExpression m × ℝ}
    (he : e ∈ H.comparisons) (hclock : e.1 = .sinceAnchor) : e.2 ≤ clockValue H := by
  apply le_foldr_max_zero
  exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, isClock_of_eq hclock⟩, rfl⟩

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- Past the working anchor by the clock value, every clock comparison of the threshold is met. -/
theorem clock_positions_of_working {T : PacketTest F n b R} {H : RateThreshold m} {u : ℝ}
    (hu : T.workingAnchor + clockValue H ≤ u) :
    ∀ e ∈ H.comparisons, e.1 = .sinceAnchor → T.path.anchor + e.2 ≤ u := by
  intro e he hclock
  have h₁ := le_clockValue he hclock
  have h₂ := T.working_anchor_after_tuning
  linarith

/-- The clock value of a clock-free threshold is zero. -/
theorem clockValue_of_clockFree {m : ℕ} {H : RateThreshold m} (hH : H.ClockFree) : clockValue H = 0 := by
  unfold clockValue
  have hnil : (H.comparisons.filter fun e => isClock e.1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    have hfree := hH e he
    cases h : e.1 with
    | sinceAnchor => rw [h] at hfree; exact absurd hfree id
    | _ => simp [isClock]
  rw [hnil]
  rfl

/-! ## One far position as a clock-free comparison

On every free path the logarithm of the smallest band is `e^u` after the path's start, so the comparison
`(logarithm (m - 1), e^T)` is met exactly at the positions `T ≤ u` there. A far threshold of a coupled family
keeps its readiness when this comparison is added. -/

section FarPosition

variable {Tag : Type} {C : PacketCore Tag F n b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The smallest band, as an index. -/
def smallestBand (p : Fin m) : Fin m := ⟨m - 1, by have := p.pos; omega⟩

theorem smallestNode_eq_smallestBand (p : Fin m) (P : FreePath F) : P.smallestNode = smallestBand p := by
  apply Fin.ext
  show P.smallestNode.val = m - 1
  have h := P.smallest_last
  omega

/-- A far threshold together with one far position. -/
def withFarPosition (far : CoupledFarThreshold G) (T : ℝ) : CoupledFarThreshold G where
  threshold := ⟨far.threshold.comparisons ++ [(.logarithm (smallestBand p), Real.exp T)]⟩
  expressions := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact far.expressions e he
    · rw [List.mem_singleton] at he
      subst he
      obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons (smallestBand p)
      exact ⟨t, ht, hte.symm⟩
  packet_ready := fun i u h => far.packet_ready i u (fun e he => h e (List.mem_append_left _ he))

theorem withFarPosition_ready {far : CoupledFarThreshold G} {T : ℝ} {i : ι} {u : ℝ}
    (h : (withFarPosition far T).threshold.Ready (A.test i).path u) :
    far.threshold.Ready (A.test i).path u ∧ ((A.test i).path.start < u → T ≤ u) := by
  refine ⟨fun e he => h e (List.mem_append_left _ he), fun hstart => ?_⟩
  have hc := h (.logarithm (smallestBand p), Real.exp T) (List.mem_append_right _ (List.mem_singleton_self _))
  change Real.exp T ≤ (A.test i).path.referenceLog (smallestBand p) u at hc
  rw [← smallestNode_eq_smallestBand p (A.test i).path, (A.test i).path.smallest_log u hstart] at hc
  exact Real.exp_le_exp.mp hc

theorem withFarPosition_ready_of {far : CoupledFarThreshold G} {T : ℝ} {i : ι} {u : ℝ}
    (hfar : far.threshold.Ready (A.test i).path u) (hstart : (A.test i).path.start < u) (hT : T ≤ u) :
    (withFarPosition far T).threshold.Ready (A.test i).path u := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hfar e he
  · rw [List.mem_singleton] at he
    subst he
    change Real.exp T ≤ (A.test i).path.referenceLog (smallestBand p) u
    rw [← smallestNode_eq_smallestBand p (A.test i).path, (A.test i).path.smallest_log u hstart]
    exact Real.exp_le_exp.mpr hT

end FarPosition

/-! ## Readiness on a ray from one point

`farAt p H T w` asks, at a point `u`, for the far position `T` and for every clock position of `H`, each `w`
before `u`. Where it holds, forward readiness of `H` (one far position `T`, the member's start and the clock
positions) gives `H` on the whole ray from `u - w` within the member's domain. -/

section FarAt

/-- The clock comparisons of a threshold with their values raised by `w`. -/
def clockShift {m : ℕ} (H : RateThreshold m) (w : ℝ) : List (RateExpression m × ℝ) :=
  (H.comparisons.filter fun e => isClock e.1).map fun e => (e.1, e.2 + w)

/-- One far position and the clock positions of `H`, each `w` before the point where it is read. -/
def farAt (p : Fin m) (H : RateThreshold m) (T w : ℝ) : RateThreshold m :=
  ⟨clockShift H w ++ [(.logarithm (smallestBand p), Real.exp (T + w))]⟩

theorem isClock_eq {m : ℕ} {e : RateExpression m} (h : isClock e = true) : e = .sinceAnchor := by
  cases e <;> simp_all [isClock]

theorem farAt_gate {ι : Type} {A : ControlledPacketTests F b R ι} (p : Fin m) {H : RateThreshold m}
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) (T w : ℝ) :
    ∀ e ∈ (farAt p H T w).comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact hH e₀ (List.mem_filter.mp he₀).1
  · rw [List.mem_singleton] at he
    subst he
    obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons (smallestBand p)
    exact ⟨t, ht, hte.symm⟩

theorem farAt_ready {p : Fin m} {H : RateThreshold m} {T w u : ℝ} {P : FreePath F}
    (h : (farAt p H T w).Ready P u) (hstart : P.start < u) :
    T + w ≤ u ∧ ∀ e ∈ H.comparisons, e.1 = .sinceAnchor → P.anchor + e.2 + w ≤ u := by
  refine ⟨?_, fun e he hclock => ?_⟩
  · have hc := h (.logarithm (smallestBand p), Real.exp (T + w))
      (List.mem_append_right _ (List.mem_singleton_self _))
    change Real.exp (T + w) ≤ P.referenceLog (smallestBand p) u at hc
    rw [← smallestNode_eq_smallestBand p P, P.smallest_log u hstart] at hc
    exact Real.exp_le_exp.mp hc
  · have hmem : (e.1, e.2 + w) ∈ (farAt p H T w).comparisons :=
      List.mem_append_left _ (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, isClock_of_eq hclock⟩, rfl⟩)
    have hc := h _ hmem
    rw [hclock] at hc
    change e.2 + w ≤ u - P.anchor at hc
    linarith

theorem farAt_ready_of {p : Fin m} {H : RateThreshold m} {T w u : ℝ} {P : FreePath F}
    (hstart : P.start < u) (hT : T + w ≤ u)
    (hclock : ∀ e ∈ H.comparisons, e.1 = .sinceAnchor → P.anchor + e.2 + w ≤ u) :
    (farAt p H T w).Ready P u := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    obtain ⟨he₀H, hisc⟩ := List.mem_filter.mp he₀
    have hc := isClock_eq hisc
    have hpos := hclock e₀ he₀H hc
    show e₀.2 + w ≤ e₀.1.eval P u
    rw [hc]
    change e₀.2 + w ≤ u - P.anchor
    linarith
  · rw [List.mem_singleton] at he
    subst he
    change Real.exp (T + w) ≤ P.referenceLog (smallestBand p) u
    rw [← smallestNode_eq_smallestBand p P, P.smallest_log u hstart]
    exact Real.exp_le_exp.mpr hT

/-- Forward readiness from one point: where `farAt p H T w` holds at `u`, `H` holds on the ray from `u - w`
inside the member's domain. -/
theorem ready_of_farAt {ι : Type} {A : ControlledPacketTests F b R ι} {p : Fin m} {H : RateThreshold m}
    {T : ℝ} (hT : ∀ i v, (A.test i).geometry.commonStart ≤ v → T ≤ v →
      (∀ e ∈ H.comparisons, e.1 = .sinceAnchor → (A.test i).path.anchor + e.2 ≤ v) →
      H.Ready (A.test i).path v)
    {i : ι} {w u : ℝ} (h : (farAt p H T w).Ready (A.test i).path u) (hstart : (A.test i).path.start < u) :
    ∀ v, u - w ≤ v → (A.test i).geometry.commonStart ≤ v → H.Ready (A.test i).path v := by
  obtain ⟨hTu, hclock⟩ := farAt_ready h hstart
  intro v hv hcv
  exact hT i v hcv (by linarith) (fun e he hc => by linarith [hclock e he hc])

/-- Readiness of two thresholds together. -/
theorem ready_append {H₁ H₂ : RateThreshold m} {P : FreePath F} {u : ℝ} :
    (⟨H₁.comparisons ++ H₂.comparisons⟩ : RateThreshold m).Ready P u ↔ H₁.Ready P u ∧ H₂.Ready P u := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨h₁, h₂⟩ e he
    rcases List.mem_append.mp he with he | he
    · exact h₁ e he
    · exact h₂ e he

/-- Readiness passes to a threshold whose comparisons are among those of a ready one. -/
theorem ready_of_subset {H₁ H₂ : RateThreshold m} {P : FreePath F} {u : ℝ}
    (hsub : ∀ e ∈ H₁.comparisons, e ∈ H₂.comparisons) (h : H₂.Ready P u) : H₁.Ready P u :=
  fun e he => h e (hsub e he)

/-- Readiness of two gated thresholds together is gated. -/
theorem gate_append {ι : Type} {A : ControlledPacketTests F b R ι} {H₁ H₂ : RateThreshold m}
    (h₁ : ∀ e ∈ H₁.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (h₂ : ∀ e ∈ H₂.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    ∀ e ∈ (⟨H₁.comparisons ++ H₂.comparisons⟩ : RateThreshold m).comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h₁ e he
  · exact h₂ e he

end FarAt

/-! ## The latest clock position of a threshold

`clockReach P H base` is the latest of `base` and the positions `anchor + value` of the clock comparisons of `H`
on the path `P`. Past it every clock comparison of `H` is met; it lies below every point that is past `base`
and strictly past each of those positions. -/

section ClockReach

/-- The latest of `base` and the clock positions of `H` on `P`. -/
def clockReach (P : FreePath F) (H : RateThreshold m) (base : ℝ) : ℝ :=
  ((H.comparisons.filter fun e => isClock e.1).map fun e => P.anchor + e.2).foldr max base

private theorem le_foldr_max_base {l : List ℝ} {x base : ℝ} (hx : x ∈ l) : x ≤ l.foldr max base := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih hx) (le_max_right _ _)

private theorem base_le_foldr_max (l : List ℝ) (base : ℝ) : base ≤ l.foldr max base := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact le_trans ih (le_max_right _ _)

private theorem foldr_max_lt {l : List ℝ} {base u : ℝ} (hb : base < u) (hl : ∀ x ∈ l, x < u) :
    l.foldr max base < u := by
  induction l with
  | nil => exact hb
  | cons a l ih =>
      exact max_lt (hl a List.mem_cons_self) (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem base_le_clockReach (P : FreePath F) (H : RateThreshold m) (base : ℝ) : base ≤ clockReach P H base :=
  base_le_foldr_max _ _

theorem clock_le_clockReach {P : FreePath F} {H : RateThreshold m} (base : ℝ) {e : RateExpression m × ℝ}
    (he : e ∈ H.comparisons) (hc : e.1 = .sinceAnchor) : P.anchor + e.2 ≤ clockReach P H base :=
  le_foldr_max_base (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, isClock_of_eq hc⟩, rfl⟩)

theorem clockReach_lt {P : FreePath F} {H : RateThreshold m} {base u : ℝ} (hb : base < u)
    (hclock : ∀ e ∈ H.comparisons, e.1 = .sinceAnchor → P.anchor + e.2 < u) : clockReach P H base < u := by
  apply foldr_max_lt hb
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  obtain ⟨heH, hisc⟩ := List.mem_filter.mp he
  exact hclock e heH (isClock_eq hisc)

/-- Strictly inside the ray read by `farAt` at `u`: the far position and every clock position lie before. -/
theorem farAt_lt {p : Fin m} {H : RateThreshold m} {T w u v : ℝ} {P : FreePath F}
    (h : (farAt p H T w).Ready P u) (hstart : P.start < u) (hv : u - w < v) :
    T < v ∧ ∀ e ∈ H.comparisons, e.1 = .sinceAnchor → P.anchor + e.2 < v := by
  obtain ⟨hT, hclock⟩ := farAt_ready h hstart
  exact ⟨by linarith, fun e he hc => by linarith [hclock e he hc]⟩

/-- Past the latest of `max a T` and the clock positions exactly when past each of them. -/
theorem clockReach_lt_iff {P : FreePath F} {H : RateThreshold m} {a T u : ℝ} :
    clockReach P H (max a T) < u ↔
      a < u ∧ T < u ∧ ∀ e ∈ H.comparisons, e.1 = .sinceAnchor → P.anchor + e.2 < u := by
  constructor
  · intro h
    have hb := base_le_clockReach P H (max a T)
    exact ⟨lt_of_le_of_lt ((le_max_left _ _).trans hb) h, lt_of_le_of_lt ((le_max_right _ _).trans hb) h,
      fun e he hc => lt_of_le_of_lt (clock_le_clockReach _ he hc) h⟩
  · rintro ⟨ha, hT, hc⟩
    exact clockReach_lt (max_lt ha hT) hc

/-- The cut of the inner proxies' domains is open: it is a half-plane past the clock reach. -/
theorem isOpen_proxyCut (P : FreePath F) (H : RateThreshold m) (a T : ℝ) :
    IsOpen {z : ℂ | a < z.re ∧ T < z.re ∧
      ∀ e ∈ H.comparisons, e.1 = RateExpression.sinceAnchor → P.anchor + e.2 < z.re} := by
  have hset : {z : ℂ | a < z.re ∧ T < z.re ∧
      ∀ e ∈ H.comparisons, e.1 = RateExpression.sinceAnchor → P.anchor + e.2 < z.re} =
      {z : ℂ | clockReach P H (max a T) < z.re} := by
    ext z
    exact clockReach_lt_iff.symm
  rw [hset]
  exact isOpen_lt continuous_const Complex.continuous_re

end ClockReach

section RayThreshold

variable {Tag : Type} {C : PacketCore Tag F n b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- At positive depth every threshold over the family's expressions is ready, inside each member's domain, on
the ray from a fixed width `w` before any point where one other threshold over the family's expressions is
ready: the far position of the forward readiness and the clock positions, each `w` before the point. -/
theorem exists_ray_threshold (Q : CoupledQuantitativeControl G) (hp : 0 < p.val)
    (H : RateThreshold m) (hH : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) (w : ℝ) :
    ∃ H' : RateThreshold m, (∀ e ∈ H'.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i u, H'.Ready (A.test i).path u → (A.test i).path.start < u →
        ∀ v, u - w ≤ v → (A.test i).geometry.commonStart ≤ v → H.Ready (A.test i).path v := by
  obtain ⟨T, hT⟩ := Q.forward_ready hp H hH
  exact ⟨farAt p H T w, farAt_gate p hH T w, fun i u hu hstart => ready_of_farAt hT hu hstart⟩

end RayThreshold

end Hilbert16.Separation
