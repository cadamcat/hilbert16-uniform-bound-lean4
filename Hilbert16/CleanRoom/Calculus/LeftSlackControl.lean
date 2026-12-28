import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Quantities read a fixed step before a column

A quantity of the free paths of a controlled family is read a fixed step `c` before the columns past the working
anchors when, for every level, one common far threshold which is ready at a column makes the quantity reach the level
`c` before it. Sums of such quantities are read so, and so is every quantity above one of them. The last node is the
clock, read with the factor `e^{-c}`. Past the common starts the speeds lie above a fixed part of the logarithms and the
speed gaps above a fixed part of the gaps, with the common constant of the family. So when every consecutive gap of the
logarithms is read a step before, every logarithm, speed, gap and speed gap is, and every common far threshold is ready
`c` before every column past the working anchors where one more common far threshold is ready.
Source: `02-flags.tex:305–336,389–404`; `04-calculus.tex:34–77,223–241,663–713`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LeftSlack

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The margin of a step `c` below the backstep: half the room the step leaves before the backstep, at most one. -/
def margin (R : PacketRequest m n k b) (c : ℝ) : ℝ := min ((R.backstep - max c 0) / 2) 1

/-- A column of a member lies a step `c` and the margin past its common start, its cut. Every column past the working
anchor does (`past_of_anchor`), and so does every column more than the step and one past the cut (`past_of_cut`). -/
def Past (A : ControlledPacketTests F b R ι) (c : ℝ) (i : ι) (u : ℝ) : Prop :=
  (A.test i).geometry.commonStart + max c 0 + margin R c < u

/-- A quantity of the free paths of a family is read `c` before the columns a step and the margin past the cuts.
Source: `04-calculus.tex:34–77,223–241`. -/
def LeftControlled (A : ControlledPacketTests F b R ι) (c : ℝ) (f : FreePath F → ℝ → ℝ) : Prop :=
  ∀ L : ℝ, ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
    ∀ i u, Past A c i u → H.Ready (A.test i).path u → L ≤ f (A.test i).path (u - c)

variable {A : ControlledPacketTests F b R ι} {c : ℝ}

theorem margin_pos (short : c < R.backstep) : 0 < margin R c := by
  have below : max c 0 < R.backstep := max_lt short R.backstep_positive
  exact lt_min (by linarith) one_pos

theorem margin_le_one : margin R c ≤ 1 := min_le_right _ _

/-- A column past the cut by a step and the margin lies the step past the cut. -/
theorem Past.sub (short : c < R.backstep) {i : ι} {u : ℝ} (h : Past A c i u) :
    (A.test i).geometry.commonStart < u - c := by
  have := margin_pos (R := R) short
  have := le_max_left c 0
  unfold Past at h
  linarith

/-- A column past the cut by a step and the margin lies past the cut. -/
theorem Past.start (short : c < R.backstep) {i : ι} {u : ℝ} (h : Past A c i u) :
    (A.test i).geometry.commonStart < u := by
  have := margin_pos (R := R) short
  have := le_max_right c 0
  unfold Past at h
  linarith

/-- A column past the cut by a step and the margin lies the step and the margin past the cut. -/
theorem Past.margin_sub {i : ι} {u : ℝ} (h : Past A c i u) :
    (A.test i).geometry.commonStart < u - c - margin R c := by
  have := le_max_left c 0
  unfold Past at h
  linarith

/-- Every column past the working anchor lies a step shorter than the backstep and the margin past the cut. -/
theorem past_of_anchor (A : ControlledPacketTests F b R ι) (short : c < R.backstep) {i : ι} {u : ℝ}
    (late : (A.test i).workingAnchor ≤ u) : Past A c i u := by
  have below : max c 0 < R.backstep := max_lt short R.backstep_positive
  have half : margin R c ≤ (R.backstep - max c 0) / 2 := min_le_left _ _
  unfold Past
  rw [(A.test i).geometry_backstep]
  linarith

/-- Every column more than a step and one past the cut lies the step and the margin past it. -/
theorem past_of_cut {i : ι} {u : ℝ} (late : (A.test i).geometry.commonStart + max c 0 + 1 < u) : Past A c i u := by
  have := margin_le_one (R := R) (c := c)
  unfold Past
  linarith

theorem LeftControlled.add {f g : FreePath F → ℝ → ℝ} (hf : LeftControlled A c f) (hg : LeftControlled A c g) :
    LeftControlled A c fun P v => f P v + g P v := by
  intro L
  obtain ⟨H₁, c₁, r₁⟩ := hf (L / 2)
  obtain ⟨H₂, c₂, r₂⟩ := hg (L / 2)
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, fun e he => ?_, fun i u late ready => ?_⟩
  · rcases List.mem_append.mp he with h | h
    · exact c₁ e h
    · exact c₂ e h
  · have a := r₁ i u late fun e he => ready e (List.mem_append_left _ he)
    have b := r₂ i u late fun e he => ready e (List.mem_append_right _ he)
    linarith

theorem LeftControlled.mono {f g : FreePath F → ℝ → ℝ} (hg : LeftControlled A c g)
    (le : ∀ i u, Past A c i u → g (A.test i).path (u - c) ≤ f (A.test i).path (u - c)) :
    LeftControlled A c f := fun L => by
  obtain ⟨H, common, ready⟩ := hg L
  exact ⟨H, common, fun i u late h => (ready i u late h).trans (le i u late)⟩

theorem LeftControlled.congr {f g : FreePath F → ℝ → ℝ} (hg : LeftControlled A c g)
    (same : ∀ i u, Past A c i u → g (A.test i).path (u - c) = f (A.test i).path (u - c)) :
    LeftControlled A c f :=
  hg.mono fun i u late => (same i u late).le

/-- Past a column of a member, a step shorter than the backstep stays past the common start. -/
theorem commonStart_lt_sub (A : ControlledPacketTests F b R ι) (short : c < R.backstep) {i : ι} {u : ℝ}
    (late : (A.test i).workingAnchor ≤ u) : (A.test i).geometry.commonStart < u - c := by
  rw [(A.test i).geometry_backstep]
  linarith

/-- The last node is the clock, read a step before with the factor `e^{-c}`. -/
theorem clock_controlled (short : c < R.backstep) (last : Fin m) (isLast : last.val + 1 = m) :
    LeftControlled A c fun P v => P.referenceLog last v := by
  intro L
  refine ⟨⟨[(.logarithm last, |L| * Real.exp c)]⟩, ?_, fun i u late ready => ?_⟩
  · intro e he
    rw [List.mem_singleton] at he
    subst he
    exact Or.inl ⟨last, rfl⟩
  · have here := ready _ (List.mem_singleton_self _)
    change |L| * Real.exp c ≤ (A.test i).path.referenceLog last u at here
    have node : (A.test i).path.smallestNode = last := Fin.ext (by have := (A.test i).path.smallest_last; omega)
    have started := late.sub short
    have pathStart := (A.test i).geometry.path_start
    have anchorLate := late.start short
    rw [← node, (A.test i).path.smallest_log u (by linarith)] at here
    show L ≤ (A.test i).path.referenceLog last (u - c)
    rw [← node, (A.test i).path.smallest_log (u - c) (by linarith), Real.exp_sub]
    rw [le_div_iff₀ (Real.exp_pos c)]
    exact (mul_le_mul_of_nonneg_right (le_abs_self L) (Real.exp_pos c).le).trans here


/-- The logarithm of a node. -/
def logOf (j : Fin m) : FreePath F → ℝ → ℝ := fun P v => P.referenceLog j v

/-- The gap of the logarithms of two nodes. -/
def gapOf (i j : Fin m) : FreePath F → ℝ → ℝ := fun P v => P.referenceLog i v - P.referenceLog j v

section Gaps

variable (short : c < R.backstep)
  (gaps : ∀ (t : Fin m) (h : t.val + 1 < m), LeftControlled A c (gapOf t ⟨t.val + 1, h⟩))
include short gaps

/-- With the consecutive gaps, every logarithm is read a step before: it is the clock plus the gaps after it. -/
theorem log_controlled (j : Fin m) : LeftControlled A c (logOf j) := by
  suffices ∀ d (j : Fin m), m - 1 - j.val = d → LeftControlled A c (logOf j) from this _ j rfl
  intro d
  induction d with
  | zero =>
    intro j hj
    exact clock_controlled short j (by omega)
  | succ d ih =>
    intro j hj
    have h : j.val + 1 < m := by omega
    exact ((gaps j h).add (ih ⟨j.val + 1, h⟩ (by simp only; omega))).congr fun i u _ => by
      simp only [gapOf, logOf]
      ring

/-- With the consecutive gaps, every gap is read a step before: it is the sum of the consecutive gaps between. -/
theorem gap_controlled (i j : Fin m) (lt : i < j) : LeftControlled A c (gapOf i j) := by
  suffices ∀ d (i j : Fin m), i < j → j.val - i.val - 1 = d → LeftControlled A c (gapOf i j) from this _ i j lt rfl
  intro d
  induction d with
  | zero =>
    intro i j lt hd
    have h : i.val + 1 < m := by have := j.isLt; omega
    have next : (⟨i.val + 1, h⟩ : Fin m) = j := Fin.ext (by simp only; have : i.val < j.val := lt; omega)
    exact next ▸ gaps i h
  | succ d ih =>
    intro i j lt hd
    have h : i.val + 1 < m := by have := j.isLt; omega
    have lt' : (⟨i.val + 1, h⟩ : Fin m) < j := by
      change i.val + 1 < j.val
      omega
    exact ((gaps i h).add (ih _ j lt' (by simp only; omega))).congr fun i u _ => by
      simp only [gapOf]
      ring

/-- Past the common starts a speed lies above a fixed part of its logarithm, so it is read a step before. -/
theorem speed_controlled (j : Fin m) : LeftControlled A c fun P v => P.rate j v := by
  intro L
  obtain ⟨H, common, ready⟩ := log_controlled short gaps j (|L| * A.commonBound)
  refine ⟨H, common, fun i u late h => ?_⟩
  have x := ready i u late h
  change |L| * A.commonBound ≤ (A.test i).path.referenceLog j (u - c) at x
  have started : ((A.test i).geometry.room true j).start < u - c := by
    rw [(A.test i).geometry.common_start]
    exact late.sub short
  have rate := ((A.test i).geometry.real_rate_bounds true j j (u - c) started).1
  have C := (A.test i).geometry.constant_positive
  have bound := A.geometry_bound i
  have scaled : |L| ≤ (A.test i).path.referenceLog j (u - c) / (A.test i).geometry.constant := by
    rw [le_div_iff₀ C]
    exact (mul_le_mul_of_nonneg_left bound (abs_nonneg L)).trans x
  exact (le_abs_self L).trans (scaled.trans rate)

/-- Past the common starts a speed gap lies above a fixed part of its gap, so it is read a step before. -/
theorem speedGap_controlled (i j : Fin m) (lt : i < j) : LeftControlled A c fun P v => P.rate i v - P.rate j v := by
  intro L
  obtain ⟨H, common, ready⟩ := gap_controlled short gaps i j lt (|L| * A.commonBound)
  refine ⟨H, common, fun a u late h => ?_⟩
  have x := ready a u late h
  change |L| * A.commonBound ≤ (A.test a).path.referenceLog i (u - c) - (A.test a).path.referenceLog j (u - c) at x
  have started : ((A.test a).geometry.room true i).start < u - c := by
    rw [(A.test a).geometry.common_start]
    exact late.sub short
  have rate := ((A.test a).geometry.real_gap_bounds true i i j (u - c) started lt).1
  have C := (A.test a).geometry.constant_positive
  have bound := A.geometry_bound a
  have scaled : |L| ≤ ((A.test a).path.referenceLog i (u - c) - (A.test a).path.referenceLog j (u - c)) /
      (A.test a).geometry.constant := by
    rw [le_div_iff₀ C]
    exact (mul_le_mul_of_nonneg_left bound (abs_nonneg L)).trans x
  exact (le_abs_self L).trans (scaled.trans rate)

/-- With the consecutive gaps, every rate or gap expression is read a step before. -/
theorem rateGap_controlled (e : RateExpression m) (h : RateGapExpression e) :
    LeftControlled A c fun P v => e.eval P v := by
  rcases h with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, lt, rfl⟩ | ⟨i, j, lt, rfl⟩
  · exact log_controlled short gaps j
  · exact speed_controlled short gaps j
  · exact (gap_controlled short gaps i j lt).congr fun _ _ _ => by
      simp only [gapOf, RateExpression.eval]
      ring
  · exact (speedGap_controlled short gaps i j lt).congr fun _ _ _ => by
      simp only [RateExpression.eval]
      ring

/-- With the consecutive gaps, every common far threshold is ready a step before the columns a step and the margin past
the cuts where one more common far threshold is ready. -/
theorem far_ready_before_cut (far : RateThreshold m) (common : CommonFar A far) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i u, Past A c i u → H.Ready (A.test i).path u → far.Ready (A.test i).path (u - c) := by
  classical
  have each (d : RateExpression m × ℝ) : ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
      (d ∈ far.comparisons → ∀ i u, Past A c i u → H.Ready (A.test i).path u →
        d.2 ≤ d.1.eval (A.test i).path (u - c)) := by
    by_cases hd : d ∈ far.comparisons
    · obtain ⟨H, names, ready⟩ := rateGap_controlled short gaps d.1 (common d hd) d.2
      exact ⟨H, names, fun _ => ready⟩
    · exact ⟨⟨[]⟩, fun e he => (List.not_mem_nil he).elim, fun h => (hd h).elim⟩
  choose H names ready using each
  refine ⟨⟨far.comparisons.flatMap fun d => (H d).comparisons⟩, fun e he => ?_, fun i u late h d hd => ?_⟩
  · obtain ⟨d, _, mem⟩ := List.mem_flatMap.mp he
    exact names d e mem
  · exact ready d hd i u late fun e he => h e (List.mem_flatMap.mpr ⟨d, hd, he⟩)

/-- With the consecutive gaps, every common far threshold is ready a step before the columns past the working anchors
where one more common far threshold is ready. -/
theorem far_ready_before (far : RateThreshold m) (common : CommonFar A far) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i u, (A.test i).workingAnchor ≤ u → H.Ready (A.test i).path u → far.Ready (A.test i).path (u - c) := by
  obtain ⟨H, commonH, ready⟩ := far_ready_before_cut short gaps far common
  exact ⟨H, commonH, fun i u late h => ready i u (past_of_anchor A short late) h⟩

end Gaps


section Tail

variable (short : c < R.backstep) (t₀ : ℕ)
  (gaps : ∀ (s : Fin m) (h : s.val + 1 < m), t₀ ≤ s.val → LeftControlled A c (gapOf s ⟨s.val + 1, h⟩))
include short gaps

/-- With the consecutive gaps from a node on, every logarithm from that node on is read a step before. -/
theorem log_controlled_from (j : Fin m) (from_ : t₀ ≤ j.val) : LeftControlled A c (logOf j) := by
  suffices ∀ d (j : Fin m), t₀ ≤ j.val → m - 1 - j.val = d → LeftControlled A c (logOf j) from this _ j from_ rfl
  intro d
  induction d with
  | zero =>
    intro j _ hj
    exact clock_controlled short j (by omega)
  | succ d ih =>
    intro j hj hd
    have h : j.val + 1 < m := by omega
    exact ((gaps j h hj).add (ih ⟨j.val + 1, h⟩ (by simp only; omega) (by simp only; omega))).congr
      fun i u _ => by
        simp only [gapOf, logOf]
        ring

/-- With the consecutive gaps from a node on, every gap from that node on is read a step before. -/
theorem gap_controlled_from (i j : Fin m) (from_ : t₀ ≤ i.val) (lt : i < j) : LeftControlled A c (gapOf i j) := by
  suffices ∀ d (i j : Fin m), t₀ ≤ i.val → i < j → j.val - i.val - 1 = d → LeftControlled A c (gapOf i j) from
    this _ i j from_ lt rfl
  intro d
  induction d with
  | zero =>
    intro i j hi lt hd
    have h : i.val + 1 < m := by have := j.isLt; omega
    have next : (⟨i.val + 1, h⟩ : Fin m) = j := Fin.ext (by simp only; have : i.val < j.val := lt; omega)
    exact next ▸ gaps i h hi
  | succ d ih =>
    intro i j hi lt hd
    have h : i.val + 1 < m := by have := j.isLt; omega
    have lt' : (⟨i.val + 1, h⟩ : Fin m) < j := by
      change i.val + 1 < j.val
      omega
    exact ((gaps i h hi).add (ih _ j (by simp only; omega) lt' (by simp only; omega))).congr fun i u _ => by
      simp only [gapOf]
      ring

end Tail

#print axioms LeftControlled.add
#print axioms LeftControlled.mono
#print axioms clock_controlled
#print axioms log_controlled
#print axioms gap_controlled
#print axioms speed_controlled
#print axioms speedGap_controlled
#print axioms rateGap_controlled
#print axioms past_of_anchor
#print axioms past_of_cut
#print axioms far_ready_before_cut
#print axioms far_ready_before
#print axioms log_controlled_from
#print axioms gap_controlled_from

end Hilbert16.CleanRoom.LeftSlack
