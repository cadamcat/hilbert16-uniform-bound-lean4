import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackGrowth
import Hilbert16.CleanRoom.Calculus.LeftSlackRules
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
/-! # The free gaps read a step before a column

With every consecutive gap at least one after the common starts, every logarithm lies above the clock. Between two
consecutive free nodes the gap of a chain is a fixed multiple of `e^{u - a}`, so it is read a step before with the factor
`e^{-c}`. The gap of a cap lies above a fixed part of the smaller of its value at the column shrunk by `e^{-c}` and of
the exponential of a fixed part of the leading child, which lies above the clock: one step further back the gap is at
least one, and the child grows by a fixed part of itself in between. So every gap of two consecutive free nodes of a
tuned family is read a step before, with one common far threshold.
Source: `02-flags.tex:288–336,389–404`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LeftSlack

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The comparison of the gap of two nodes with a level. -/
def gapComparison (i j : Fin m) (level : ℝ) : RateExpression m × ℝ :=
  (.add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)), level)

theorem gapComparison_eval (P : FreePath F) (i j : Fin m) (level v : ℝ) :
    (gapComparison i j level).1.eval P v = P.referenceLog i v - P.referenceLog j v := by
  simp only [gapComparison, RateExpression.eval]
  ring

theorem gapComparison_level (i j : Fin m) (level : ℝ) : (gapComparison i j level).2 = level := rfl

theorem gapComparison_rateGap {i j : Fin m} (lt : i < j) (level : ℝ) : RateGapExpression (gapComparison i j level).1 :=
  Or.inr (Or.inr (Or.inl ⟨i, j, lt, rfl⟩))

/-- Every consecutive gap is at least one. -/
def consecutiveFloor (m : ℕ) : RateThreshold m :=
  ⟨List.ofFn fun t : Fin (m - 1) => gapComparison ⟨t.val, by omega⟩ ⟨t.val + 1, by omega⟩ 1⟩

theorem consecutiveFloor_rateGap : ∀ e ∈ (consecutiveFloor m).comparisons, RateGapExpression e.1 := by
  intro e he
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp he
  exact gapComparison_rateGap (Fin.lt_def.mpr (Nat.lt_succ_self _)) 1

theorem consecutiveFloor_ready {P : FreePath F} {v : ℝ} (h : (consecutiveFloor m).Ready P v) (t : Fin m)
    (ht : t.val + 1 < m) : 1 ≤ P.referenceLog t v - P.referenceLog ⟨t.val + 1, ht⟩ v := by
  have here := h (gapComparison t ⟨t.val + 1, ht⟩ 1) (List.mem_ofFn.mpr ⟨⟨t.val, by omega⟩, rfl⟩)
  rwa [gapComparison_eval, gapComparison_level] at here

/-- With the consecutive gaps at least one, every logarithm lies above the clock. -/
theorem clock_le_log {P : FreePath F} {v : ℝ} (started : P.start < v) (h : (consecutiveFloor m).Ready P v)
    (j : Fin m) : Real.exp v ≤ P.referenceLog j v := by
  suffices ∀ d (j : Fin m), m - 1 - j.val = d → Real.exp v ≤ P.referenceLog j v from this _ j rfl
  intro d
  induction d with
  | zero =>
    intro j hj
    have node : P.smallestNode = j := Fin.ext (by have := P.smallest_last; omega)
    rw [← node, P.smallest_log v started]
  | succ d ih =>
    intro j hj
    have hj' : j.val + 1 < m := by omega
    have next := ih ⟨j.val + 1, hj'⟩ (by simp only; omega)
    have gap := consecutiveFloor_ready h j hj'
    linarith

/-- A quantity read `c` before the columns of the members with a property. -/
def LeftControlledOn (A : ControlledPacketTests F b R ι) (c : ℝ) (S : ι → Prop) (f : FreePath F → ℝ → ℝ) : Prop :=
  ∀ L : ℝ, ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
    ∀ i, S i → ∀ u, Past A c i u → H.Ready (A.test i).path u → L ≤ f (A.test i).path (u - c)

/-- A quantity read so on two kinds of members which cover the family is read so on the family. -/
theorem LeftControlledOn.cases {A : ControlledPacketTests F b R ι} {c : ℝ} {S T : ι → Prop} {f : FreePath F → ℝ → ℝ}
    (hS : LeftControlledOn A c S f) (hT : LeftControlledOn A c T f) (cover : ∀ i, S i ∨ T i) :
    LeftControlled A c f := by
  intro L
  obtain ⟨H₁, c₁, r₁⟩ := hS L
  obtain ⟨H₂, c₂, r₂⟩ := hT L
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, fun e he => ?_, fun i u late ready => ?_⟩
  · rcases List.mem_append.mp he with h | h
    · exact c₁ e h
    · exact c₂ e h
  · rcases cover i with h | h
    · exact r₁ i h u late fun e he => ready e (List.mem_append_left _ he)
    · exact r₂ i h u late fun e he => ready e (List.mem_append_right _ he)

/-- Past a column of a member, a step shorter than the backstep stays past the start of its path. -/
theorem start_lt_sub (A : ControlledPacketTests F b R ι) {c : ℝ} (short : c < R.backstep) {i : ι} {u : ℝ}
    (late : (A.test i).workingAnchor ≤ u) : (A.test i).path.start < u - c :=
  lt_of_le_of_lt (A.test i).geometry.path_start (commonStart_lt_sub A short late)

/-- The free node `l` follows the chain rule after `next`. -/
def ChainAt (P : FreePath F) (l next : Fin k) : Prop :=
  ∃ γ : ℝ, ∀ z : ℂ, P.freeLog z l = P.freeLog z next + (γ : ℂ) * Complex.exp (z - (P.anchor : ℂ))

/-- The gap of a chain is read a step before with the factor `e^{-c}`. -/
theorem chain_controlledOn (A : ControlledPacketTests F b R ι) {c : ℝ} (nonneg : 0 ≤ c) (short : c < R.backstep)
    {l next : Fin k} (order : F.freeNode l < F.freeNode next) :
    LeftControlledOn A c (fun i => ChainAt (A.test i).path l next) (gapOf (F.freeNode l) (F.freeNode next)) := by
  intro L
  refine ⟨⟨[gapComparison (F.freeNode l) (F.freeNode next) (|L| * Real.exp c)]⟩, fun e he => ?_,
    fun i chain u late ready => ?_⟩
  · rw [List.mem_singleton] at he
    subst he
    exact gapComparison_rateGap order _
  · obtain ⟨γ, rule⟩ := chain
    have here := ready _ (List.mem_singleton_self _)
    rw [gapComparison_eval, gapComparison_level] at here
    have hs : (A.test i).path.start < u - c := lt_of_le_of_lt (A.test i).geometry.path_start (late.sub short)
    have hu : (A.test i).path.start < u := by linarith
    rw [chain_real (A.test i).path hu rule] at here
    simp only [gapOf]
    rw [chain_real (A.test i).path hs rule]
    have split : Real.exp (u - c - (A.test i).path.anchor) =
        Real.exp (-c) * Real.exp (u - (A.test i).path.anchor) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have back : |L| ≤ Real.exp (-c) * (γ * Real.exp (u - (A.test i).path.anchor)) := by
      have scaled := mul_le_mul_of_nonneg_left (show |L| * Real.exp c ≤
        γ * Real.exp (u - (A.test i).path.anchor) by linarith) (Real.exp_pos (-c)).le
      calc |L| = Real.exp (-c) * (|L| * Real.exp c) := by
            rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ _ := scaled
    calc L ≤ |L| := le_abs_self L
      _ ≤ Real.exp (-c) * (γ * Real.exp (u - (A.test i).path.anchor)) := back
      _ = _ := by rw [split]; ring

/-- The free node `l` is capped after `next` with leading child `child`. -/
def CapAt (P : FreePath F) (l next child : Fin k) : Prop :=
  ∃ x₀ t : ℝ, 0 < t ∧ 0 < x₀ ∧ ∀ z : ℂ, P.freeLog z l = P.freeLog z next +
    ((t : ℂ) * Complex.exp (P.freeLog z child)) *
      (1 - Complex.exp (-(((x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ))) /
        ((t : ℂ) * Complex.exp (P.freeLog z child)))))

/-- With every consecutive gap at least one after the common starts, the gap of a cap is read a step before: at the
column it is shrunk by `e^{-c}`, and half the remaining step back it is at least one while the child grows by a fixed
part of itself, which lies above the clock. -/
theorem cap_controlledOn (A : ControlledPacketTests F b R ι) {c : ℝ} (nonneg : 0 ≤ c) (short : c < R.backstep)
    (floor : ∀ i v, (A.test i).geometry.commonStart < v → (consecutiveFloor m).Ready (A.test i).path v)
    {l next : Fin k} (order : F.freeNode l < F.freeNode next)
    (adjacent : (F.freeNode next).val = (F.freeNode l).val + 1) (last : Fin m) (isLast : last.val + 1 = m) :
    LeftControlledOn A c (fun i => ∃ child, CapAt (A.test i).path l next child)
      (gapOf (F.freeNode l) (F.freeNode next)) := by
  intro L
  set δ := margin R c with hδ
  have δpos : 0 < δ := margin_pos short
  set κ := 1 - Real.exp (-(δ / A.commonBound)) with hκ
  have κpos : 0 < κ := by
    rw [hκ, sub_pos]
    have h := Real.exp_lt_exp.mpr (show -(δ / A.commonBound) < 0 from
      neg_lt_zero.mpr (div_pos δpos A.commonBound_positive))
    rwa [Real.exp_zero] at h
  have below : Real.exp (-1) < 1 := by
    have h := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
    rwa [Real.exp_zero] at h
  set L₁ := |L| / (1 - Real.exp (-1)) + 1 with hL₁
  have L₁one : 1 ≤ L₁ := by
    rw [hL₁]
    have := div_nonneg (abs_nonneg L) (sub_pos.mpr below).le
    linarith
  obtain ⟨Hc, clockNames, clock⟩ := clock_controlled (A := A) short last isLast (Real.log L₁ / κ)
  refine ⟨⟨gapComparison (F.freeNode l) (F.freeNode next) (L₁ * Real.exp c) :: Hc.comparisons⟩, fun e he => ?_,
    fun i capped u late ready => ?_⟩
  · rcases List.mem_cons.mp he with h | h
    · subst h
      exact gapComparison_rateGap order _
    · exact clockNames e h
  · obtain ⟨child, x₀, t, tpos, xpos, rule⟩ := capped
    set P := (A.test i).path
    have here := ready _ (List.mem_cons.mpr (Or.inl rfl))
    rw [gapComparison_eval, gapComparison_level] at here
    have tick : Real.log L₁ / κ ≤ P.referenceLog last (u - c) :=
      clock i u late fun e he => ready e (List.mem_cons.mpr (Or.inr he))
    have back := (A.test i).geometry_backstep
    have anchorLate := late.start short
    have pathStart := (A.test i).geometry.path_start
    have s'late : (A.test i).geometry.commonStart < u - c - δ := late.margin_sub
    have slate : (A.test i).geometry.commonStart < u - c := by linarith
    have gap := cap_gap_back P tpos xpos rule (show P.start < u - c - δ by linarith) (by linarith : u - c - δ ≤ u - c)
      (by linarith : u - c ≤ u)
    have shift : u - (u - c) = c := by ring
    rw [shift] at gap
    -- the gap one step further back is at least one
    have nextEq : (⟨(F.freeNode l).val + 1, by omega⟩ : Fin m) = F.freeNode next := Fin.ext adjacent.symm
    have one : 1 ≤ P.referenceLog (F.freeNode l) (u - c - δ) - P.referenceLog (F.freeNode next) (u - c - δ) := by
      have h := consecutiveFloor_ready (floor i _ s'late) (F.freeNode l) (by omega)
      rwa [nextEq] at h
    -- the child grows by a fixed part of itself
    have grows := referenceLog_back A i (F.freeNode child) s'late (by linarith : u - c - δ ≤ u - c)
    have stepEq : (u - c - (u - c - δ)) / A.commonBound = δ / A.commonBound := by ring_nf
    rw [stepEq] at grows
    have clockNode : P.referenceLog last (u - c) = Real.exp (u - c) := by
      have node : P.smallestNode = last := Fin.ext (by have := P.smallest_last; omega)
      rw [← node, P.smallest_log (u - c) (by linarith)]
    have childBig : Real.log L₁ / κ ≤ P.referenceLog (F.freeNode child) (u - c) := by
      have := clock_le_log (show P.start < u - c by linarith) (floor i _ slate) (F.freeNode child)
      linarith
    have growth : Real.log L₁ ≤ P.referenceLog (F.freeNode child) (u - c) -
        P.referenceLog (F.freeNode child) (u - c - δ) := by
      have scaled : Real.log L₁ ≤ κ * P.referenceLog (F.freeNode child) (u - c) := by
        have h := mul_le_mul_of_nonneg_left childBig κpos.le
        have cancel : κ * (Real.log L₁ / κ) = Real.log L₁ := by field_simp
        rwa [cancel] at h
      rw [hκ] at scaled
      nlinarith [grows]
    have second : L₁ ≤ (P.referenceLog (F.freeNode l) (u - c - δ) - P.referenceLog (F.freeNode next) (u - c - δ)) *
        Real.exp (P.referenceLog (F.freeNode child) (u - c) - P.referenceLog (F.freeNode child) (u - c - δ)) := by
      have e : L₁ ≤ Real.exp (P.referenceLog (F.freeNode child) (u - c) -
          P.referenceLog (F.freeNode child) (u - c - δ)) := by
        calc L₁ = Real.exp (Real.log L₁) := (Real.exp_log (by linarith)).symm
          _ ≤ _ := Real.exp_le_exp.mpr growth
      calc L₁ ≤ 1 * Real.exp (P.referenceLog (F.freeNode child) (u - c) -
            P.referenceLog (F.freeNode child) (u - c - δ)) := by rw [one_mul]; exact e
        _ ≤ _ := mul_le_mul_of_nonneg_right one (Real.exp_pos _).le
    have first : L₁ ≤ Real.exp (-c) *
        (P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u) := by
      have scaled := mul_le_mul_of_nonneg_left here (Real.exp_pos (-c)).le
      calc L₁ = Real.exp (-c) * (L₁ * Real.exp c) := by
            rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ _ := scaled
    have least : L₁ ≤ min (Real.exp (-c) * (P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u))
        ((P.referenceLog (F.freeNode l) (u - c - δ) - P.referenceLog (F.freeNode next) (u - c - δ)) *
          Real.exp (P.referenceLog (F.freeNode child) (u - c) - P.referenceLog (F.freeNode child) (u - c - δ))) :=
      le_min first second
    have part : 0 < 1 - Real.exp (-1) := sub_pos.mpr below
    have final := (mul_le_mul_of_nonneg_left least part.le).trans gap
    have absBound : |L| ≤ (1 - Real.exp (-1)) * L₁ := by
      have cancel : (1 - Real.exp (-1)) * (|L| / (1 - Real.exp (-1))) = |L| := by field_simp
      rw [hL₁, mul_add, cancel, mul_one]
      linarith
    simp only [gapOf]
    linarith [le_abs_self L]

#print axioms consecutiveFloor_ready
#print axioms clock_le_log
#print axioms LeftControlledOn.cases
#print axioms chain_controlledOn
#print axioms cap_controlledOn

end Hilbert16.CleanRoom.LeftSlack
